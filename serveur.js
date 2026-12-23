// Serveur de la Tablette Police (Cloudflare Worker + base D1).
// Il faut deux choses dans les réglages du Worker :
//   - une liaison D1 nommée DB
//   - un secret nommé CODE : le code que tu donnes à tes équipiers
const PRESENCE = 25;        // secondes sans nouvelles avant de disparaître de la liste
const MAX_EQUIPAGES = 40;
let pret = false;

const reponse = (o, statut = 200) =>
  new Response(JSON.stringify(o), { status: statut, headers: { "content-type": "application/json; charset=utf-8" } });

const texte = (v, max) => String(v ?? "").replace(/[\u0000-\u001f\u007f]/g, " ").trim().slice(0, max);

async function empreinte(t) {
  const h = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(t));
  return [...new Uint8Array(h)].map((o) => o.toString(16).padStart(2, "0")).join("");
}

async function tables(db) {
  if (pret) return;
  await db.batch([
    db.prepare("CREATE TABLE IF NOT EXISTS equipages (id TEXT PRIMARY KEY, cle TEXT NOT NULL, data TEXT NOT NULL, vu INTEGER NOT NULL)"),
    db.prepare("CREATE TABLE IF NOT EXISTS evenements (n INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT NOT NULL, data TEXT NOT NULL, quand INTEGER NOT NULL)"),
  ]);
  pret = true;
}

export default {
  async fetch(req, env) {
    if (req.method === "GET") return new Response("Tablette Police : serveur en marche.");
    if (req.method !== "POST") return reponse({ erreur: "Méthode refusée" }, 405);
    if (!env.DB || !env.CODE) return reponse({ erreur: "Serveur mal réglé : il manque DB ou CODE" }, 500);
    let b;
    try {
      const brut = await req.text();
      if (brut.length > 8000) return reponse({ erreur: "Message trop long" }, 413);
      b = JSON.parse(brut);
      if (!b || typeof b !== "object") throw 0;
    } catch { return reponse({ erreur: "Message illisible" }, 400); }

    if ((await empreinte(String(b.code ?? ""))) !== (await empreinte(env.CODE))) return reponse({ erreur: "Mauvais code de groupe" }, 403);
    const id = String(b.id ?? ""), cle = String(b.cle ?? "");
    if (!/^[a-f0-9]{16}$/.test(id) || !/^[a-f0-9]{32}$/.test(cle)) return reponse({ erreur: "Identifiant invalide" }, 400);

    const db = env.DB, t = Math.floor(Date.now() / 1000), sceau = await empreinte(cle);
    await tables(db);
    const connu = await db.prepare("SELECT cle FROM equipages WHERE id = ?").bind(id).first();
    if (connu && connu.cle !== sceau) return reponse({ erreur: "Cet identifiant est déjà pris" }, 403);
    if (b.quitter) {
      await db.prepare("DELETE FROM equipages WHERE id = ?").bind(id).run();
      return reponse({ ok: true });
    }
    if (!connu) {
      await db.prepare("DELETE FROM equipages WHERE vu < ?").bind(t - 600).run();
      await db.prepare("DELETE FROM evenements WHERE quand < ?").bind(t - 3600).run();
      const { nb } = await db.prepare("SELECT COUNT(*) AS nb FROM equipages").first();
      if (nb >= MAX_EQUIPAGES) return reponse({ erreur: "Le groupe est complet" }, 429);
    }

    const m = b.moi && typeof b.moi === "object" ? b.moi : {};
    const moi = {
      nom: texte(m.nom, 24), grade: texte(m.grade, 24), indicatif: texte(m.indicatif, 16), unite: texte(m.unite, 22),
      vehicule: texte(m.vehicule, 28), couleur: texte(m.couleur, 12), plaque: texte(m.plaque, 10), matricule: texte(m.matricule, 10), equipiers: (Array.isArray(m.equipiers) ? m.equipiers : []).slice(0, 3).map((x) => texte(x, 20)),
      statut: texte(m.statut, 20), detail: texte(m.detail, 80),
    };
    const actions = [db.prepare(
      "INSERT INTO equipages (id, cle, data, vu) VALUES (?1, ?2, ?3, ?4) ON CONFLICT(id) DO UPDATE SET data = ?3, vu = ?4"
    ).bind(id, sceau, JSON.stringify(moi), t)];

    const evts = (Array.isArray(b.evts) ? b.evts : []).slice(0, 5);
    if (evts.length) {
      const { nb } = await db.prepare("SELECT COUNT(*) AS nb FROM evenements WHERE id = ? AND quand > ?").bind(id, t - 60).first();
      for (const e of evts.slice(0, Math.max(0, 15 - nb))) {
        const data = { g: texte(e?.g, 12), t: texte(e?.t, 40), s: texte(e?.s, 80), v: texte(e?.v, 240), de: moi.indicatif };
        actions.push(db.prepare("INSERT INTO evenements (id, data, quand) VALUES (?, ?, ?)").bind(id, JSON.stringify(data), t));
      }
    }
    await db.batch(actions);

    const { results: eq } = await db.prepare("SELECT id, data FROM equipages WHERE vu >= ? ORDER BY id").bind(t - PRESENCE).all();
    const dernier = (await db.prepare("SELECT COALESCE(MAX(n), 0) AS n FROM evenements").first()).n;
    let nouveaux = [];
    if (Number.isInteger(b.depuis) && b.depuis >= 0 && b.depuis < dernier) {
      const { results } = await db.prepare("SELECT n, id, data FROM evenements WHERE n > ? AND quand > ? ORDER BY n LIMIT 20")
        .bind(b.depuis, t - 60).all();
      nouveaux = results.filter((e) => e.id !== id).map((e) => JSON.parse(e.data));
    }
    return reponse({ equipages: eq.map((e) => ({ ...JSON.parse(e.data), moi: e.id === id })), evts: nouveaux, n: dernier });
  },
};
