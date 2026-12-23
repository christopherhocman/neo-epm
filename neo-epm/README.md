# NEO EPM

Tablette de bord de policier, à poser par-dessus Roblox pour l'immersion sur EPM.
Projet de fan : aucun lien officiel avec EPM, Roblox ou la Police nationale.

![Aperçu](apercu.png)

## Ce que fait le logiciel

- Il lit la radio affichée en haut à gauche de l'écran (crime, lieu, unités) et l'annonce avec une voix.
- Il affiche ton unité, ton véhicule, ta plaque et les équipages de ton groupe.
- Il aide à décrire une poursuite et prévient les autres équipages du groupe.
- Il lit le journal de Roblox sur le PC, en lecture seule, pour savoir quand tu changes de serveur.
- **Il peut cliquer dans le jeu** : quand tu acceptes une intervention sur la tablette, il clique dessus à ta place.
  Pour couper cette option : Réglages, Touches, « Cliquer dans le jeu ».

## Ce qu'il ne fait pas

- Il ne modifie pas le jeu, n'y injecte rien et ne lit pas sa mémoire.
- Il ne prend pas d'intervention tout seul : c'est toujours toi qui acceptes.

## Ce qui passe par internet

- **Les voix** : le texte des annonces est envoyé au service de voix en ligne de Microsoft Edge.
- **Le groupe** (désactivé au départ) : ton pseudo, ton unité, ton véhicule, ta plaque, tes équipiers et ton intervention
  en cours sont envoyés au serveur que tu as choisi.

L'image de l'écran reste sur ton PC.

## Installation (Windows)

1. Installe Python depuis python.org.
2. Mets `tablette_groupe.py` et `LANCER_TABLETTE_GROUPE.bat` dans le même dossier.
3. Double-clique sur `LANCER_TABLETTE_GROUPE.bat`. Il installe ce qui manque, puis lance la tablette.

F4 range la tablette, F5 prend ou termine une intervention. Ces touches se changent dans les réglages.

## Serveur de groupe (facultatif)

`serveur.js` est un Worker Cloudflare. Il lui faut une base D1 reliée sous le nom `DB` et un secret `CODE`,
le code que tu donnes aux membres du groupe. Ne publie jamais ce code.
