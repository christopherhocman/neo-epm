@echo off
title Tablette Police
cd /d "%~dp0"
if not exist tablette_groupe.py (
  echo tablette_groupe.py doit etre dans le meme dossier que LANCER_TABLETTE_GROUPE.bat, avec exactement ce nom.
  pause
  exit /b 1
)
set PY=
py -3 -c "import tkinter" >nul 2>&1 && set PY=py -3
if not defined PY python -c "import tkinter" >nul 2>&1 && set PY=python
if not defined PY (
  echo Python est introuvable. Installe-le depuis python.org
  echo et coche "Add python.exe to PATH" pendant l'installation.
  pause
  exit /b 1
)
%PY% -c "import cv2, numpy, mss, rapidocr_onnxruntime, PIL.ImageTk" >nul 2>&1
if errorlevel 1 (
  echo Installation des modules, une seule fois...
  %PY% -m pip install opencv-python numpy mss pillow rapidocr-onnxruntime
)
%PY% -c "import edge_tts, soundfile" >nul 2>&1
if errorlevel 1 (
  echo Installation des voix naturelles...
  %PY% -m pip install edge-tts soundfile
)
echo Tablette Police est lance. Garde cette fenetre ouverte.
%PY% tablette_groupe.py
if errorlevel 1 (
  echo.
  echo Le programme s'est arrete avec une erreur : envoie une capture de cette fenetre.
  pause
)
