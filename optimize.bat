@echo off
rem Optimize a CP/M-80 COM file; see optimize.py, which takes the same arguments.
rem usage: optimize [-O2|-O3 [-g:profile.csv]] input.com new-output-directory
setlocal
set "PY=python"
where py >nul 2>&1 && set "PY=py -3"
%PY% "%~dp0optimize.py" %*
