# Compile PolylogRank against the local Mathlib v4.34.1 workspace.
#
# Usage:
#   powershell -ExecutionPolicy Bypass -File lean\verify_lean.ps1
#
# This machine cannot fetch github.com via git; Mathlib v4.34.1 and its
# prebuilt oleans live in ../mathlib4 (see the ramakrishnan-degree-five-lean
# README for the setup notes).  The script compiles PolylogRank modules with
# `lake env lean`, writes oleans into Mathlib's .lake/build/lib/lean/PolylogRank,
# and finally runs Main.lean to print the axiom audit.

param(
  [string]$MathlibDir = (Join-Path (Split-Path -Parent (Split-Path -Parent $PSScriptRoot)) "mathlib4")
)

$ErrorActionPreference = "Stop"
$env:ELAN_HOME = Join-Path $env:USERPROFILE ".elan"
$env:PATH = (Join-Path $env:ELAN_HOME "bin") + ";" + $env:PATH

$root = $PSScriptRoot
$pkg = Join-Path $root "PolylogRank"
if (-not (Test-Path $MathlibDir)) {
  throw "Mathlib workspace not found: $MathlibDir"
}
$libdir = Join-Path $MathlibDir ".lake\build\lib\lean\PolylogRank"
New-Item -ItemType Directory -Path $libdir -Force | Out-Null

$modules = @("LinearForms", "Trdeg", "FieldAdjoin")

Push-Location $MathlibDir
try {
  foreach ($m in $modules) {
    Write-Host "== compiling $m =="
    & lake env lean -R $root -o (Join-Path $libdir "$m.olean") (Join-Path $pkg "$m.lean")
    if ($LASTEXITCODE -ne 0) { throw "compilation failed for $m (exit $LASTEXITCODE)" }
  }
  Write-Host "== compiling Main.lean and auditing axioms =="
  & lake env lean -R $root (Join-Path $pkg "Main.lean")
  if ($LASTEXITCODE -ne 0) { throw "Main.lean failed (exit $LASTEXITCODE)" }
} finally {
  Pop-Location
}
