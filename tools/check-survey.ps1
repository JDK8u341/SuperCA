# Recheck a shard written by tools/survey.cpp using the compiled Lean kernel.
# First run pwsh -File proof/check.ps1 -CoreOnly in the project root.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Shard,
    [Parameter(Mandatory)][string]$OutputFile
)
$ErrorActionPreference = 'Stop'
$inputPath = (Resolve-Path -LiteralPath $Shard).Path
$outPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutputFile)
if ($inputPath -eq $outPath) {throw 'Input and output paths must be different.'}
$proof = Join-Path (Split-Path $PSScriptRoot -Parent) proof
$previous = $env:LEAN_PATH
Push-Location -LiteralPath $proof
try {
    $dir = Join-Path $proof '.lake/checked'
    $stamp = Join-Path $dir 'ready.txt'
    if (-not (Test-Path -LiteralPath $stamp) -or
        -not (Test-Path -LiteralPath (Join-Path $dir 'Survey.olean'))) {
        throw 'Build proof/check.ps1 -CoreOnly first.'
    }
    $metadata = @(Get-Content -LiteralPath $stamp)
    $when = (Get-Item -LiteralPath $stamp).LastWriteTimeUtc
    foreach ($mod in ($metadata | Select-Object -Skip 1)) {
        if ((Get-Item -LiteralPath "$proof/$mod.lean").LastWriteTimeUtc -gt $when -or
            -not (Test-Path -LiteralPath "$dir/$mod.olean")) {
            throw 'Stale kernel. Run proof/check.ps1 -CoreOnly again.'
        }
    }
    if ((Get-Item -LiteralPath "$proof/Survey.lean").LastWriteTimeUtc -gt
        (Get-Item -LiteralPath "$dir/Survey.olean").LastWriteTimeUtc -or
        (Get-Item -LiteralPath "$proof/check.ps1").LastWriteTimeUtc -gt $when -or
        (Get-Item -LiteralPath "$proof/lean-toolchain").LastWriteTimeUtc -gt $when) {
        throw 'Stale source. Run proof/check.ps1 -CoreOnly again.'
    }
    $lean = (Get-Command lean -CommandType Application).Source
    if (Get-Command elan -ErrorAction SilentlyContinue) {
        $lean = (elan which lean).Trim()
        if ($LASTEXITCODE) {throw 'Lean unavailable'}
    }
    $env:LEAN_PATH = $dir
    $plugin = @()
    if ($metadata[0] -eq 'plugin') {
        $lib = Join-Path $dir $(if ($IsWindows) { 'verify.dll' } else { 'verify.so' })
        $plugin = @("--plugin=$lib=initialize_RunIndex")
    }
    & $lean @plugin -j1 -s 32768 --run "$PSScriptRoot/survey.lean" $inputPath $outPath
    $rc = $LASTEXITCODE
} finally {
    Pop-Location
    $env:LEAN_PATH = $previous
}
exit $rc
