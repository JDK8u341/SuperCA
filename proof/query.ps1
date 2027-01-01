# A Lean executable companion to SuperCA. From the distribution root:
# .\proof\query.ps1 auto spacefiller2-64.txt 64 18446744073709551615
# .\proof\query.ps1 --size 25x35 auto examples/rectangle.txt 64 18446744073709551615
# .\proof\query.ps1 replay examples\outside-4.txt certificates\outside-4.scl 104 2 1
# .\proof\query.ps1 audit spacefiller2-64.txt certificates\spacefiller2.scr 18446744073709551615 proof\dumps\dense.life
# .\proof\query.ps1 points examples\beyond.xy 64 18446744073709551616
# For auto, points and replay omit T to read a stream of T, T X Y, or T X Y W H lines.
$ErrorActionPreference = 'Stop'
$previous = $env:LEAN_PATH
$arguments = @($args)
$dir = Join-Path $PSScriptRoot '.lake/checked'
$windowsHost = $env:OS -eq 'Windows_NT'
$lib = Join-Path $dir $(if ($windowsHost) { 'verify.dll' } else { 'verify.so' })
try {
    $stamp = Join-Path $dir 'ready.txt'
    $checker = Join-Path $PSScriptRoot 'check.ps1'
    $stale = $true
    if (Test-Path -LiteralPath $stamp) {
        $sources = @(Get-Content -LiteralPath $stamp)
        $mtime = (Get-Item -LiteralPath $stamp).LastWriteTimeUtc
        $stale = ($sources.Count -lt 2) -or
            ((Get-Item -LiteralPath $checker).LastWriteTimeUtc -gt $mtime) -or
            ((Get-Item -LiteralPath "$PSScriptRoot/lean-toolchain").LastWriteTimeUtc -gt $mtime) -or
            ($sources[0] -eq 'plugin' -and -not (Test-Path -LiteralPath $lib))
        foreach ($mod in ($sources | Select-Object -Skip 1)) {
            $file = "$PSScriptRoot/$mod.lean"
            if (-not (Test-Path -LiteralPath "$dir/$mod.olean") -or
                -not (Test-Path -LiteralPath $file) -or
                (Get-Item -LiteralPath $file).LastWriteTimeUtc -gt $mtime) {
                $stale = $true
                break
            }
        }
    }
    if ($stale) {
        & $checker -CoreOnly | ForEach-Object { [Console]::Error.WriteLine([string]$_) }
    }
    $mode = Get-Content -LiteralPath $stamp -TotalCount 1
    $lean = (Get-Command lean -CommandType Application).Source
    if (Get-Command elan -ErrorAction SilentlyContinue) {
        Push-Location -LiteralPath $PSScriptRoot
        try { $lean = (elan which lean).Trim() } finally { Pop-Location }
    }
    $env:LEAN_PATH = $dir
    $plugin = @()
    if ($mode -eq 'plugin') { $plugin = @("--plugin=$lib=initialize_RunIndex") }
    $runArgs = @('-s','65536','--run',"$PSScriptRoot/Query.lean") + $arguments
    if ($MyInvocation.ExpectingInput) {
        $input | & $lean @plugin @runArgs
    } else {
        & $lean @plugin @runArgs
    }
    $rc = $LASTEXITCODE
} finally {
    $env:LEAN_PATH = $previous
}
exit $rc
