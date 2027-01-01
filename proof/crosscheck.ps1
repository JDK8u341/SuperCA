#requires -Version 7.2
# Exercise the two independent frontends, including negative cases.
# Run after check.ps1 or let query.ps1 build the Lean companion on demand.
[CmdletBinding()]
param([string]$Exe)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$root = Split-Path -Parent $PSScriptRoot
if (-not $Exe) {
    $Exe = Join-Path $root 'superca.exe'
    if (-not (Test-Path -LiteralPath $Exe)) { $Exe = Join-Path $root 'build/superca.exe' }
}
$cpp = (Resolve-Path -LiteralPath $Exe).Path
$query = Join-Path $PSScriptRoot 'query.ps1'
$end = '18446744073709551615'
$folder = [IO.Path]::GetFullPath([IO.Path]::GetTempPath())
$temp = [IO.Path]::Combine($folder, 'superca-' + [Guid]::NewGuid().ToString('N'))
$null = New-Item -ItemType Directory -Path $temp
$script:total = 0

function Assert-SameOutput([string]$test, [object[]]$actual, [object[]]$expected) {
    $script:total++
    if ($actual.Count -ne $expected.Count) {
        throw "$test failed at output length $($actual.Count), expected $($expected.Count)"
    }
    for ($j=0; $j -lt $expected.Count; $j++) {
        if ([string]$actual[$j] -cne [string]$expected[$j]) {
            throw "$test failed at line $($j+1), got $($actual[$j]), expected $($expected[$j])"
        }
    }
}

function Test-Audit([string]$file, [string]$cert, [string]$t, [string]$doc, [bool]$valid) {
    $result = & $query audit $file $cert $t $doc 2>&1
    $rc = $LASTEXITCODE
    $expect = if ($valid) { 'VERIFIED' } else { 'REJECTED' }
    if ($rc -ne [int](!$valid)) { throw "Unexpected exit $rc on $doc with $cert, $result" }
    Assert-SameOutput "audit $doc using $cert" @($result) @($expect)
}

function Test-Fleet([string]$tag, [int]$checkpoint, [int]$even, [int]$odd) {
    $file = "examples/$tag.txt"
    $cert = "certificates/$tag.scv"
    $t = [bigint]::Pow(10,100)
    $doc = Join-Path $temp "$tag.life"
    & $cpp dump "pattern:$file" $checkpoint $t 2>$null | Set-Content -LiteralPath $doc -Encoding ascii
    if ($LASTEXITCODE) {throw "fleet dump $tag"}
    $blocks = @(Get-Content -LiteralPath $doc)
    $j = $blocks.Length-1
    while ($j -gt 0 -and !$blocks[$j].StartsWith('BLOCK ')) { $j-- }
    if ($j -eq 0 -or $j+1 -ge $blocks.Length) {throw "missing motion block $tag"}
    $head = $blocks[$j].Split(' ')
    $p = $blocks[$j+1].Split(' ')
    $x = [bigint]::Parse($head[1]) + [bigint]::Parse($p[0])
    $y = [bigint]::Parse($head[2]) + [bigint]::Parse($p[1])
    $queries = @("$t","$($t+1)","$t $x $y","0","6","104","110","110 31 87","110 32 87",
        "$($checkpoint-1)","$checkpoint","$($checkpoint+1)","$($checkpoint+25)",
        "$t $($x-4) $($y-4) 12 12","$($t+4) $($x-4) $($y-4) 12 12")
    $answer = @($queries | & $cpp stream "pattern:$file" $checkpoint 2>$null)
    if ($LASTEXITCODE) {throw "fleet stream $tag"}
    Assert-SameOutput "$tag phase counts" $answer[0..2] @($even,$odd,'1')
    foreach ($mode in 'auto','replay') {
        $argument = if ($mode -eq 'auto') { "$checkpoint" } else { $cert }
        $observed = @($queries | & $query $mode $file $argument)
        if ($LASTEXITCODE) {throw "failed $tag $mode"}
        Assert-SameOutput "$tag $mode" $observed $answer
    }
    Test-Audit $file $cert $t.ToString() $doc $true
    if ($tag -eq 'same-count') {
        $head[1] = ([bigint]::Parse($head[1])+1).ToString()
        $blocks[$j] = $head -join ' '
        $blocks | Set-Content -LiteralPath $doc -Encoding ascii
        Test-Audit $file $cert $t.ToString() $doc $false
        & $query dump $file $cert $t | Set-Content -LiteralPath $doc -Encoding ascii
        if ($LASTEXITCODE) {throw 'finite dump'}
        Test-Audit $file $cert $t.ToString() $doc $true
        $bad = Join-Path $temp 'early.scv'
        'SCV12 64 12' | Set-Content -LiteralPath $bad -Encoding ascii
        $failed = @(& $query replay $file $bad $t 2>&1)
        if ($LASTEXITCODE -ne 3) {throw 'accepted wrong fleet checkpoint'}
        Assert-SameOutput 'early fleet' $failed @('UNKNOWN')
    }
    Write-Output "PASS $tag with bounded motion, phase counts $even/$odd"
}

function Test-Linear([string]$file, [string]$tag, [int]$start, [int]$period, [int]$batch, [string]$beyond) {
    $cert = "certificates/$tag.sce"
    $src = "pattern:$file"
    $t = [bigint]::Pow(10,100)+1
    $doc = Join-Path $temp "$tag.life"
    & $cpp dump $src $start $t 2>$null | Set-Content -LiteralPath $doc -Encoding ascii
    if ($LASTEXITCODE) { throw "linear dump $tag" }
    $blocks = @(Get-Content -LiteralPath $doc)
    $j = $blocks.Length-1
    while ($j -gt 0 -and !$blocks[$j].StartsWith('BLOCK ')) { $j-- }
    if (!$j -or $j+1 -ge $blocks.Length) { throw "no repeating block $tag" }
    $head = $blocks[$j].Split(' ')
    $p = $blocks[$j+1].Split(' ')
    $last = [bigint]::Parse($head[3])-1
    $x = [bigint]::Parse($head[1]) + [bigint]::Parse($p[0]) + $last*[bigint]::Parse($head[4])
    $y = [bigint]::Parse($head[2]) + [bigint]::Parse($p[1]) + $last*[bigint]::Parse($head[5])
    $queries = @('18446744073709551616',"$t $x $y","$t","$($t+$period)",'0','1',
        "$([Math]::Max(0,$start-1))","$start","$($start+1)","$($start+$period-1)","$($start+$period)",
        "$end","$end 32 32","$t $($x-4) $($y-4) 12 12","$($t+1) $($x-4) $($y-4) 12 12")
    $answer = @($queries | & $cpp stream $src $start 2>$null)
    if ($LASTEXITCODE) { throw "linear stream $tag" }
    Assert-SameOutput "$tag beyond" $answer[0..1] @($beyond,'1')
    if ([bigint]::Parse($answer[3])-[bigint]::Parse($answer[2]) -ne $batch) {
        throw "unexpected growth $tag"
    }
    foreach ($mode in 'auto','replay') {
        $argument = if ($mode -eq 'auto') { "$start" } else { $cert }
        $observed = @($queries | & $query $mode $file $argument)
        if ($LASTEXITCODE) { throw "failed $tag $mode" }
        Assert-SameOutput "$tag $mode" $observed $answer
    }
    Test-Audit $file $cert $t.ToString() $doc $true
    $head[4] = ([bigint]::Parse($head[4])+1).ToString()
    $blocks[$j] = $head -join ' '
    $blocks | Set-Content -LiteralPath $doc -Encoding ascii
    Test-Audit $file $cert $t.ToString() $doc $false
    $bad = Join-Path $temp 'wrong.sce'
    $raw = @(Get-Content -LiteralPath $cert)
    $raw[-1] = '123456789 7'
    $raw | Set-Content -LiteralPath $bad -Encoding ascii
    $failed = @(& $query replay $file $bad $t 2>&1)
    if ($LASTEXITCODE -ne 3) {throw 'incorrect emission position was accepted'}
    Assert-SameOutput "$tag invalid emission" $failed @('UNKNOWN')
    Write-Output "PASS $tag, population grows by $batch every $period ticks"
}

function Test-Geometry([string]$file, [string]$tag, [int]$s, [int]$p, [int]$free, [int]$interval, [string]$beyond) {
    $src = "pattern:$file"
    $cert = "$tag.scg"
    $doc = Join-Path $temp "$tag.life"
    $huge = [bigint]::Pow(10,100)+7
    # Follow the endpoint of the most distant repeated packet, without
    # expanding the train. The C++ V1 header has the origin and step.
    & $cpp dump $src 50000 $huge 2>$null | Set-Content -LiteralPath $doc -Encoding ascii
    if ($LASTEXITCODE) {throw "geometric dump $tag"}
    $rows = @(Get-Content -LiteralPath $doc)
    $j = $rows.Length-1
    while ($j -gt 0 -and !$rows[$j].StartsWith('BLOCK ')) { $j-- }
    if (!$j -or $j+1 -ge $rows.Length) {throw "missing packet $tag"}
    $head = $rows[$j].Split(' ')
    $point = $rows[$j+1].Split(' ')
    $k = [bigint]::Parse($head[3])-1
    if ($k -lt [bigint]::Parse($end)) {throw "unexpected short train $tag"}
    $x = [bigint]::Parse($head[1])+[bigint]::Parse($point[0])+$k*[bigint]::Parse($head[4])
    $y = [bigint]::Parse($head[2])+[bigint]::Parse($point[1])+$k*[bigint]::Parse($head[5])
    $queries = @('18446744073709551616',"$huge $x $y","$huge","$end",
        "$huge $($x-3) $($y-4) 10 11","$($huge+1) $($x-3) $($y-4) 10 11",
        '0','1','0 0 0 20 12',('1'+'0'*1000))
    foreach ($t in @($s,($s+$p),($s+$free),($s+$free+$p),($s+$free+2*$p),
                     ($s+$interval-$p),($s+$interval))) {
        $queries += @("$($t-1)","$t","$($t+1)")
    }
    $answer = @($queries | & $cpp stream $src 50000 2>$null)
    if ($LASTEXITCODE) {throw "geometric stream $tag"}
    Assert-SameOutput "$tag beyond" $answer[0..1] @($beyond,'1')
    foreach ($mode in 'replay','auto') {
        $arg = if ($mode -eq 'auto') { '5000' } else { $cert }
        $seen = @($queries | & $query $mode $file $arg)
        if ($LASTEXITCODE) {throw "geometric $mode $tag"}
        Assert-SameOutput "$tag $mode" $seen $answer
    }
    Test-Audit $file $cert $huge.ToString() $doc $true
    $head[3] = ($k+2).ToString()
    $rows[$j] = $head -join ' '
    $rows | Set-Content -LiteralPath $doc -Encoding ascii
    Test-Audit $file $cert $huge.ToString() $doc $false
    $bad = Join-Path $temp 'wrong.scg'
    $raw = Get-Content -LiteralPath $cert -Raw
    $raw.Replace('next_R=', 'next_R=9') | Set-Content -LiteralPath $bad -Encoding ascii
    $failed = @(& $query replay $file $bad $huge 2>&1)
    if ($LASTEXITCODE -ne 3) {throw 'incorrect geometric clock was accepted'}
    Assert-SameOutput "$tag invalid clock" $failed @('UNKNOWN')
    Write-Output "PASS $tag, free flight, collision, turn, return and distant packet"
}

function Test-Mixed([string]$tag, [string]$beyond, [bool]$chart) {
    $file = "examples/$tag.txt"
    $cert = "certificates/$tag.scu"
    $doc = Join-Path $temp "$tag.life"
    $huge = [bigint]::Pow(10,100)
    $model = @(& $cpp proof "pattern:$file" 5000)
    if ($LASTEXITCODE) {throw "mixed discovery $tag"}
    Assert-SameOutput "$tag proposal" $model @(Get-Content -LiteralPath $cert)
    & $cpp dump "pattern:$file" 5000 $huge 2>$null | Set-Content -LiteralPath $doc -Encoding ascii
    if ($LASTEXITCODE) {throw "mixed dump $tag"}
    $rows = @(Get-Content -LiteralPath $doc)
    if ($rows[0] -notlike 'LIFE64 2 *') {throw 'missing TILE header'}
    $probes = @('18446744073709551616',"$end","$huge",'0','1','0 0 0 20 12',('1'+'0'*1000))
    foreach ($t in 904,1856,4560,88336,556320) {
        $probes += @("$($t-1)","$t","$($t+1)")
    }
    $seen = @{}
    $hits = @()
    foreach ($line in $rows) {
        $a = $line.Split(' ')
        if ($a[0] -ne 'TILE' -or $a[1] -eq '0' -or $seen[$a[1]]) {continue}
        $n = [bigint]::Parse($a[8])
        if ($n -le [bigint]::Parse($end)) {continue}
        $x = [bigint]::Parse($a[2])+$n*[bigint]::Parse($a[4])
        $y = [bigint]::Parse($a[3])+$n*[bigint]::Parse($a[5])
        $hits += "$huge $x $y"
        $probes += @("$huge $($x-3) $($y-4) 9 11","$($huge+1) $($x-3) $($y-4) 9 11")
        $seen[$a[1]] = $true
    }
    if (!$seen['1'] -or ($chart -and !$seen['2'])) {throw "missing large terms for $tag"}
    $requests = $hits+$probes
    $results = @($requests | & $cpp stream "pattern:$file" 5000 2>$null)
    if ($LASTEXITCODE) {throw "mixed stream $tag"}
    Assert-SameOutput "$tag distant cells" $results[0..$hits.Count] (@('1')*$hits.Count+@($beyond))
    foreach ($mode in 'auto','replay') {
        $arg = if ($mode -eq 'auto') { '5000' } else { $cert }
        $answers = @($requests | & $query $mode $file $arg)
        if ($LASTEXITCODE) {throw "mixed $mode $tag"}
        Assert-SameOutput "$tag $mode" $answers $results
    }
    Test-Audit $file $cert $huge.ToString() $doc $true
    $second = @(& $query dump $file $cert $huge)
    if ($LASTEXITCODE) {throw "mixed Lean export $tag"}
    Assert-SameOutput "$tag full exports" @($second | Sort-Object) @($rows | Sort-Object)
    $rows[1] = $rows[2]
    $rows | Set-Content -LiteralPath $doc -Encoding ascii
    Test-Audit $file $cert $huge.ToString() $doc $false
    Write-Output "PASS $tag, independent search, replay, remote windows and both huge exports"
}

function Test-Query([string]$file, [string]$cert, [string]$tag, [string]$expected, [string]$end='18446744073709551615') {
    $doc = Join-Path $temp "$tag.life"
    $src = "pattern:$file"
    & $cpp dump $src 64 $end 2>$null | Set-Content -LiteralPath $doc -Encoding ascii
    if ($LASTEXITCODE) { throw "dump $tag" }
    $first = (Get-Content -LiteralPath $doc -TotalCount 2)[1] -split ' '
    $x = [bigint]::Parse($first[2])
    $y = [bigint]::Parse($first[3])
    $outside = [bigint]::Parse($end) + 4096
    $lines = @('0','55','56','57','59','60','64','1234567890',$end,"$end $x $y",
        "$end -$outside 0","$end $outside $outside",
        "$end -170141183460469231731687303715884105728 0",
        "$end 170141183460469231731687303715884105727 170141183460469231731687303715884105727",
        '0 32 32','56 56 54','104 2 1')
    $answer = @($lines | & $cpp stream $src 64 2>$null)
    if ($LASTEXITCODE) { throw "C++ stream $tag" }
    Assert-SameOutput "$tag expected" @($answer[8],$answer[9],$answer[10],$answer[11]) @($expected,'1','0','0')
    foreach ($box in @("0 23 16 13 7","56 -12 -11 14 8","$end $($x-4) $($y-5) 12 10","$end 32 9223372036854775853 16 8")) {
        $parts = $box.Split(' ')
        $window = @(& $cpp view $src 64 @parts 2>$null)
        if ($LASTEXITCODE) { throw "C++ view $tag" }
        $lines += $box
        $answer += $window
    }
    $streamed = @($lines | & $cpp stream $src 64 2>$null)
    if ($LASTEXITCODE) { throw "C++ stream windows $tag" }
    Assert-SameOutput "$tag stream windows" $streamed $answer
    foreach ($which in @('auto','replay')) {
        $option = if ($which -eq 'auto') { '64' } else { $cert }
        $seen = @($lines | & $query $which $file $option)
        if ($LASTEXITCODE) { throw "Lean stream $which $tag" }
        Assert-SameOutput "$tag $which" $seen $answer
    }
    Test-Audit $file $cert $end $doc $true
    $printed = Join-Path $temp "$tag-lean.life"
    & $query dump $file $cert $end | Set-Content -LiteralPath $printed -Encoding ascii
    if ($LASTEXITCODE) { throw "Lean dump $tag" }
    Assert-SameOutput "$tag unordered tiles" @(Get-Content -LiteralPath $printed | Sort-Object) @(Get-Content -LiteralPath $doc | Sort-Object)
    Write-Output "PASS $tag, $($answer.Count) lines per reader, checked dumps in both directions"
}

Push-Location -LiteralPath $root
try {
    $dense = 'spacefiller2-64.txt'
    $scr = 'certificates/spacefiller2.scr'
    $inward = 'examples/inside-four.txt'
    $outward = 'examples/outside-4.txt'
    $paths = 'certificates/inside-four.scp'
    $lines = 'certificates/outside-4.scl'
    Test-Query $dense $scr dense '85070591730234616004194232410763690221'
    Test-Query $inward $paths inner '85070591730234616004194232410763690241'
    Test-Query $outward $lines outer '85070591730234616004194232410763690241'
    $huge = [bigint]::Pow(10,100)
    # Use the same orbit twice. Extra dead rows make the conservative
    # area estimate choose the paged reader without translating the seed.
    $padded = Join-Path $temp 'tall.txt'
    @(Get-Content -LiteralPath $dense) + @(('.'*64))*448 |
        Set-Content -LiteralPath $padded -Encoding ascii
    $batch = @(for ($i=0; $i -lt 2048; $i++) {
        $t = if ($i % 11 -eq 0) { $i % 64 } else { $huge+$i }
        if ($i % 3 -eq 1) { "$t $(($i*17)%128-32) $(($i*53)%128-32)" }
        elseif ($i % 29 -eq 0) { "$t $(($i*13)%100-20) $(($i*67)%100-20) 16 12" }
        else { "$t" }
    })
    $expected = @($batch | & $cpp stream "pattern:$dense" 64 2>$null)
    if ($LASTEXITCODE) { throw 'C++ large batch' }
    foreach ($mode in 'auto','replay') {
        $param = if ($mode -eq 'auto') { '64' } else { $scr }
        $observed = @($batch | & $query $mode $dense $param)
        if ($LASTEXITCODE) { throw "Lean large batch $mode" }
        Assert-SameOutput "large batch $mode" $observed $expected
    }
    $subset = $batch[0..127]
    $reference = @($subset | & $cpp stream "pattern:$dense" 64 2>$null)
    if ($LASTEXITCODE) { throw 'C++ page batch' }
    $paged = @($subset | & $query --size 64x512 replay $padded $scr)
    if ($LASTEXITCODE) { throw 'Lean page batch' }
    Assert-SameOutput 'paged batch' $paged $reference
    Write-Output "PASS 2048 queries on each eager reader, 128 on padded input with pages"
    $n = [bigint]::Divide($huge-56,4)
    $count = 1457 + 150*$n + 4*$n*($n-1)
    Test-Query $dense $scr successor '85070591730234616022640976484473241797' '18446744073709551616'
    Test-Query $inward $paths huge ($count+20).ToString() $huge.ToString()
    Test-Query 'examples/contact.txt' 'certificates/contact.scj' touching ($count+85+4*$n).ToString() $huge.ToString()
    Test-Query 'examples/pass-by.txt' 'certificates/pass-by.scj' passby ($count+10).ToString() $huge.ToString()
    Test-Query 'examples/overtake.txt' 'certificates/overtake.scj' overtake ($count+14).ToString() $huge.ToString()
    Test-Query 'examples/overtake-bad.txt' 'certificates/recovered.scx' recovered ($count+9).ToString() $huge.ToString()
    Test-Query 'examples/annihilation.txt' 'certificates/annihilation.scx' vanished $count.ToString() $huge.ToString()
    $incoming = @('56','107','108','109','112','113','114','115','116','117','119','120','121',
        '113 83 56','113 75 48 18 18','117 75 48 18 18')
    $truth = @($incoming | & $cpp stream pattern:examples/overtake-bad.txt 64 2>$null)
    if ($LASTEXITCODE) {throw 'collision stream'}
    foreach ($mode in 'auto','replay') {
        $opt = if ($mode -eq 'auto') { '64' } else { 'certificates/recovered.scx' }
        $got = @($incoming | & $query $mode examples/overtake-bad.txt $opt)
        if ($LASTEXITCODE) {throw "collision reader $mode"}
        Assert-SameOutput "collision $mode" $got $truth
    }
    $failed = @(& $query replay examples/overtake-bad.txt certificates/rejected/overtake-bad.scj 113 2>&1)
    if ($LASTEXITCODE -ne 3) { throw "accepted false independent trajectories" }
    Assert-SameOutput 'reject independent trajectories' $failed @('UNKNOWN')
    foreach ($bad in 'same-count') {
        foreach ($which in 'auto','replay') {
            $opt = if ($which -eq 'auto') { '64' } else { "certificates/rejected/$bad.scj" }
            $rejected = @(& $query $which "examples/$bad.txt" $opt $huge.ToString() 2>&1)
            if ($LASTEXITCODE -ne 3) { throw "wrong status on $which $bad" }
            Assert-SameOutput "reject $which $bad" $rejected @('UNKNOWN')
        }
    }
    Test-Audit $inward $paths ($huge+1).ToString() "$temp/huge.life" $false
    $badContact = @(& $query replay 'examples/contact-bad.txt' 'certificates/rejected/contact-bad.scj' $huge.ToString() 2>&1)
    if ($LASTEXITCODE -ne 3) { throw 'unexpected contact acceptance' }
    Assert-SameOutput 'reject false contact' $badContact @('UNKNOWN')
    Test-Audit $inward $paths $end "$temp/outer.life" $false
    Test-Audit $outward $lines $end "$temp/inner.life" $false
    Test-Audit $dense $scr '18446744073709551614' "$temp/dense.life" $false
    & $cpp dump "file:$dense" 64 55 2>$null | Set-Content -LiteralPath "$temp/prefix.life" -Encoding ascii
    if ($LASTEXITCODE) { throw 'prefix dump' }
    Test-Audit $dense $scr '55' "$temp/prefix.life" $true
    $correct = Get-Content -LiteralPath "$temp/dense.life" -Raw
    $correct.Replace('TILE 2 20 24 -2 0 0 -2','TILE 2 21 24 -2 0 0 -2') |
        Set-Content -LiteralPath "$temp/shift.life" -Encoding ascii
    $correct.Replace('TILE 1 32 24 0 -2 0 0','TILE 1 30 24 0 -2 0 0') |
        Set-Content -LiteralPath "$temp/duplicate.life" -Encoding ascii
    Test-Audit $dense $scr $end "$temp/shift.life" $false
    Test-Audit $dense $scr $end "$temp/duplicate.life" $false
    foreach ($mode in 'auto','replay') {
        $opt = if ($mode -eq 'auto') { '64' } else { $scr }
        $reject = @(& $query $mode 'examples/late-block.txt' $opt $end 2>&1)
        if ($LASTEXITCODE -ne 3) { throw "unexpected exit $LASTEXITCODE on $mode trap" }
        Assert-SameOutput "trap $mode" $reject @('UNKNOWN')
    }
    $rect = 'examples/rectangle.txt'
    $small = @(& $cpp solve 25x35 "file:$rect" 64 2>$null)
    if ($LASTEXITCODE -or $small.Count -ne 2) { throw 'solve 25x35' }
    Assert-SameOutput 'rectangular solve' @($small[1].Split(' ')[1]) @('population=85070591730234616004194232410763690221')
    $right = @(& $query --size 25x35 auto $rect 64 $end)
    if ($LASTEXITCODE) { throw 'Lean solve 25x35' }
    Assert-SameOutput 'rectangular Lean solve' $right @('85070591730234616004194232410763690221')
    $wrong = @(& $query --size 35x25 auto $rect 64 $end 2>&1)
    if ($LASTEXITCODE -ne 2) {throw "Lean accepted incorrect initial size, $wrong" }
    $wrong = @(& $cpp solve 35x25 "file:$rect" 64 2>&1)
    if ($LASTEXITCODE -ne 1) {throw "C++ accepted incorrect initial size, $wrong" }
    $seed = '42'
    $photo = "$temp/random.txt"
    & $cpp initial --size 65x7 $seed | Set-Content -LiteralPath $photo -Encoding ascii
    if ($LASTEXITCODE) { throw 'generate custom size' }
    $grid = @(Get-Content -LiteralPath $photo)
    if ($grid.Count -ne 7 -or @($grid | Where-Object { $_.Length -ne 65 }).Count) {throw '65x7 layout'}
    $outSeed = @(& $cpp solve 65x7 $seed 50000 2>$null)
    if ($LASTEXITCODE) { throw 'solve custom seed' }
    $outFile = @(& $cpp info "file:$photo" 50000 0 $end --size=65x7 2>$null)
    if ($LASTEXITCODE) { throw 'replay custom seed' }
    Assert-SameOutput 'seed/file equivalence' $outFile $outSeed
    $old = @(& $cpp initial 9553)
    $default = @(& $cpp initial 9553 --size 64)
    Assert-SameOutput '64x64 compatibility' $old $default
    foreach ($bad in '0','1x0','0x1','4097','2x4097','43x','1x2x3','-5') {
        $message = @(& $cpp solve $bad $seed 64 2>&1)
        if ($LASTEXITCODE -ne 1) {throw "expected size rejection for $bad"}
    }
    Write-Output 'PASS dimension guard, 10 rejected inputs, legacy and variable sizes'
    $xy = 'examples/beyond.xy'
    $t0 = [bigint]::Pow(2,64)
    $k0 = [bigint]::Divide($t0-110,4)
    $x0 = 83+2*$k0
    $y0 = 56+$k0
    $probe = @('0',"$end","$t0","$t0 $x0 $y0","$t0 $x0 $y0 4 3","$($t0+4)","$huge")
    $sparseAnswer = @('270','85070591730234616022640976484473241811',
        '85070591730234616022640976484473241871','1','O...','....','....',
        '85070591730234616059534464631892345135',($count+68).ToString())
    $observed = @($probe | & $query points $xy 64)
    if ($LASTEXITCODE) { throw 'sparse query' }
    Assert-SameOutput 'sparse boundary' $observed $sparseAnswer
    $rows = @(Get-Content -LiteralPath $xy)
    $translated = Join-Path $temp 'translated.xy'
    $dx = -[bigint]::Pow(10,105)
    $dy = [bigint]::Pow(10,107)
    @($rows + @($rows[0]) | ForEach-Object {
        $a,$b = $_.Split(' ')
        "$([bigint]::Parse($a)+$dx) $([bigint]::Parse($b)+$dy)"
    }) + @('') | Set-Content -LiteralPath $translated -Encoding ascii
    $probe[3] = "$t0 $($x0+$dx) $($y0+$dy)"
    $probe[4] = "$($probe[3]) 4 3"
    $observed = @($probe | & $query points $translated 64)
    if ($LASTEXITCODE) { throw 'translated points' }
    Assert-SameOutput 'translated and repeated points' $observed $sparseAnswer
    $wrong = @(& $query --size 4096 points $xy 64 $t0 2>&1)
    if ($LASTEXITCODE -ne 2) {throw "Lean accepted out-of-range sparse cells, $wrong"}
    '4 5 6' | Add-Content -LiteralPath $translated -Encoding ascii
    $wrong = @(& $query points $translated 64 $t0 2>&1)
    if ($LASTEXITCODE -ne 2) {throw "Lean accepted malformed sparse input, $wrong"}
    $rows = @(Get-Content -LiteralPath $rect)
    $sparseRect = Join-Path $temp 'rectangle.xy'
    @(for ($y=0; $y -lt $rows.Count; $y++) {
        for ($x=0; $x -lt $rows[$y].Length; $x++) {
            if ($rows[$y][$x] -eq 'O') {"$x $y"}
        }
    }) | Set-Content -LiteralPath $sparseRect -Encoding ascii
    $observed = @(& $query --size 25x35 points $sparseRect 64 $t0)
    if ($LASTEXITCODE) {throw 'sparse rectangle'}
    Assert-SameOutput 'bounded points' $observed @('85070591730234616022640976484473241797')
    Write-Output 'PASS sparse input, huge translations, collision, size and syntax guards'
    Test-Linear examples/gun.txt gun 0 120 20 '3074457345618258644'
    Test-Linear twin-guns64.txt twin-guns 0 60 20 '6148914691236517288'
    Test-Linear examples/seed9553.txt puffer 4096 288 32 '2049638230412172937'
    Test-Geometry saw195-64.txt saw195 4560 120 18360 551760 '554109522525848658'
    Test-Geometry saw201.txt saw201 1856 460 7360 86480 '1665416656928591173'
    Test-Mixed mixed '708921597751955150447603025313689196' $true
    Test-Mixed two-clocks '2219526179454439831' $false
    Test-Fleet same-count 3072 1496 1496
    Test-Fleet late-block 6144 3075 3075
    Test-Fleet contact-bad 4096 1865 1870
    Write-Output "PASS $script:total cross-checks"
} finally {
    Pop-Location
    $path = [IO.Path]::GetFullPath($temp)
    if ([IO.Path]::GetDirectoryName($path) -eq [IO.Path]::TrimEndingDirectorySeparator($folder) -and
        [IO.Path]::GetFileName($path) -match '^superca-[0-9a-f]{32}$') {
        Remove-Item -LiteralPath $path -Recurse -Force
    }
}
