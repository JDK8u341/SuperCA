# 二维递推、验证和整盘导出

SuperCA 在整数平面上执行 Conway Life。任意有限矩形都可以作为搜索起点，当前文件前端允许每边 1 到 4096 格。输入矩形外的初始格子全死，之后没有边界。下面的搜索、验证和查询是三个独立步骤。

## 从一份普通文本开始

以下命令在仓库根目录执行。构建方法见 [README](README.md)。立刻复现实验只需要 C++ 程序和样例文件。独立核验还需要 Lean 4.36.0 和 PowerShell 7。

~~~powershell
$t = '18446744073709551616'
$src = 'examples/rectangle.txt'
./superca.exe solve 25x35 "file:$src" 64 0 56 60 $t
./superca.exe proof "pattern:$src" 64 | Set-Content -Encoding ascii local.scr
./superca.exe verify "pattern:$src" 64 local.scr $t
./superca.exe dump "pattern:$src" 64 $t | Set-Content -Encoding ascii local.life
pwsh -File proof/query.ps1 --size 25x35 audit $src local.scr $t local.life
~~~

这里的 `64` 是尝试建立递推的代数预算，`$t` 才是查询时刻。`solve` 接受十进制随机种子或矩形文件，`pattern:` 还能自动测量文本。若输入的行宽不等、尺寸不符或含有未知符号，程序会报错。`proof` 只把结构和相位系数写到标准输出。`verify` 从第 0 代重建并验证这个候选，`audit` 还会比对指定时刻的实际导出文件。

要把输入与证明一起保存，可以让 C++ 生成一个独立的 Lean 源文件。

~~~powershell
./superca.exe lean "pattern:$src" 64 $t | Set-Content -Encoding utf8 Reproduce.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Reproduce.lean
~~~

`Generated.everyCell` 与 `Generated.everyPopulation` 对所有自然数时刻成立。`Generated.atTarget` 证明指定的数值。生成源文件本身不表示证明已经通过。像处理其他源代码一样，只运行你信任的 Lean 文件。若只拿到了不可信的证书文本，使用 `replay` 或 `audit` 模式读取。

## 搜索的数学目标

固定启动时刻 \(T\) 和正周期 \(P\)。对 \(t\ge T\) 写成 \(t=T+r+nP\)，其中 \(0\le r<P\)。每个相位有独立的形状和人口多项式。

\[
N(T+r+nP)=a_r+b_r n+c_r\frac{n(n-1)}{2},\qquad c_r>0.
\]

这给出了每个相位的精确二阶差分。[Growth.certified](proof/Growth.lean) 还证明，对所有足够大的整数时刻，人口同时有正的二次下界和有限的二次上界。搜索会参考连续数轮的差分来筛选周期。仅凭这些观测，无法知道下一轮甚至下一个格子是否正确。

下面的表格列出可复现的搜索。输入来自 [样例说明](examples/README.md)，拟合器只接收棋盘和预算。`a,b,c` 对应相位零。不同预算可能找到不同的起点或几何表示。

| 初态文件 | 搜索预算 | T | P | a, b, c | 格式 |
|---|---:|---:|---:|---|---|
| [25×35 矩形](examples/rectangle.txt) | 64 | 56 | 4 | 1457, 150, 8 | SCR2 |
| [Max 131](examples/max131.txt) | 500 | 56 | 4 | 1337, 146, 8 | SCR2 |
| [移动的增长中心](examples/rake-breeder.txt) | 5000 | 904 | 60 | 5646, 285, 15 | SCR2 |
| [p90 rake factory](examples/p90-rake-factory.txt) | 1080 | 720 | 180 | 3705, 627, 90 | SCB3 |
| [同一 p90 输入](examples/p90-rake-factory.txt) | 5000 | 1624 | 180 | 7929, 1097, 90 | SCR2 |
| [直线可分的四艘飞船](examples/outside-4.txt) | 500 | 56 | 4 | 1477, 150, 8 | SCL4 |
| [两片分离增长区](examples/diverging.txt) | 2500 | 904 | 60 | 11292, 570, 30 | SCM7 |
| [四片增长区](examples/four-ways.txt) | 2050 | 1688 | 180 | 31820, 4404, 360 | SCT8 |
| [主体投影内的飞船](examples/inside-four.txt) | 64 | 56 | 4 | 1477, 150, 8 | SCP9 |
| [追越](examples/overtake.txt) | 64 | 56 | 4 | 1471, 150, 8 | SCJ10 |
| [默认斜晶格追越](examples/tilted.py) | 1984 | 1624 | 180 | 7943, 1097, 90 | SCJ10 |
| [双开关引擎](examples/double-switch.txt) | 250000 | 129024 | 32256 | 101080, 37657, 4956 | SCB3 |
| [通道](examples/channel.txt) | 51000 | 25400 | 12700 | 142940, 164879, 63500 | SCW5 |
| [对角分叉](examples/diagonal.txt) | 85000 | 56448 | 14112 | 274978, 139052, 28224 | SCF6 |

## 晶格怎样表示二维区域

一幅 SCR2 图由原点 \(o\)、两个整向量 \(u,v\)、每周期漂移 \(d\) 和截断宽度 \(h_x,h_y\) 定义。对任意查询点 \(p\)，先减去漂移 \(q=p-nd\)，然后计算

\[
D=\det(u,v)>0,\quad i=\left\lfloor\frac{\det(q-o,v)}{D}\right\rfloor,\quad
j=\left\lfloor\frac{\det(u,q-o)}{D}\right\rfloor.
\]

向负无穷取整决定晶格边界上格子的归属。记 \(C_h(i)=\max(-1-h,\min(h,i))\)，\(I(i)=\max(i,-1-i)\)。查询只用到下面这对量。

\[
\begin{aligned}
q' &= q+(C_{h_x}(i)-i)u+(C_{h_y}(j)-j)v,\\
z &= \max(0,I(i)+I(j)-n-h_x-h_y-4).
\end{aligned}
\]

对照相位 \(r\) 的有限字典，检查 \((q',z)\) 是否存在即可。字典由第 \(T+r\) 代的真实活格在 \(n=0\) 时构造。偏斜的 \(u,v\) 以及非零 \(d\) 都允许。例如 rake breeder 的每周期漂移为 (30,0)，两个基向量为 (45,15)、(30,30)。

1. 搜索器沿多个方向取凸包支撑点，从位移尝试基向量和漂移。两帧之间无法匹配的格子给出截断宽度的下界和总宽度的约束。
2. 验证器从初态重演到 \(T\)，检查一个完整周期、各相位的逆像数量和回到下一轮的接缝。对所有相位，有限字典展开后的第零轮必须与实际图样相符。
3. [Lattice](proof/Lattice.lean) 和 [Regions](proof/Regions.lean) 证明在给定几何条件下，远期任意一个局部更新涉及的邻域都能回到已经覆盖的情形。这个论证也覆盖字典外的死格。[Verify](proof/Verify.lean) 由此把有限检查推广到所有未来时间。

## 扩充几何结构

- **SCB3 增长带**把不断出现的一列列新区域按年龄分开。第 \(m\) 批的纵向增长取决于 \(n-m\)。[BandPull](proof/BandPull.lean) 证明局部邻域的回拉，[BandPoly](proof/BandPoly.lean) 计算人口。SCW5 允许弯折，SCF6 允许分叉。
- **SCM7 与 SCT8** 用移动的直线组合多片独立增长区。分界线的速度及每侧的支撑范围需要逐项验证。树的叶子可以有不同的晶格。[Guards](proof/Guards.lean) 和 [Mosaic](proof/Mosaic.lean) 给出组合规则。
- **SCL4、SCP9、SCJ10** 在主体上叠加周期运动部件。SCL4 使用移动直线，SCP9 检查轨迹上是否会共用邻域，SCJ10 允许共用邻域并直接检查联合更新。三者都验证部件的周期位移。叠加人口还要求同一活格没有重复计数。

### 有界人口的反证

`SCV12 T P` 只保存起点与周期。复核器重算初态到第 T 代，再用下一周期的快照猜测速度组。它独立演化每个组，逐相位检查任意未来周期的邻域分离，并验证一个周期后的整组平移等式。若 P 不在分速度组的候选范围内，就要求整个棋盘精确平移或循环。整盘平移允许起止相位有重叠。Lean 的 [Fleet](proof/Fleet.lean) 允许任意有限组数和整数速度，[FleetDecision](proof/FleetDecision.lean) 证明两组之间的分离检测是充要的。可执行的分组搜索只尝试有限的速度和周期。

`examples/same-count.txt` 是正反两种证书差别的实例。第 110 代独立模型算对人口却算错两个格子。只观察 64 代会返回 UNKNOWN。搜索到第 3072 代可获得 `SCV12 3072 12`。从此每个相位都只有 1496 个活格。[FleetCases](proof/FleetCases.lean) 证明它无法通过任何要求持续二次增长的正确验证器。

~~~powershell
./superca.exe proof file:examples/same-count.txt 3072
./superca.exe verify file:examples/same-count.txt 3072 certificates/same-count.scv 110 3072 18446744073709551616
./superca.exe lean file:examples/same-count.txt 3072 18446744073709551616 | Set-Content -Encoding utf8 Finite.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Finite.lean
~~~

### 有限碰撞和出射周期

SCX11 允许两组周期平移的格子发生一次有限相互作用。搜索从观测到的部件和主体拟合出一个共同周期。沿一条法向量检查两个部件在独立阶段每个相位的间距和相对速度。间距随周期数线性减小，所以只要最末一轮的邻域仍然分离，之前也都安全。沿另一条法向量，检查主体的增长上界，确保入射、碰撞和出射三个阶段都与主体分离。程序只在碰撞附近对部件联合模拟，直到整组消失或出现新的平移周期。没有满足这些条件的证据时，该候选会被放弃。

格式为 `SCX11 skip span hx hy qx qy dx dy`，随后两行各为 `xmin ymin xmax ymax vx vy`，最后是一份主体的 SCR2 证书。两组格子按行依次从起点分出。`h` 是主体与两组格子的分界法向量，`q` 用于区分两组格子，`d` 是出射后的每周期位移。`skip` 表示跳过多少个独立周期，`span` 表示联合模拟多少个周期。验证器还要检查下一个完整周期的闭合。相位系数只描述主体，查询会另加正确阶段的部件数量。C++ 限制 `skip·P≤10000000` 和 `0<span·P≤16384`。这些限制约束局部证书的构造和验证。验证成功后，目标查询时间可以任意大。Lean 的稀疏初态搜索允许任意大的 `skip`。

[完全相消](examples/annihilation.txt) 的两艘飞船在第 97 代开始偏离独立飞行预测，到第 107 代都消失了。验证器仅观察前 64 代，选择 `skip=9`、`span=4`，还会单独重演碰撞附近的局部棋盘。把滑翔机向右移 k 格、另一艘船向下移 k 格，这两个时刻分别变成 `97+4k` 和 `107+4k`。[Annihilation.delayed](proof/Annihilation.lean) 证明对任意有限观察长度，总能选到更晚才发生相互作用的例子，而且碰撞结束后每一格都与去掉两艘船的轨道相同。整个族都满足二次增长。

例如 [追越碰撞](examples/overtake-bad.txt) 的搜索预算为 64，起点 56，周期 4。`skip=13`、`span=3`，故从第 108 代开始联合模拟，第 120 代起按出射周期查询。[斜晶格碰撞](examples/tilted.py) 使用完全相同的规则，起点 1624，周期 180，`skip=2`、`span=1`。此分支的程序入口和证书见 [验证器](encounter_check.hpp) 及 [搜索器](encounter_search.hpp)。

### 两个移动部件靠近时如何验证

把视角随其中一个部件移动。另一个部件与其相对位移为仿射函数。对主体，在一段有限前缀之后，按周期序号的余数分类，晶格内的相对查询退化为固定键与一个形如 \(\max(0,z+ak)\) 的整数带号。只需检查进入和离开截断边界、命中字典带号、其他部件经过，以及相邻时刻。相遇可以发生在非常远的未来。

[Changes](proof/Changes.lean) 证明未列出的时刻不会出现新的局部取值。[Contact](proof/Contact.lean) 在每个可能改变的邻域检查 B3/S23 更新。[Sweep.check_eq](proof/Sweep.lean) 证明逐相位推进的快速实现与参考检查完全等价。[ContactDecision.decide_contact](proof/ContactDecision.lean) 的充要性有明确前提，包括给定的周期运动和通过验证的剩余模型。自动分解仍受搜索范围限制。

搜索时会尝试把能追溯到第 0 代的飞船从初态中去掉，用剩余区域的中心估算晶格原点。大量发射物可能挤占候选名额，故也按周围空隙排序。轴符号改变时，半开区间的边界格可能换侧，搜索会检查不同的正定向基。所有候选最终接受相同的验证。

## 文本证书和整盘文件

以 [rectangle.scr](certificates/rectangle.scr) 为例，`SCR2` 首行字段顺序是 `T P ox oy ux uy vx vy dx dy hx hy`，后面有 \(P\) 行 `a b c`。字典不随证书传输。校验时从给定初态重新生成它。要验证某个确切输入，需要同时保存输入与证书。

`SCL4`、`SCP9` 和 `SCJ10` 在 SCR2 主体之前写入部件数及逐层的分区条件。SCL4 每行给出法向量、阈值和每周期位移。两种轨迹格式每行给出根相位包围盒的最小与最大坐标、每周期位移、步长、步长内的晶格位移和有限前缀长度。主体的系数不含剥离出的飞船。其他格式的精确读法见 [BandInput](proof/BandInput.lean)、[BendInput](proof/BendInput.lean)、[ForkInput](proof/ForkInput.lean) 和 [MosaicInput](proof/MosaicInput.lean)。

二维尾部的 `dump` 使用 `LIFE64 2 项数 人口` 作为表头。每一行 `TILE dim x y ax ay bx by h` 表示一组活格。记 \(p=(x,y),a=(a_x,a_y),b=(b_x,b_y)\)。

| dim | 活格集合 | 数量 |
|---:|---|---:|
| 0 | 单点 \(p\) | 1 |
| 1 | \(p+i a,\;0\le i\le h\) | \(h+1\) |
| 2 | \(p+i a+j b,\;i,j\ge0,\;i+j\le h\) | \((h+1)(h+2)/2\) |

索引 \(i,j\) 是整数，端点包含在内。直接存储的前缀可使用第一版文件。审计会检查表头、项数、人口和各个几何项，允许重新排列。另一组表示同一活格集合的几何分解未必通过同一次审计。[Export.exact](proof/Export.lean) 证明输出无遗漏和重复，[Dump.audit_sound](proof/Dump.lean) 证明通过审计的文件与真实演化一致。

## 什么会骗过有限观察

| 用来猜测的条件 | 可复现的反例 | Lean 证明 |
|---|---|---|
| 观察 104 张正确棋盘 | [late-block](examples/late-block.txt) 在第 104 代多出 (2,1) | [Transient](proof/Transient.lean) |
| 活格永不相交 | [contact-bad](examples/contact-bad.txt) 在第 6 代多出 (62,65) | [ContactTrap](proof/ContactTrap.lean) |
| 同时对照人口与早期整盘 | [same-count](examples/same-count.txt) 在第 110 代仍有 4173 个活格，但有两个格子错误 | [Passing](proof/Passing.lean) |
| 移动部件暂时独立 | [overtake.py](examples/overtake.py) 的错误版本在第 \(113+4k\) 代出现差异 | [Overtake](proof/Overtake.lean) |
| 加入正在增长的背景 | [tilted.py](examples/tilted.py) 的错误版本在第 \(113+4k\) 代漏掉 \((120+2k,49)\) | [Standoff](proof/Standoff.lean)、[Tilted](proof/Tilted.lean) |
| 检查所有无符号 64 位时间 | 有限点集的错误预测可在 \(2^{64}\) 才第一次出错，所需初态可用稀疏坐标输入 | [Beyond](proof/Beyond.lean) |
| 只在固定相位上检查碰撞 | 对每个指定的 T≥113 都有首次错误恰好在 T 的有限初态，且修正后的轨道是二次增长 | [Delayed](proof/Delayed.lean) |

表中的差异指候选叠加公式与真实演化的差异。前端会拒绝相应的错误证书。对某一公式的反证不排除其它模型。更强的否定结果需要明确量词和比较范围。例如 [NoLayers](proof/NoLayers.lean) 对指定增长区证明了所需的最少区域数，[Placements](proof/Placements.lean) 对给定部件的一整个无限平移范围给出充要条件。

## 复杂度与适用范围

固定成功建立的索引后，查询通过除法选择周期和相位，再访问有限模型。超长周期会从检查点补算有限的相位。计算量取决于索引、检查点间隔、整数位数和所需输出。任意精度时刻的读入耗时随位数增长，无法在位复杂度模型中声称绝对常数时间。固定模型的二维几何项数有与目标时刻无关的上界。打印所有坐标至少要写出人口那么多对整数。

[BitBounds](proof/BitBounds.lean) 证明，从宽度 \(W\)、高度 \(H\) 的合法矩形出发，第 \(t\) 代的人口至多为 \((W+2t)(H+2t)\)。因此即使没有证书，当 \(t<2^{64}\) 时也有一个保守的 131 位无符号上界。这个上界不意味着存在达到它的初态。C++ 为 64 位时间保留的有符号 128 位快速路径会在建立二维索引时检查各相位人口多项式是否适合该范围。对于成功验证的二次增长，时间有 \(b\) 个二进制位时，人口最终需要 \(2b+O(1)\) 位。这里常数取决于固定的模型。

- C++ 支持文件、随机种子和多种递推分支。没有证书时，能覆盖的前缀仍然可以查询，超出的时间返回 `UNKNOWN`。增加预算不保证一定成功。
- Lean 的 `auto` 是独立的有限搜索器。它能猜测单晶格、直线分层、带轨迹的叠加和有限碰撞。`replay` 还可以复核其余二维证书。相对完备性只针对实际枚举的候选池。
- 通用正确性定理针对 Lean 定义的数学对象和可执行函数。具体大型实例使用 `native_decide`，依赖本机 Lean 编译器及运行时。C++ 源码和机器指令不在该形式化证明范围内。旧的发射流和几何时间模型另见 [GEOMETRIC](GEOMETRIC.md)。

完整证明入口与复验方法见 [proof/README](proof/README.md)。

## 周期发射与线性增长

`SCE13 T P vx vy H E` 后面是 H 个运动组和 E 个新批次。每组第一行是 `dx dy count`，接着逐行列出坐标。以每周期平移 v 的发射源为原点，第一组是相对位移为零的主体，其余组的 d 是相对位移。批次初态在刚生成时已经扣除了 v。

在第 `T+r+nP` 代，先对每一组单独演化 r 代。运动组均加上 `nv+nd`，批次则加上 `nv+jd`，其中 `0 ≤ j < n`。同一相位的人口满足 `A(r)+n B(r)`，其中 B 是该相位单批的总人口。验证器要求每个相位的 B 都为正。

1. 直接演化到 T，核对运动组并集。检查主体在 P 代后能精确复现自身并生成一批新格。其余部件和新批次各自平移闭合。
2. 逐相位验证同龄、不同龄和运动组之间的邻域分离。不等龄的相对坐标差可写作 `(p+d-q)+(n-1-j)d+j(d-e)`，两个自由系数都是非负数。一个向量消失时可以精确求解一维整数交点。其余情况用分离轴给出充分条件。
3. 每个运动组的活格只需一个点。每个批次的活格只需一条包含 n 个点的线段。n 为零时不输出批次。静止沉积物按生成顺序导出，运动流按年龄递增导出。Lean 证明两种方向都覆盖相同的棋盘。

C++ 对 SCE13 重放会按 T 和 P 重新发现分组，逐个核对证书中的参数，要求使用导出器的规范分组和顺序。Lean 独立检查给出的分组，可以接受其他有效分解。文本接口将 P 限在 1 至 512。该限制不约束查询时间。实例及正式证明见 [LinearCases](proof/LinearCases.lean)。
