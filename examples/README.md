# 测试初态与来源

绝大部分初态使用普通矩形文本。[beyond.xy](beyond.xy) 使用每行两个有符号整数的稀疏格式，可用 `python examples/beyond.py` 重新生成。坐标从 (0,0) 开始，横轴向右，纵轴向下。源文件只保留格子的初始状态。碰撞、反射、平移和裁剪均在建模前完成。编译器不会读取本表或通过文件名选用算法。

## 基础图样

| 初态 | 尺寸 | 初始活格 | 作者或来源 |
|---|---:|---:|---|
| [rectangle](rectangle.txt) | 25×35 | 187 | Tim Coe 的 [Spacefiller 2](https://conwaylife.com/wiki/Spacefiller_2)，原图移至 (20,15) 后补死格得到根目录的 [64×64 版](../spacefiller2-64.txt) |
| [max131](max131.txt) | 64×64 | 131 | [iNoMed 公布的 Max 变体](https://conwaylife.com/forums/viewtopic.php?p=155703)，补死格 |
| [double-switch](double-switch.txt) | 64×64 | 64 | [dani 和 Luka Okanishi 的 26×18 图样](https://conwaylife.com/forums/viewtopic.php?p=167159)，补死格 |
| [rake-breeder](rake-breeder.txt) | 398×405 | 3149 | Achim Flammenkamp，1994，`rake-breeder.rle` |
| [p90-rake-factory](p90-rake-factory.txt) | 288×129 | 2097 | Dieter Leithner，1994，`p90-rake-factory.rle` |
| [breeder](breeder.txt) | 749×338 | 4060 | Bill Gosper，`breeder.lif` |
| [switch-engine-breeder](switch-engine-breeder.txt) | 85×164 | 707 | Helmut Postl，1997，`switch-engine-breeder.rle` |
| [channel](channel.txt) | 647×262 | 3682 | David Bell，1996，`p100-H-channel-breeder.rle` |
| [diagonal](diagonal.txt) | 152×94 | 878 | David Bell，2005，使用 Hartmut Holzwart 的部件，`c4-diag-switch-engines.rle` |

表中六个带 RLE 或 Life 文件名的初态来自 [Golly 3.3 源码归档](https://deb.debian.org/debian/pool/main/g/golly/golly_3.3.orig.tar.gz) 的 `Patterns/Life/Breeders` 图样集，转换成等宽的死活格矩阵。这里只用这些初始状态做可复现实验。根目录里的 Sawtooth 与双炮资料见[几何递推说明](../GEOMETRIC.md)。项目原创代码的许可见 [LICENSE](../LICENSE)，第三方图样保持各自来源的许可与署名。

## 组合、扰动和反例

- [spark](spark.txt) 在 64×64 基准图的 (0,0) 增加一个下一代死亡的孤立格。[late-block](late-block.txt) 在同一角落增加 2×2 方块。后者会产生延迟干扰。
- [outside-1](outside-1.txt) 和 [outside-4](outside-4.txt) 分别增加 1 艘和 4 艘在主体外侧运动的滑翔机。[close-glider](close-glider.txt)、[inside-one](inside-one.txt) 和 [inside-four](inside-four.txt) 进一步调整它们的位置和相位，用于检验沿轨迹进行的局部验证。
- [contact](contact.txt) 从基准图第 2 代加入 5 格运动分量后裁剪到 27×37。[contact-tight](contact-tight.txt) 取第 1 代并把运动方向反射到另一侧。相对于基准图的原坐标，两个文件都将 (19,14) 作为新原点。主体与运动部件在一些相位共用邻域。
- [contact-four](contact-four.txt) 在相同的 27×37 主体旁加入四个分量，每个分量初始有 5 格，分别沿四条对角线移动。初始人口为 241。
- [contact-root](contact-root.txt) 是 contact 第 56 代平移 (28,28) 后的图样。[contact-bad](contact-bad.txt) 把运动分量向上挪 1 格。初始人口均为 1542。第 6 代后者在 (62,65) 多出一个活格。[故意错误的证书](../certificates/rejected/contact-bad.scj) 应被拒绝。
- [pass-by](pass-by.txt) 将 rectangle 沿主对角线反射，移至 (15,0)，再放入两艘错身而过的滑翔机。共 197 格。两艘船在第 85 代共用邻域。两条轨迹及增长区域通过 [SCJ10](../certificates/pass-by.scj) 验证。
- [same-count](same-count.txt) 从移至 (20,0) 的 rectangle 出发，调整两个滑翔机的位置，共 197 格。独立演化滑翔机组和主体在第 0 至 109 代仍准确，第 110 代双方人口都是 4173，比较整盘才可见两格之差。[错误证书](../certificates/rejected/same-count.scj) 应被拒绝。
- [overtake](overtake.txt) 与 [overtake-bad](overtake-bad.txt) 在 rectangle 右侧放一艘滑翔机，下方放一艘向右飞的轻型飞船。大小均为 64×64，初始 201 格。第二份把轻型飞船上移一格。第一份[证书](../certificates/overtake.scj)通过，第二份[证书](../certificates/rejected/overtake-bad.scj)因第 113 代的额外出生而被拒绝。
- [diverging](diverging.txt) 包含 rake-breeder 及其绕 (198.5,339) 旋转 180° 的副本。第 0 代为 398×679，共 6298 个活格。
- [crossed](crossed.txt) 和 [four-ways](four-ways.txt) 由 p90-rake-factory 构成。依次使用 (526+x,300+y)、(526+x,140−y)、(290−x,140−y)、(290−x,300+y)。前者用前三份，后者用全部四份。尺寸同为 814×429。

### 把相遇推迟

[生成器](overtake.py) 把滑翔机右移 `k` 格、轻型飞船下移 `k` 格。相对运动使相遇时刻推迟 `4k` 代。[Overtake.lean](../proof/Overtake.lean) 证明安全版本逐代保持独立叠加和二次增长。错误版本在 `113+4k` 代第一次不同，活格 `(83+2k,56+k)` 在预测中缺失。定理对所有自然数 `k` 成立。生成器限制为 `0..4034`，以便输出能通过命令行的初态尺寸检查。

~~~powershell
python examples/overtake.py 4034 | Set-Content -Encoding ascii good.txt
python examples/overtake.py 4034 --bad | Set-Content -Encoding ascii bad.txt
./superca.exe solve 4090x4096 file:good.txt 64 16249
./superca.exe solve 4090x4096 file:bad.txt 64 16249
~~~

前者有 `66137754` 个活格，后者有 `66137755` 个。新模型 SCX11 从观察到的前 64 代跳到第 16244 代，联合演算靠近的部件，在第 16256 代开始使用出射周期。[Recovery.allCells](../proof/Recovery.lean) 进一步证明，任意非负 `k` 的错误叠加都能用一次有限碰撞修正。第 `113+4k` 至 `116+4k` 代需要计算联合更新。从第 `117+4k` 代开始，滑翔机消失，轻型飞船保持原来的位置和相位，继续与主体分离。对未平移的 [overtake-bad.txt](overtake-bad.txt)，搜索预算 64 已能找到 [SCX11 证书](../certificates/recovered.scx)。拒绝一份预测公式无法排除该初态的其他演化模型。

### 在斜晶格旁相遇

[tilted.py](tilted.py) 以 p90 rake factory 为主体，向下平移 `200+6k` 格。在它上方放置追越样例的两艘飞船，做上下镜像并调整间距。默认 `k=500`，初态为 593×3329。加 `--bad` 会把向右飞的那艘飞船下移一格。[Standoff.lean](../proof/Standoff.lean) 证明这样生成的负例会在第 `113+4k` 代首次偏离分开模拟再叠加的结果，预测漏掉 (120+2k,49)。命令行可用的 `k` 范围是 0 到 627。

~~~powershell
python examples/tilted.py | Set-Content -Encoding ascii tilted.txt
python examples/tilted.py --bad | Set-Content -Encoding ascii tilted-bad.txt
./superca.exe solve 593x3329 file:tilted.txt 1984 2113 18446744073709551616
./superca.exe verify pattern:tilted.txt 1984 certificates/tilted.scj 2113
./superca.exe verify pattern:tilted-bad.txt 1984 certificates/rejected/tilted-bad.scj 2113
~~~

正例的搜索得到周期 180、起点 1624、晶格基 (90,0) 与 (45,45)。第 2113 代有 11344 个活格。第二艘飞船的每周期位移在此基下为 (1,−1)，相对增长边界的距离随时间改变。错误的独立叠加证书应被拒绝。对同一个输入，[SCX11 碰撞证书](../certificates/tilted-recovered.scx) 仍能通过验证，第 2113 代有 11345 个活格。用 `regions_test --tilted` 可将结果与逐代模拟比对。`regions_test --tilted-d4` 还会对 8 种旋转和镜像分别平移和重新搜索，逐格核对第 2113 代，并在第 2⁶⁴ 代核对两艘飞船及其邻域。

[certificates](../certificates) 中的文件是供独立验证的候选。把一条轨迹、系数或安全界限改掉并不保证它必然出错，验证器以重新演化和检查的结果为准。

## 平移、消失与有界运动

- [convoy](convoy.txt) 由五艘同向滑翔机构成，第 4 代恰为全体向右下方平移一格。若将重叠格子直接分到静止组，候选会失败。[Convoy](../proof/Convoy.lean) 证明了这一失效模式、4 代证书、自动发现的 12 代周期，以及每一代人口均为 25。兼容的命令为 `./superca.exe verify pattern:examples/convoy.txt 0 certificates/convoy.scv 18446744073709551616`。
- [annihilation](annihilation.txt) 将追越碰撞里的轻型飞船向上移 4 格，局部碰撞最终不留下任何飞船。[Annihilation](../proof/Annihilation.lean) 给出任意延迟情形下的全盘结论。
- [same-count](same-count.txt)、[contact-bad](contact-bad.txt) 和 [late-block](late-block.txt) 的错误猜测均被拒绝。将搜索预算分别提高到 3072、4096 和 6144 后，可自动找到人口有界的周期运动组。三份 SCV12 文件在 [certificates](../certificates) 目录下。

### 线性增长测试

[gun.txt](gun.txt) 是 Bill Gosper 的 [Gosper glider gun](https://conwaylife.com/wiki/Gosper_glider_gun)，由项目已有的 C++ 测试坐标补齐到 36×9。[twin-guns64.txt](../twin-guns64.txt) 将两门枪反向放置。[seed9553.txt](seed9553.txt) 可以通过 `superca initial 9553` 重新生成。三个实例共用同一个 [SCE13 验证器](../proof/LinearFile.lean)。
