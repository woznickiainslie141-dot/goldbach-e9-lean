# 拟广义黎曼猜想下的精确带限 Goldbach 渐近式与扩展论证复核

2026 年 12 月 4 日修订稿。英文 LaTeX 和 PDF 给出完整的定理陈述、Lean 证明导读、纸面推论及扩展问题的计算与缺口。

## 主定理

设 $k\ge8$ 固定，$r=k+1$，$q\ge1$ 为固定模数，$N$ 沿偶数趋于无穷。假设 $\mathrm{QRH}(\sigma_0)$，即 $\tfrac12\le\sigma_0<1$，所有本原 Dirichlet $L$ 函数在 $\Re s>\sigma_0$ 内无零点，$\zeta(s)$ 的极点 $s=1$ 除外。取 $\sigma_0=\tfrac12$ 得到 Dirichlet GRH 的情形。

固定 $c_i>1$。各指数严格小于 $(k-7)/(2k+3)$，使用下列任一窗口族。

1. $\lambda_i=(\log N)^{\alpha_i}$，且 $0<\alpha_1<\cdots<\alpha_k$。
2. $\lambda_i=s^{i-1}(\log N)^{\alpha_0}$，其中 $\alpha_0>0$，$s>1+\frac83\max_i c_i$。

令 $\mathcal P_i(N)=\{u\in\mathbb P:e^{\lambda_i}<u\le e^{c_i\lambda_i},\,u\nmid N\}$。固定模数 $q$ 下的标准代表元 $0\le a<q$ 满足 $\gcd(a,q)=\gcd(N-a,q)=1$ 时称为容许。令 $R(N;q,a)$ 计数满足 $p<N$、$p\equiv a\bmod q$ 且可表示为 $N-p=\ell\prod_i u_i$ 的素数 $p$，其中 $\ell$ 为素数，$u_i\in\mathcal P_i(N)$。每个合格的 $p$ 计一次。

$$
\begin{aligned}
C_2&=\prod_{v>2,\ v\text{ 素}}\left(1-\frac1{(v-1)^2}\right),\\
\mathfrak S(N;q)&=2C_2\prod_{\substack{v>2,\ v\text{ 素}\\v\mid Nq}}\frac{v-1}{v-2},
& M_q(N)&=\frac{\mathfrak S(N;q)}{\varphi(q)}\frac{N}{(\log N)^2}.
\end{aligned}
$$

全区间计数为 $R(N;q,a)=(B+o(1))M_q(N)$，其中 $B=\prod_i\log c_i$。误差一致于固定模数下的容许类。要求 $p,\ell,u_1,\ldots,u_k$ 两两不同后，主项相同。对固定 $0<\eta\le1/10$ 及固定 $0\le w\le1$、支集位于 $[\eta/2,1-\eta/2]$ 的光滑权，带权计数主项为 $B M_q(N)\int_0^1w(t)\,dt$，误差为 $O(M_q(N)(\log N)^{-\delta})$，其中 $\delta>0$ 可依赖固定数据。若允许窗口素数整除 $N$，新增的合格素数只能是 $N$ 的素因子，至多影响 $\omega(N)$ 项。

## 精确 $1+E_r$ 与份额为一半的两平方和版本

正主项保证每个充分大的偶数 $N$ 在每个容许类中都有两两不同的表示。此时 $N-p$ 无平方因子，$\Omega(N-p)=\omega(N-p)=r$，$\mu(N-p)=(-1)^r$。

标准八窗取 $c_i=2,\ s=8,\ \alpha_0=1/500$。取 $q=1$ 时，每个充分大的偶数有十个两两不同的素数给出的精确 $1+E_9$ 表示，计数系数为 $(\log 2)^8$。限制 $p\equiv1\bmod4$ 后，仍有最终存在性，且系数减半。费马两平方和定理给出 $p=x^2+y^2$。减半对应模 $4$ 的这个剩余类。

## 主定理的证明从哪里读

英文 PDF 第 2 节给出主定理的数学推导。完整的机器证明包括下面用到的解析估计及其子引理，均在仓库源码中。

1. **参数与示性函数。** 在 $\max_i\alpha_i$ 和 $(k-7)/(2k+3)$ 之间取有理数 $\beta$，为劣弧参数留出严格余量。内部区间上，除去窗口乘积后的商如果是素数，必在所有窗口之外，素因子分解的唯一性给出精确示性函数。
2. **加权 Vaughan 分解。** 将 von Mangoldt 加权计数拆成 $T_1-T_2+T_3$。去掉不满足粗糙条件的素数幂，只产生次指数误差。
3. **Type I 和 Type II。** Type I 中展开带素数乘积，逐素数计算筛密度，得到奇异级数 $\mathfrak S(N;q)$。Type II 用 Mellin 反演分离权重，结合逐盒优劣弧二阶矩估计。正文给出尺度求和的指数 $1+\beta+(1-2\zeta-E_0)/2$，并说明其小于 $-1$ 的原因。
4. **去权与最终存在。** 去掉非素数的素数幂，把 $\log p$ 换成 $\log N$，再利用两端区间的筛法上界从光滑计数得到全区间渐近。重复素因子和 $p$ 与某个因子相等的情形只影响低阶项。主项为正，因此每个充分大的偶数都有要求的表示。

相应的完整形式化见 [Type I](../GoldbachE9/Analysis/TypeI.lean)、[Type II](../GoldbachE9/Main.lean#L2232) 和 [从加权估计到主定理与推论](../GoldbachE9/MainReduction.lean)。

## 固定比例子区间

固定 $0\le u<v\le1$，则 $uN<p\le vN$ 的计数为 $(B(v-u)+o(1))M_q(N)$，两两不同版本同样成立。证明用固定光滑权在区间内逼近指示函数，并在补集内逼近补集指示函数，再从全区间计数中减去补集的下界。这是本稿从两个 Lean 定理推出的纸面推论。

特别地，$(\theta N,\theta N+N]$ 的可用比例为 $1-\theta$。旧式使用整段长度 $N$ 得到错误系数。长度为 $N/(\log N)^C$ 且 $C>0$ 的移动区间需要控制依赖于 $N$ 的权，当前固定权定理未给出所需的定量一致性。

## 扩展问题复核

仿射路线分别以 $p+2=\ell r_1\cdots r_8$ 和 $2p+1=\ell r_1\cdots r_8$ 为目标。两式中的九个因子是不同的素数，且 $r_i$ 各取自指定窗口。以 $c_i=2$、$p\le x$ 为例，两条计数式各自的候选主项为 $2C_2(\log 2)^8x/(\log x)^2$。正文给出局部因子，并列明仍待证明的全局估计。

| 原扩展 | 本稿保留的结论与缺口 |
| --- | --- |
| 异构垫片与放宽窗口域 | Lean 证明了反射逐盒劣弧估计，可使用不同 $J_i$ 和端点能量上界，且无需 QRH。将它用于完整 Goldbach 定理还需验证参数与其他解析输入。$1/12$ 只描述旧稿提出的代数参数域，八窗主定理的上限为 $1/19$。 |
| 无条件仿射 $p+2$、$2p+1$ | 纸面核对了固定带素数乘积的局部因子和标量粗糙 Möbius 卷积。带同余的 Type I 求值需保留商为素数的条件并解决筛余项，仍需独立完成仿射 Type II。 |
| 精确 $E_7$ 的 Möbius、Liouville 等分布 | 符号计数恒等式与局部无平方因子密度成立。后者还需一致的全局无平方因子计数与尾项；带权消去本身仍需解析估计。 |
| 粗糙 Chowla | 当外层粗糙指数为零时，粗糙阈值为常数，从 Möbius 代换到 Liouville 的 $O(x/z_0)$ 误差无节省。正指数只控制左侧代换，右侧平方因子展开仍需一致估计。 |
| 算子门槛和跨尺度 $1+E_7$ | 本稿给出依赖目标归一化的指数不等式，并在显式对角界前提下推出近对角估计。远离对角的相关项仍待估计。 |

## Lean 声明对应

| 数学结论 | GoldbachE9 声明 |
| --- | --- |
| 全区间一致渐近式和固定类的滤子写法 | [theorem_1_uniform、theorem_1_general](../GoldbachE9/Main.lean) |
| 固定光滑权渐近式 | [theorem_1_smooth](../GoldbachE9/Main.lean) |
| 标准八窗和两平方和 | [corollary_1_part1_e9、corollary_1_part2_e9_sum_two_squares](../GoldbachE9/Main.lean) |
| 一般 $r\ge9$ 的两两不同渐近式和存在性 | [corollary_1_general_er_asymptotic、corollary_1_general_er_existence](../GoldbachE9/Corollaries.lean) |
| 异构反射逐盒劣弧估计 | [minor_arc_per_box_bound_general](../GoldbachE9/MinorArc/MinorArcEngine.lean) |

22 项声明的 Lean 公理审计仅列出 $\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}$。QRH 是最终 Goldbach 结论的显式假设。验收命令和输出见 [复验记录](../verification/README.md) 与 [公理输出](../verification/axioms.txt)。
