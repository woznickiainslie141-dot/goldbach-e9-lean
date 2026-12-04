# 半素数相关中两个大余因子的素性

沿用 $N=v+au,\ au\in\mathcal J\subset[cN,(1-c)N]$，$\mathcal J$ 长 $H$，$h=H/a,\ L=\log N,\ Q_a=h\mathfrak S(aN)/L^2,\ \alpha=1/6$。在互素、平方自由且两侧都属于 $E_1\cup E_2$、全部素因子大于 $N^\alpha$ 的集合中，记总数为 $C$，两侧各自为素数的边际数为 $U,V$，联合格为 $T_{ij}$。其两个正边际、剩余类分布估计及 $T_{11}=UV/C+K_{22}$ 已由陈氏筛给出。[双边筛稿，定理 1 及式 (6)、(7)](2026-12-04-goldbach-chen-marginals-and-semiprime-correlation.md)

## 1　保留两个最小真素因子

固定 $0<\delta<1/2-\alpha$，取任意两个固定正长度区间 $I,J\subset[\alpha,1/2-\delta]$。记 $H_{IJ}$ 为 $T_{22}$ 中最小素因子分别满足 $\log r/L\in I,\ \log s/L\in J$ 的个数。端点可取半开，以便分割。置

```math
 w=L^3,\quad V_w=\prod_{\ell\le w}(1-1/\ell),\quad
 \rho(n)=\mathbf1_{P^-(n)>w},\quad
 L_r=\log(N/(ar)),\quad L'_s=\log(N/s).
```

下文的 $\sum^*$ 遍历 $I,J$ 内的素数 $r,s>N^\alpha$，要求 $(rs,aN)=1,\ r\ne s$，以及所有 $au\in\mathcal J,\ r\mid u,\ s\mid N-au$。写 $R=u/r,\ S=(N-au)/s$，故有

```math
 arR+sS=N,\qquad
 g_r(R)=\frac{\rho(R)}{V_w L_r},\qquad g'_s(S)=\frac{\rho(S)}{V_w L'_s}.
```

这里 $R>r,\ S>s$，因为 $a=N^{o(1)}$ 且两小因子都至多 $N^{1/2-\delta}$。记

```math
 d(I)=\int_I\frac{dt}{t(1-t)},\qquad
 \mathcal E_{IJ}=\sum\nolimits^*
  \big(\mathbf1_{\mathbb P}(R)-g_r(R)\big)
  \big(\mathbf1_{\mathbb P}(S)-g'_s(S)\big).
```

**定理 1.** 对每个充分大的偶数 $N$，无条件允许 $a\le L^A,\ H\ge N/L^B$（固定 $A,B$）。在 Dirichlet GRH 下允许每个 $a\le\exp(L/\log L)$ 及 $H\ge N^{1-\nu}$，其中 $0<\nu\le 1/100000,\ \nu<\delta$。在对应区间上一致有

```math
 \begin{aligned}
 \sum\nolimits^*g_r(R)g'_s(S)
 &= (d(I)d(J)+o(1))Q_a,\\
 \sum\nolimits^*\mathbf1_{\mathbb P}(R)g'_s(S)
 &= (d(I)d(J)+o(1))Q_a,\\
 \sum\nolimits^*g_r(R)\mathbf1_{\mathbb P}(S)
 &= (d(I)d(J)+o(1))Q_a,\\[2pt]
 H_{IJ} &= Q_a d(I)d(J)+\mathcal E_{IJ}+o(Q_a).
 \end{aligned} \tag{1}
```

当 $I,J$ 重叠时公式仍适用。这里两小因子 $r,s$ 始终保留真素数指示。三个主项所用的剩余类分布估计只涉及单个等差数列中的素数乘积。

## 2　两个混合项的证明

令 $m=2\lceil\log L\rceil$，对筛至 $w$ 的条件作上下相邻两级的 Bonferroni 截断，级数为 $m,m+1$，模数至多 $w^{m+1}=N^{o(1)}$。若每素数的禁类概率为 $g(\ell)\le 2/(\ell-1)$（小素数单独处理），主项截断差的绝对值至多 $(\sum_{\ell\le w}g(\ell))^{m+1}/(m+1)!$。由 $\sum g(\ell)\ll1+\log\log w$，对每个固定 $j$ 都为 $O_j(L^{-j})$。两次截断可直接用于非负序列。

**双粗糙项。** 对固定 $r,s$，由 $u\equiv0\bmod r,\ au\equiv N\bmod s$ 得一个模 $rs$ 的类。其上的变量长 $h/(rs)$，$R,S$ 是斜率 $s,-ar$ 的两个一次式。在 $\ell\le w$ 处，若 $\ell\nmid aN$ 有两个禁类，若 $\ell\mid N$ 两根合并，若 $\ell\mid a$ 则第二式恒可逆而第一式有一根。写相应禁根数为 $\omega_\ell$。于是

```math
 \frac{\prod_{\ell\le w}(1-\omega_\ell/\ell)}{V_w^2}
      =(1+o(1))\mathfrak S(aN).
```

尾部一致性来自 $\sum_{\ell\mid aN,\ \ell>w}1/\ell\ll L/w=o(1)$ 以及 $\sum_{\ell>w}\ell^{-2}=o(1)$。对给定 $r,s$ 的截断总端点误差至多 $\sum_{d\le w^{m+1}}2^{\omega(d)}=N^{o(1)}$。对素数对求和后的误差 $\ll N^{1-2\delta+o(1)}=o(h/L^j)$。计入 $1/(L_r L'_s)$，用

```math
 \sum_{r\in I} \frac1{r L_r}=\frac{d(I)+o(1)}L,\qquad
 \sum_{s\in J} \frac1{s L'_s}=\frac{d(J)+o(1)}L
 \tag{2}
```

即得 (1) 第一行。这里 $r\in I$ 均简写对数坐标条件，且已删去 $aN$ 的素因子。式 (2) 由 Mertens 及 $\log a=o(L)$ 得到。独立乘积中 $r=s$ 的对角倒数和 $O(N^{-\alpha})$。

**$R$ 为真素数。** 在 $u$ 一侧取序列 $b_I(u)=\sum_{u=rR,\ r\in I}\mathbf1_{\mathbb P}(r)\mathbf1_{\mathbb P}(R)$，保留 $(r,aN)=1$。可将 $R$ 的范围限为 $R>N^{1/2+\delta/2}$，所有被计项最终均自动满足。其总质量为
$(1+o(1))h\sum_{r\in I}1/(rL_r)$。固定 $r$ 后在 $R$ 上用区间 PNT 即可，端点误差的处理见双边筛稿第 4 节。

对每个 $s\in J$，将 $\rho(S)$ 截断。整除 $a$ 的素数不会整除 $S$，整除 $N$ 的 $\ell\le w$ 也不会整除 $S$，因 $u=rR$ 的两因子都超过 $w$。其余筛模 $e$ 给出同余条件 $u\equiv N\bar a\bmod se$。在此类上 $r\ne s$ 自动满足。模数 $se\le N^{1/2-\delta+o(1)}$，$s>w$，因而 $e$ 与 $s$ 互素。用双边筛稿式 (6) 估计这些剩余类中的计数，在 GRH 短区间用式 (7) 的乘积推论，全部模数的误差至多 $N^{1-\delta+o(1)}+N^{1-\alpha+o(1)}$，在上述区间长度下为 $o(Q_a)$。无条件时是任意对数幂节省。每个总模数的重数至多为除数函数，因子 $1/(V_w L'_s)$ 一致有界。于是主项在 $s$ 上的权为

```math
 \frac1{(s-1)L'_s}\,
 \frac{\prod_{\ell\le w,\ \ell\nmid aN}(1-1/(\ell-1))}{V_w}
   =(1+o(1))\frac{\mathfrak S(aN)}{s L'_s}.
```

两素数乘积的总质量与 (2) 给出 (1) 的第二行。

**$S$ 为真素数。** 换为序列 $v=sS$（$s\in J$），物理总质量为 $(1+o(1))H\sum_{s\in J}1/(sL'_s)$。约束 $r\mid u,\ e\mid R$ 给 $v\equiv N\bmod are$。要求 $(e,N)=1$，并允许 $e$ 与 $a$ 相交。相对于 $1/\varphi(ar)$，$\ell\mid a$ 的密度为 $1/\ell$，$\ell\nmid aN$ 的密度为 $1/(\ell-1)$。模数 $are\le N^{1/2-\delta+o(1)}$。固定 $a$ 后上述剩余类计数误差界仍适用。主项中出现

```math
 \frac{H}{\varphi(a)}
      \prod_{\ell\mid a,\ \ell\le w}(1-1/\ell)=(1+o(1))h
```

因 $\sum_{\ell\mid a,\ell>w}1/\ell=o(1)$。其余局部积与前一个混合项相同，于是得第三行。展开 $\mathcal E_{IJ}$ 后，两个大余因子都为素数的项计 $H_{IJ}$，至多多计两边有公共素数的情形。这个素数必整除 $N$ 且 $>N^\alpha$，费用 $\ll\sum_{p\mid N,\ p>N^\alpha}(h/p+1)=o(Q_a)$。两边半素数的较小因子唯一，这一步没有额外的标号倍数。至此 (1) 得证。

## 3　总相关与可定位的负偏差

令 $I_\delta=[\alpha,1/2-\delta]$，$D_\delta=d(I_\delta)=\log 5+\log((1/2-\delta)/(1/2+\delta))$。半素数行或列中，最小因子为给定 $r$ 或 $s$ 的边际计数记为 $A_r,B_s$。有一致上界

```math
                  A_r\ll_{c,K}Q_a/r,\qquad B_s\ll_{c,K}Q_a/s. \tag{3}
```

事实上固定 $r$ 后，对长度 $h/r$ 上的 $R,N-arR$ 用二维上界筛。固定 $s$ 时，先写 $S=S_0+at$（$sS_0\equiv N\bmod a$），再对长 $h/s$ 上的 $S,(N-sS)/a$ 筛。两个区间长度均 $\ge N^{1/2-\nu-o(1)}$，故同一固定小幂筛限可用。惯常两根恰在 $\ell\mid N$ 时合并，$\ell\mid a$ 的因子计入 $\mathfrak S(aN)$，指定大素数 $r$ 或 $s$ 的额外局部倍数为 $1+O(N^{-\alpha})$。整除 $N$ 的最小因子在互素集合上没有贡献。

由 (3) 及 Mertens，$0\le T_{22}-H_{I_\delta I_\delta}\ll_{c,K}(\delta+1/L)Q_a$，常数在 $0<\delta<1/12$ 上一致。故对每个固定这样的 $\delta$，有

```math
 T_{11}=U+V-C+Q_a(\log 5)^2+\mathcal E_{I_\delta I_\delta}
                      +O_{c,K}(\delta Q_a)+o_\delta(Q_a). \tag{4}
```

若只求下界，保留 $D_\delta^2$ 替换 $(\log 5)^2$ 并直接丢掉非负边界计数，则误差仅为 $o_\delta(Q_a)$。式 (4) 中 $U,V,C$ 为实际边际和总数。

还可只看相隔一个固定幂次的 $r,s$。把 $[\alpha,1/2]$ 分为 $b$ 个等宽区间。记 $A_I=\sum_{r\in I}A_r,\ B_J=\sum_{s\in J}B_s$，每个格的未归一化协方差为 $H_{IJ}-A_I B_J/C$。后者求和为 $K_{22}$。删去最末行列及同格、相邻格时，负偏差的绝对损失至多 $O_{c,K}((1/b+1/L)Q_a)$。其证明只用 $H_{IJ}\ge0$ 及 (3)。端部按 $\sum_r1/r\ll1/b+1/L$ 收费，近对角先固定 $r$，长度 $O(1/b)$ 的指数带内也有 $\sum_s1/s\ll1/b+1/L$，再对 $r$ 求和。所有最小因子的倒数和为 $O(1)$，且 $C\gg Q_a$。

由双边筛稿的 $M=UV/C\gg_{c,K}Q_a$，可固定 $b=b(c,K)$ 使上述损失 $<M/4$。若 $T_{11}=0$，则 $K_{22}=-M$，至少一对保留的格满足

```math
 H_{IJ}-A_I B_J/C\le-3M/(4b^2).
```

因此在无条件的对数区间范围内，至少有一对相隔一个固定正幂、且小因子都与平方根相隔一个固定正幂的窗口，使

```math
 \mathcal E_{IJ}
    \le A_I B_J/C-Q_a d(I)d(J)-\kappa_{c,K}Q_a,\qquad \kappa_{c,K}>0. \tag{5}
```

在 GRH 范围取 $\nu$ 小于这个固定网格的宽度时同样成立。这里的比较项 $A_I B_J/C$ 是保留集合中的实际边际乘积，$Q_a d(I)d(J)$ 是双粗糙项和两个混合项共有的解析主项。要由 (5) 排除反例，尚须控制两者的差与 $\mathcal E_{IJ}$ 的相对大小。[整数分解与中心化恒等式核查](../scripts/check_goldbach_chen_margins.py)
