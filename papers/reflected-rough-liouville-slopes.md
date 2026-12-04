# 反射粗糙 Liouville 斜率和的两种尺度

从 2026 年 11 月 30 日的收束稿选录，保留次指数均方估计和多项式尺度的显式负一阶矩，附立方根处的简单奇偶恒等式。两个平均估计使用经典 Davenport 界和素数定理。

## 1. 引言与主要结果

设 $\lambda$ 为 Liouville 函数，$P^-(m),P^+(m)$ 分别为正整数 $m$ 的最小、最大素因子（约定 $P^-(1)=+\infty,\ P^+(1)=1$）。对正整数 $N$ 与素数 $r$，定义带符号反射斜率内和
```math
B_r(N):=\sum_{\substack{m\ge1,\ rm<N\\ P^-(m)\ge r}}\lambda(m)\,\mathbf 1_{\mathbb P}(N-rm).
```
它是带符号反射粗糙筛 $\mathcal L_N(z):=\sum_{p<N,\,P^-(N-p)\ge z}\lambda(N-p)$ 做一次 Buchstab 迭代后的基本增量：对任意 $R<S$，精确有 $\mathcal L_N(S)-\mathcal L_N(R)=\sum_{R\le r<S,\,r\text{ prime}}B_r(N)$。


### 定理 1（次指数尺度的绝对斜率无中心化均方消去）
固定 $0<\alpha<1$ 与任意 $C>0$。对充分大的 $X$，记 $R:=\exp((\log X)^\alpha)$。则无条件成立
```math
\sum_{X<N\le 2X}\left(\sum_{\substack{R\le r<R^2\\ r\text{ prime}}}|B_r(N)|\right)^2\ \ll_{\alpha,C}\ X^3(\log X)^{-C}, \tag{1.1}
```
（将上限 $R^2$ 换为 $4R^2$ 同样成立；隐含常数因 Siegel–Walfisz 定理而不可算）。

**推论 1.1（例外集）.** 对任意固定的 $0<\alpha<1$ 与 $A,B>0$，记 $R_N:=\exp((\log N)^\alpha)$。除去 $(X,2X]$ 中至多 $O_{\alpha,A,B}(X(\log X)^{-B})$ 个例外整数外，均有
```math
\sum_{\substack{R_N\le r<R_N^2\\ r\text{ prime}}}|B_r(N)|\ \le\ \frac{X}{(\log X)^A}.
```

---

### 定理 2（多项式尺度的显式负偏差与均方下界）
固定 $\frac14<a<b<\frac13$，记 $L:=\log X$。定义方框加权斜率内和
```math
B_r^\Box(N):=\sum_{\substack{X/2<rm\le X\\ P^-(m)\ge r}}\lambda(m)\,\mathbf 1_{\{N-rm\in\mathbb P,\ X/2<N-rm\le X\}}.
```
则对所有充分大的 $X$，无条件成立
```math
\sum_{\substack{X<N\le 2X\\ 2\mid N}}\ \sum_{\substack{X^a<r\le X^b\\ r\text{ prime}}}B_r^\Box(N)=-\Bigl(c(a,b)+O_{a,b}\bigl(L^{-1}\bigr)\Bigr)\frac{X^2}{L^2}, \tag{1.2}
```
其中
```math
c(a,b):=\frac14\int_a^b\frac{1-\log\bigl((1-2u)/u\bigr)}{u(1-u)}\,du\ >\ 0.
```
特别地，记 $U(N):=\sum_{X^a<r\le X^b,\,r\text{ prime}}|B_r^\Box(N)|$，则无条件成立均方下界
```math
\sum_{\substack{X<N\le 2X\\ 2\mid N}}U(N)^2\ \ge\ \Bigl(2\,c(a,b)^2-O_{a,b}\bigl(L^{-1}\bigr)\Bigr)\frac{X^3}{L^4}\ \gg_{a,b}\ \frac{X^3}{L^4}. \tag{1.3}
```

**定理 1 与定理 2 的对照**：在次指数尺度 $r\in[R,R^2)$（$0<\alpha<1$）上，即使保留每个斜率外面的绝对值且不做中心化，均方和仍有任意对数幂节省 $O_C(X^3/L^C)$；而在多项式方框 $r\in(X^a,X^b]\subset(X^{1/4},X^{1/3})$ 上，(1.2) 的显式非零负主项迫使任何均方界都不可能超过 $X^3/L^4$（$C>4$ 全部不成立）。同时，(1.2) 是关于 $N$ 与 $r$ 的总平均，并不蕴含每个偶数 $N$ 或每个斜率 $r$ 上的内和为负。

---

### 立方根附近的精确奇偶恒等式

令 $z=N^{1/3}e^{-t}$，$0<t\leq1$。对偶数 $N\geq1810$，有 $z^5>N$。所以满足 $P^-(N-p)\geq z$ 且 $\lambda(N-p)=-1$ 的合格 $p$，其余项 $N-p$ 的素因子个数（计重数）只能为 $1$ 或 $3$。这给出薄层奇数素因子计数与对应的一素、三素计数之间的精确恒等式。

## 2. 定理 1 与推论 1.1 的证明

**引理 2.1（$\lambda$ 的 Davenport 界）.** 对每个固定 $A>0$，一致于所有 $\theta\in\mathbb R$ 与 $y\ge2$，
```math
\sup_{\theta\in\mathbb R}\left|\sum_{n\le y}\lambda(n)e(\theta n)\right|\ \ll_A\ y(\log y)^{-A}. \tag{2.1}
```

*证明.* 由 $\lambda(n)=\sum_{a^2b=n}\mu(b)$ 得 $\sum_{n\le y}\lambda(n)e(\theta n)=\sum_{a\le\sqrt y}\sum_{b\le y/a^2}\mu(b)e(\theta a^2b)$。设 $y$ 充分大，取 $U=(\log y)^A$：对 $a\le U$ 有 $\log(y/a^2)\ge\frac12\log y$，由 $\mu$ 的经典 Davenport 界（Iwaniec–Kowalski 定理 13.10）得 $\ll_A\sum_{a\le U}\frac{y}{a^2(\log y)^A}\ll_Ay(\log y)^{-A}$；对 $a>U$ 用平凡界得 $\ll y/U=y(\log y)^{-A}$。$\square$

**引理 2.2（粗糙 Liouville 指数和的一致 $L^\infty$ 界）.** 固定 $0<\alpha<1$ 与 $D>0$。对充分大的 $X$、任意素数 $r\in[R,4R^2)$ 及 $M:=\lfloor 2X/r\rfloor$，记 $f_r(m):=\lambda(m)\mathbf 1_{P^-(m)\ge r}$，一致有
```math
\sup_{\beta\in\mathbb R}\left|\sum_{1\le m\le M}f_r(m)e(\beta m)\right|\ \ll_{\alpha,D}\ M(\log X)^{-D}. \tag{2.2}
```

*证明.* 逐素数幂验证即得精确卷积恒等式 $f_r(m)=\sum_{d\mid m,\,P^+(d)<r}\mu^2(d)\lambda(m/d)$。对充分大 $X$，有 $r\le X^{1/4}$、$\log M\ge\frac34\log X$ 与 $\log r\le 3(\log X)^\alpha$。展开后在 $Z:=M^{1/2}$ 处截断：
* **$d\le Z$**：$M/d\ge M^{1/2}\ge X^{3/8}$，对内和用引理 2.1（指数 $D+1$，频率 $\beta d$），再由 $\sum_{P^+(d)<r}\frac{\mu^2(d)}d=\prod_{p<r}(1+\frac1p)\ll\log r\ll(\log X)^\alpha$ 得 $\ll_DM(\log X)^{-D-(1-\alpha)}\le M(\log X)^{-D}$。
* **$Z<d\le M$**：内和平凡界 $\le M/d$。取 Rankin 参数 $\eta=1/\log r$（对一切 $p<r$ 有 $p^\eta<e$），得
  ```math
  M\sum_{\substack{Z<d\le M\\ P^+(d)<r}}\frac{\mu^2(d)}{d}\le M\cdot M^{-\eta/2}\prod_{p<r}\Bigl(1+\frac e p\Bigr)\ll M(\log X)^{3\alpha}\exp\!\Bigl(-\frac18(\log X)^{1-\alpha}\Bigr)\ll_{\alpha,D} M(\log X)^{-D}.
  ```
两段合并即证 (2.2)。$\square$

*定理 1 与推论 1.1 的证明.* 对固定素数 $r\in[R,4R^2)$ 令 $M=\lfloor 2X/r\rfloor$，置 $P(\theta):=\sum_{p<2X}e(\theta p)$ 与 $G_r(\theta):=\sum_{1\le m\le M}f_r(m)e(\theta rm)$。对一切整数 $N\in(X,2X]$，条件 $p+rm=N$（$p\in\mathbb P,\ m\ge1$）自动蕴含 $p<2X$ 与 $1\le m\le M$，故精确有 $B_r(N)=\int_0^1P(\theta)G_r(\theta)e(-\theta N)\,d\theta$。由 Bessel 与 Parseval 恒等式、$\int_0^1|P|^2=\pi(2X)\ll X/\log X$ 及引理 2.2（$D=C/2$，令 $\beta=\theta r$），得
```math
\sum_{X<N\le 2X}|B_r(N)|^2\le\bigl(\sup_{\theta\in\mathbb T}|G_r(\theta)|^2\bigr)\int_0^1|P(\theta)|^2\,d\theta\ll_{\alpha,C}\left(\frac{X}{r(\log X)^{C/2}}\right)^2\frac{X}{\log X}=\frac{X^3}{r^2(\log X)^{C+1}}.
```
开方得 $\|B_r\|_{\ell^2(X,2X]}\ll_{\alpha,C}\frac{X^{3/2}}{r(\log X)^{(C+1)/2}}$（因子 $1/r$ 精确来自 $G_r$ 的求和长度 $M\le 2X/r$）。在 $\ell^2((X,2X])$ 中用 Minkowski 三角不等式并乘以 $\sum_{R\le r<4R^2}1/r=\log2+O((\log X)^{-\alpha})\ll1$，两端平方即得 (1.1)。对推论 1.1，取 $C=2A+B$，由 Markov 不等式得例外集 $\ll_{\alpha,A,B}X(\log X)^{-B}$；又对 $N\in(X,2X]$ 有 $R\le R_N$ 且 $R_N^2\le 4R^2$，故随 $N$ 变化的区间 $[R_N,R_N^2)$ 被 $[R,4R^2)$ 覆盖。$\square$

---

## 3. 定理 2 的证明

只使用带弱余项的素数定理：$\pi(t)=\mathrm{li}(t)+E(t)$，$|E(t)|\ll t/(\log t)^2$。设 $X$ 充分大（依赖 $a,b$）。

1. **无损交换求和**：对任意 $r\in(X^a,X^b]\cap\mathbb P$、$P^-(m)\ge r$ 与 $p\in(X/2,X]\cap\mathbb P$，$r,m,p$ 均为奇数，故 $N=p+rm$ 自动为 $(X,2X]$ 中的偶数。因此
   ```math
   S^\Box(X;a,b)=\bigl(\pi(X)-\pi(X/2)\bigr)\sum_{X^a<r\le X^b,\ r\text{ prime}}F(r),\qquad F(r):=\sum_{\substack{M/2<m\le M\\ P^-(m)\ge r}}\lambda(m),\qquad M:=\frac Xr,
   ```
   且 $\pi(X)-\pi(X/2)=\frac{X}{2L}(1+O(L^{-1}))$。
2. **固定 $r=X^u$（$u\in(a,b]$）的精确分类**：因 $M/2\ge\frac12X^{1-b}>1$ 且 $u>a>\frac14\implies r^3=X^{3u}>X^{1-u}=M$，落在 $(M/2,M]$ 的 $r$-粗糙数只能是素数（贡献 $-1$）或半素数 $q_1q_2$（$r\le q_1\le q_2$，贡献 $+1$）：$F(r)=-\Pi_1(M;r)+\Pi_2(M;r)$。
   * 因 $r\le X^b<M/2$ 且 $\log M=(1-u)L\asymp_{a,b}L$，素数定理一致给出 $\Pi_1(M;r)=\frac{X}{2(1-u)rL}+O_{a,b}(\frac X{rL^2})$。
   * 对半素数部，按 $q_1\le\sqrt{M/2}$ 与 $\sqrt{M/2}<q_1\le\sqrt M$ 拆分。端点段满足
     ```math
     0\le\sum_{\sqrt{M/2}<q_1\le\sqrt M}\Bigl(\pi\bigl(\tfrac M{q_1}\bigr)-\pi(q_1-1)\Bigr)\le\pi(\sqrt M)\pi(\sqrt{2M})\ll_{a,b}\frac M{L^2}=\frac X{rL^2}.
     ```
     主段上 $\frac M{q_1}\ge\sqrt{2M}\ge X^{(1-b)/2}$，素数定理给出 $\pi(\frac M{q_1})-\pi(\frac M{2q_1})=\frac M{2q_1\log(M/q_1)}+O_b(\frac M{q_1L^2})$；补齐上限至 $\sqrt M$ 误差仍 $O_{a,b}(M/L^2)$。对 $g(t)=\frac1{t\log(M/t)}$ 作 Stieltjes 分部求和（$|g'(t)|\ll_b t^{-2}L^{-1}$），$|E(t)g(t)|\ll_{a,b}L^{-3}$，$\int_r^{\sqrt M}|E(t)g'(t)|\,dt\ll_{a,b}L^{-2}$，主积分令 $t=X^v$ 得 $\frac1L\int_u^{(1-u)/2}\frac{dv}{v(1-u-v)}=\frac1{(1-u)L}\log\frac{1-2u}u$。于是关于 $u\in(a,b]$ 一致有
     ```math
     F(r)=-\frac{X}{2L}\cdot\frac{\phi(u)}{r}+O_{a,b}\!\left(\frac{X}{rL^2}\right),\qquad \phi(u):=\frac{1-\log\bigl((1-2u)/u\bigr)}{1-u}.
     ```
3. **对 $r\in(X^a,X^b]$ 求和与均方下界**：对 $h(t)=\frac1t\phi(\frac{\log t}L)$ 再做一次 Stieltjes 分部求和（$|h'(t)|\ll_{a,b}t^{-2}$），得 $\sum_{X^a<r\le X^b,\ r\text{ prime}}h(r)=\int_a^b\frac{\phi(u)}u\,du+O_{a,b}(L^{-1})=4c(a,b)+O_{a,b}(L^{-1})$。乘以 $-\frac X{2L}$ 与 $\frac X{2L}(1+O(L^{-1}))$ 即证 (1.2)。因 $u\in[a,b]\subset(\frac14,\frac13)$ 时 $\frac{1-2u}u\in(1,2)$，故 $1-\log\frac{1-2u}u\in(1-\log2,1)$ 严格为正，$c(a,b)>0$。最后由三角不等式与 Cauchy–Schwarz：
   ```math
   \bigl|S^\Box(X;a,b)\bigr|\le\sum_{\substack{X<N\le 2X\\ 2\mid N}}U(N)\le\Bigl(\frac X2+O(1)\Bigr)^{1/2}\Bigl(\sum_{\substack{X<N\le 2X\\ 2\mid N}}U(N)^2\Bigr)^{1/2},
   ```
   平方即得 (1.3)。$\square$

---
