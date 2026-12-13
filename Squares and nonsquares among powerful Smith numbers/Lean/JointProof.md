# Simultaneous digit sums along squares

The paper applies a general square sum theorem. The Lean development instead proves the special estimate needed for the Smith number construction. The two successive differencings follow the method of [Mauduit and Rivat](https://doi.org/10.1090/tran/7210), as described by [Adamczewski, Drmota and Müllner, p. 482, after Lemma 8.7](https://doi.org/10.1090/tran/8476). See also [Drmota, Mauduit, Rivat and Spiegelhofer, Sections 2–3](https://doi.org/10.1007/s11854-022-0201-z) for the role of two multipliers in related digit estimates.

## The special estimate

Let $S$ be the decimal digit sum. Take $D=1$ or $27$, fourteen distinct primes $t_i>5$ and $c_i=Dt_i^2$. Put $N=10^{10000k}$ and $A=101^k$. The theorem `Smith.joint` in `Joint.lean` says that every residue vector modulo $14$ occurs with limiting proportion $14^{-14}$ among

$$
(S(c_i A^2 m^2)\bmod 14)_{i=0}^{13},\qquad 0\le m<N.
$$

In the Lean code `J.A k` denotes **$A^2$**. For any nonzero vector $a$ modulo $14$, define

$$
f(x)=\exp\left(\frac{2\pi i}{14}\sum_i a_i S(c_i x)\right).
$$

By finite Fourier inversion (`JointFourier`), it suffices to show that the mean of $f(A^2m^2)$ tends to zero.

## Cancellation on a full decimal block

The bound supplied by `JointBias` is

$$
\sup_{|u|=1}\left|Q^{-1}\sum_{x<Q}f(x)u^x\right|\longrightarrow0
\qquad(Q=10^q,\ q\to\infty).
$$

To see why, choose $i$ with $a_i\ne0$. Compare the digit increments from $n$ to $n+1$ for two choices of $n$ where $c_i n+1$ ends in a one followed by $r$ and $r+1$ zeros respectively. For $r$ large the increment for $c_i$ changes by $-9$. All the others agree because $c_i$ divides none of the other multipliers. Thus the ratio $f(n+1)/f(n)$ varies, as $9$ is invertible modulo $14$ (`JointJump`, `JointStable`, `JointNonlinear`).

Choose $d>1$ with $f(d)\ne f(1)^d$. In a sufficiently long input block, the three choices $0,10^r,d10^r$, with $10^r>\max c_i$, leave zero outgoing carries for every incoming carry vector. They contribute, up to a common factor, $1,f(1)z,f(d)z^d$ for some unit $z$. Their sum has modulus uniformly less than three by compactness. Iterating the resulting contraction proves the bound (`JointStrict`, `JointStep`, `JointIter`).

## Two differences and a finite window

Write $R=10^{9900k}$. The double van der Corput argument in `JointVdc` reduces the problem to showing, for every fixed pair $h,b>0$, that

$$
\mathbb E_{m<N} g(m)\overline{g(m+h)}\,\overline{g(m+bR)}g(m+h+bR)\longrightarrow0,
\qquad g(m)=f(A^2m^2).
$$

Here and below each mean starts at zero. The shifts cost a negligible boundary term since $R/N\to0$. Fix $K=10^s>100h$ and use the scales from `JointParams`,

$$
V=R/K,\quad Q=10^{100k+\lfloor\log_{10}(A^2)\rfloor+2s},
\quad B=10^{6000k},\quad L=10^{1000k}.
$$

Average the correlation again with $m$ replaced by $m+Bj$ for $j<L$, at cost at most $2BL/N$. Retain the decimal block

$$
x=\lfloor A^2(m+Bj)^2/V\rfloor\bmod Q.
$$

The increment for $h$ can be frozen over each block of $Q$ consecutive values of $m$ and across the shifts $Bj$. Set

$$
P=2A^2h,\quad y=\lfloor P Q\lfloor m/Q\rfloor/V\rfloor,
\quad C=2A^2bK,\quad z=Cm,\quad d=Ch.
$$

Indeed, $yV\le P(m+Bj)+A^2h^2<(y+2)V$ for large $k$. The increment for $bR$ is a multiple of $V$ whose quotient is $z$ modulo $Q$, since $Q$ divides both $B$ and $R$. The mixed increment is exactly $dV$.

The resulting cyclic product, with arguments reduced modulo $Q$, is

$$
f(x)\overline{f(x+y)}\,\overline{f(x+z)}f(x+z+y+d).
$$

The carry checks in `JointCarry` and `JointCombo` make this identity exact outside a small set of $x$. For each multiplier $c_i$, exclude residues where either $x$ or $x+z$ lies within $y+d+4$ of the upper boundary modulo $Q$, or their multiples by $c_i$ lie within $c_i(y+d+4)$ of that boundary. Also exclude residues where $c_ix$ or $c_i(x+y)$ lies within $4c_i$ of the upper boundary modulo $K$. The first conditions let high digits cancel in pairs across the $h$ shift. The last ones confine the small carry errors to the lowest $s$ positions of the block, which agree across the $bR$ shift since $K$ divides $z,d$. The fraction excluded for uniform $x$ is at most $M/K$ for a constant depending only on $h$ and the multipliers, by coprimality and $y+d+4\le100hQ/K$ (`JointBad`, `JointUnion`, `JointGrowth`).

## Making the block uniform

Set $W=V/B$, $U=QW$ and $G=10^k$. For large $k$, $U$ divides both $B$ and $N$, and $G$ divides $W$. The quadratic term in $j$ therefore drops out in the exact identity

$$
x=\left\lfloor\frac{(\lfloor A^2m^2/B\rfloor+2A^2mj)\bmod U}{W}\right\rfloor.
$$

For any test function of $m,x$ bounded by one, replacing this block by a uniform $x<Q$ in the joint mean over $m,j$ costs at most

$$
E_k=100/G+100QG\sqrt{1/L+2A^2L/U}.
$$

The argument in `JointLin` first gives the progression $2A^2mj$ an independent uniform origin modulo $U$ and partitions the circle into $QG$ equal cells. For two distinct indices $j,j'$, the difference runs uniformly over multiples of $\gcd(2A^2|j-j'|,U)$ as $m$ varies. Thus the probability of a collision in the same cell is at most $1/(QG)+2A^2L/U$. The diagonal contributes $1/L$. Expanding the squared deviations of the cell frequencies from uniform and applying Cauchy–Schwarz gives the square-root term. Translating back to the prescribed origin can split cells only at the $Q$ coarse boundaries, contributing the term of order $1/G$ in addition to the frequency errors (`LinColl`, `LinVar`, `LinHist`).

Apply the bound to the cyclic product and to the indicator of the excluded set. Since the product changes by at most two on that set, the total error so far is at most $2BL/N+3E_k+2M/K$ (`JointLinearize`).

## The last average

Write $m=Q\ell+r$ with $r<Q$. Now $y$ depends only on $\ell$, while $z\bmod Q$ depends only on $r$. Each value of $y$ has at most $2V/(PQ)$ preimages among the block indices, since $PQ\le V$ and $PN<VQ$. Thus averaging the absolute value of the inner correlation over uniform $y<Q$ instead costs a factor $2VQ/(PN)$.

The variable $Cr$ is uniform on a subgroup of index $\gcd(C,Q)$. Expand its normalised indicator in the characters trivial on this subgroup. Each term factors into two twisted autocorrelations at shifts $y$ and $y+d$. If the full-block Fourier bound is at most $\varepsilon$, Parseval bounds the mean square of each autocorrelation by $\varepsilon^2$, since the twist merely translates the Fourier coefficients and $|f|=1$. Cauchy–Schwarz therefore bounds the remaining mean by

$$
\frac{2VQ}{PN}\gcd(C,Q)\varepsilon^2
\le100K^2 b\varepsilon^2
$$

(`JointAuto`, `JointTwist`, `JointY`). Here $A$ is coprime to ten, so $\gcd(C,Q)\le 2bK$.

For fixed $s$, both $BL/N$ and $E_k$ vanish and the Fourier bound eventually holds for every positive $\varepsilon$. The limiting upper bound for the modulus is therefore $2M/K$. Sending $s$ to infinity proves the required cancellation (`JointRate`, `JointDecay`, `JointCore`).
