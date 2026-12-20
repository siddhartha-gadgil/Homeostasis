# Large enzyme totals, uniformly over every dilution rate

**Theorem.** For positive rate constants and positive regulator total R
in compact subsets of their positive orthants, there is an enzyme total
bound such that above it global convergence holds for **all** $m\ge0$.
For positive m every nonnegative initial state converges to the positive
equilibrium. For zero m take the initial totals as prescribed totals.
The limit is the boundary equilibrium at or below the threshold and the
positive one above it, with the stationary boundary exception above it.

Use the notation and boundary reduction of the
[earlier proof](04_execution_trace.md). Its large-enzyme estimate for
fixed positive m degenerates near zero dilution. We treat the regime
where synthesis $mE$ has a finite limit by comparing two estimates of
the correlation between free and complexed ADP-bound EnvZ.

## Preliminary estimates

Suppose there is a sequence of failures with $E\to\infty$. Pass to
subsequences so the rates and R have positive limits. We use the same
letters for those limits where there is no ambiguity. Work on compact
omega sets in the target classes. By the earlier results these are
interior and disjoint from the positive equilibrium, using
[local exponential stability](../2026-12-19-growth-stability/05_final_manuscript.md).
The earlier large-enzyme test already excludes $m\to\infty$, because its
$L_0$ stays bounded and both right sides are at least m.

The linear system on $(a+h,z,t)$ is driven by h, c and $mE$ with constant
matrix
\[
 \begin{pmatrix}-A&B&0\\ A&-B-C&D\\0&C&-D-F\end{pmatrix}-m\,\mathrm{Id}
\]
and forcing $(Ah,-Ah+Jc+mE,0)$. It is uniformly exponentially stable.
Indeed the matrix before the shift is the transient part of a finite
Markov generator with a path from every state to the exit at t.
Equivalently its exponential at time one has column sums strictly
below one, uniformly by compactness. Thus on complete trajectories the
three entries are $O(1+mE)$. Their deviations from equilibrium have
supremum norm bounded by a uniform constant times the supremum of
the deviations of h and c. By the enzyme total this holds also for p.

If $mE\to\infty$ with m bounded, the earlier comparison lower bounds
give $a,p\to\infty$ uniformly. Write $M$ for the maximum of the time
suprema of the absolute deviations of r and y. As in the earlier proof
the deviations of c and h are bounded by $2M$ via the $y+h$ equation.
Thus the deviations of a and p are bounded by a uniform multiple of M.
Integration of the r and y equations, whose respective loss coefficients
are $m+bp$ and $m+ka$, now gives $M\le o(1)M$, impossible for a failure.

It remains to consider $m\to0$, $mE\to b_0\ge0$ finite. Here
$p=E-O(1)$, and $r=O(1/E)$ by comparison from the past. Uniformly
bounded slow coordinates are $(a,z,t,u,h)$ with $u=c+r$ and
$y=R-u-h$. In particular
\[
 u'=Oh-Jc+m(R-u).
\]
Their derivatives are uniformly bounded. On translating time arbitrarily
and extracting subsequences on compact intervals, we obtain complete
bounded limiting trajectories. Write c for the limiting u. They satisfy
\[
\begin{aligned}
 (a+h)'&=Bz-Aa,&
 z'&=Aa-(B+C)z+Dt+Jc+b_0,\\
 t'&=Cz-(D+F)t,& c'&=Oh-Jc,\\
 h'&=kay-(N+O)h,& y&=R-c-h.
\end{aligned}
\]
All concentrations displayed here are nonnegative. The same limiting
equations apply to limits of equilibria.

## Boundary of the limit

On a complete limiting trajectory a zero of a, z, t, c, h or y forces
$a=z=t=c=h=0$ and $b_0=0$. Indeed the equation for y is
$y'=Jc+Nh-kay$ and at any zero every production term must vanish.
Following these implications gives the assertion, using $R>0$.

For $b_0=0$ the limiting quantity
$W=(1+\alpha)a+z+\tau t+c+(1+\alpha+\beta)h$
has derivative $k\beta a(y-s)$. If $R\le s$, it is nonincreasing.
On the backward limit set it is constant, which forces the origin
by the boundary observation. Thus the only complete bounded trajectory
is the origin. If $R>s$, the origin is excluded as a limit of any points
on the omega sets or positive equilibria, since on those sets
$W_{\rm original}>R-s$ by the [shifted weight](06_logarithm.md).

For $b_0>0$ or $R>s$, all six limiting concentrations are therefore
uniformly bounded away from zero on the sequence after dropping
finitely many indices. The limiting equilibrium is unique. With
$f=Jc=Oh>0$ one has $Ft=f+b_0$, $Aa=Bz$, $Cz=(D+F)t$ and
$y=s f/(f+b_0)$. The sum $c+h+y$ increases strictly with f.
Denote the resulting constants by $a_0,z_0,t_0,c_0,h_0,y_0$.
We first treat this positive case.

## Normalized averaging

Take an invariant average on each omega set, for example a limit of
averages over long time intervals. Use actual equilibrium values
(stars) and the ratios
\[
 U=a/a_*,\quad Z=z/z_*,\quad T=t/t_*,\quad H=h/h_*,\quad
 Y=y/y_*,\quad P=u/u_*.
\]
A tilde means subtract one. Write brackets for the invariant average
divided by the sum of the five mean squares of the deviations of
$U,Z,T,H,P$. The denominator is positive. Write $\|g\|^2=[g^2]$ and
$\simeq$ for equality up to a vanishing error in this norm or, for
numbers, in absolute value. These conventions allow sets arbitrarily
close to equilibrium. Unweighted constants need not have bounded
rescaled norm, so all estimates below pair deviations with deviations.

The absolute deviation of r has vanishing norm. Multiply its equation
\[
 (\delta r)'=-(m+bp)\delta r-br_*\delta p+I\delta c+O\delta h
\]
by $\delta r$ and average, using $\delta c=\delta u-\delta r$ and
$\delta p=-\delta a-\delta z-\delta t-\delta c-\delta h$.
The coefficient $bp$ tends uniformly to infinity while all other
coefficients are bounded. Thus $\delta c\simeq c_0\widetilde P$.

Change time to f times physical time. Replace P by the unique bounded
filter output S satisfying $c_0 S'=H-S$. Indeed $P\simeq S$ by the u
equation after subtracting equilibrium and averaging the error
equation against the error. The filter is integration from the past
against a positive exponential kernel of mass one. It defines a
continuous observable on each invariant set, by uniqueness of complete
orbits and the uniform tail bound for each fixed set. In fact
$P-S\to0$ uniformly by the same equation and the uniform absolute bound
on r. Define
\[
 Q=c_0 S+h_0 H,\qquad Y_1=(R-Q)/y_0 ,
\]
where R now denotes its limit. Then $Y_1-Y\simeq0$ and the difference
also tends uniformly to zero by the totals. Hence $Y_1$ is bounded
away from zero. With $n=N/O$ the h equation gives
\[
 U-1\simeq \frac{C_1}{Y_1}-1,\qquad
 C_1=H+\frac{h_0}{1+n}H'=\frac{S+nH+Q'}{1+n}.
\]
Here $H'$ has bounded norm by subtracting equilibrium, and all ratios
are uniformly bounded pointwise.

## Lower bound from the regulator equations

We claim there is a fixed $\epsilon>0$ such that
\[
 [\widetilde U\widetilde H]\ge
 (1+\epsilon)[\widetilde S^2]
       +\epsilon[(H-S)^2]-o(1).
\]
First $S$ is uniformly positive and $(c_0+h_0)S$ is uniformly below R:
at a maximum of S on the compact invariant set $H=S$, and $Y_1$
is uniformly positive. At fixed S the function
\[
 F_S(v)=\frac{(v-1)(S+nv)y_0}{(1+n)(R-c_0S-h_0v)}
\]
has second derivative uniformly positive between S and H. In fact
put $b=(R-c_0 S)/h_0$. Then $b>1$ with uniform gap since
$S\le R/(c_0+h_0)$ and $R>c_0+h_0$. Polynomial division leaves an
affine function plus a positive multiple of $1/(b-v)$ with numerator
proportional to $(b-1)(S+nb)$. This proves the assertion by compactness.
In the tangent bound at S, the linear term averages to zero because
$H-S=c_0 S'$ and the multiplier depends only on S. The same is true
of $H-S$ itself. With $Y_S=(R-(c_0+h_0)S)/y_0$ the remaining term is
\[
 F_S(S)-(S-1)
 =(S-1)^2\left(1+\frac{(c_0+h_0)S}{y_0Y_S}\right).
\]
Finally let $G(Q)=-y_0\log((R-Q)/y_0)$ so $G'=1/Y_1$. Then
\[
 [(H-1)Q'/Y_1]=(c_0/h_0)[S' G(Q)]\ge0 .
\]
The equality follows by writing $h_0H=Q-c_0S$ and integrating by parts.
For the inequality subtract $G((c_0+h_0)S)$ inside the last product.
The subtracted term integrates to zero and monotonicity gives the sign.
These three estimates prove the claim.

## Upper bound from the enzyme equations

Put $q=Aa_0/f$, $d=Dt_0/f$ and $g=1+b_0/f$. The linear equations are
\[
\begin{aligned}
 a_0\widetilde U'&\simeq q(\widetilde Z-\widetilde U)-h_0 H',\\
 z_0\widetilde Z'&\simeq q(\widetilde U-\widetilde Z)+
 \widetilde S-g\widetilde Z+d(\widetilde T-\widetilde Z),\\
 t_0\widetilde T'&\simeq (d+g)(\widetilde Z-\widetilde T).
\end{aligned}
\]
Denote differentiation by s in rational filter formulas. Elimination gives
\[
 B(s)=z_0s+g+\frac{dt_0s}{t_0s+d+g},\quad
 D(s)=\frac1{a_0s+q-q^2/(q+B(s))},\qquad
 \widetilde U\simeq D(s)\left(\frac{q}{q+B(s)}\widetilde S-h_0H'\right).
\]
The error is legitimate because the stable three-dimensional system
maps forcing to bounded complete solutions by an integrable impulse
response, hence has bounded norm on averaged squares by Cauchy–Schwarz.

Both D and $1/(q+B)$ are positive mixtures of first-order filters
$1/(s+\lambda)$ with $\lambda>0$. Indeed they are diagonal resolvent
entries for the full system and its z,t principal subsystem, in the
form $(sM+K)^{-1}$ with positive diagonal M and symmetric positive
definite K. For this form first multiply the t equation by $d/(d+g)$.
The quadratic form of K is $q(U-Z)^2+g Z^2+d(Z-T)^2$.
Diagonalize $M^{-1/2}KM^{-1/2}$ to see the claimed positive weights.

Consequently $[H'D(s)\widetilde H]\le0$ by integration by parts, or
equivalently $[\widetilde H D(s)H']\ge0$. For a single filter with
output w on input $\widetilde H$ the latter average is $[(w')^2]$.
The cascade $L=Dq/(q+B)$ has gain $L(0)=1/g\le1$ and nonnegative
kernel, hence contracts the norm. Also $[S'L(s)\widetilde S]\le0$:
for each two-filter cascade write its output as w so that
$\widetilde S=w''+(\lambda+\mu)w'+\lambda\mu w$.
Integration by parts gives $[S'w]=-(\lambda+\mu)[(w')^2]$.
Therefore
\[
 [\widetilde H\widetilde U]\le
 [(\widetilde S+c_0S')L(s)\widetilde S]+o(1)
 \le [\widetilde S^2]+o(1).
\]
The lower bound forces both $\widetilde S$ and $\widetilde H$ to vanish
in norm. So do $\widetilde P$ and $\widetilde Y$, then $H'$ and
$\widetilde U$ by the stable system driven by $\widetilde S$ and
$\widetilde H$ (use the bounded transfer $sD(s)$ for the derivative
forcing) and the h equation. The other deviations vanish by stability
as well, contradicting normalization.

## Limiting boundary case

Suppose $b_0=0$ and $R\le s$. The complete limiting trajectory argument
above shows uniform collapse of all the omega sets in the five slow
coordinates to zero. Linearize the limiting equations there. The matrix
is irreducible Metzler by the cycle $z\to a\to h\to c\to z$
and $z\leftrightarrow t$. The positive row defining W times this matrix
is nonpositive with only the a entry possibly nonzero, strictly negative
there below threshold. Perron–Frobenius thus gives a Hurwitz matrix
below threshold, and a simple zero eigenvalue with stable complement at
equality.

Use fixed coordinates $(v,w)$ for the zero direction and stable complement,
omitting v in the strictly stable case. Differences of two complete
trajectories satisfy, with $X=|\delta v|+|\delta w|$,
\[
 |(\delta v)'|+|(\delta w)'-K_s\delta w|
       \le \epsilon_i X+C_2|\delta r|,\qquad \epsilon_i\to0 .
\]
Here $K_s$ is the limiting stable part. This follows by smoothness in
the slow coordinates and r, convergence of parameters and cancellation
of constant forcing. The r difference equation has loss at least
$bE/2-O(1)$ and remaining forcing bounded by a uniform multiple of X,
by substituting $c=u-r$ and the enzyme total as before.

Fix $\eta>0$ strictly below the stable spectral gap. Write $\|\,\|_-$
for the supremum over $t\le0$ after multiplication by $e^{\eta t}$.
Integrating from minus infinity gives
$\|\delta r\|_-\le O(1/E)\|X\|_-$ and then
$\|\delta w\|_-\le o(1)\|X\|_-$. Integrating v backward from zero gives
$\|\delta v\|_-\le|\delta v(0)|+o(1)\|X\|_-$.
Thus below threshold the set is a singleton. At equality projection
to v has a Lipschitz inverse. As in the
[near-threshold argument](04_execution_trace.md), each extremum of v
on the set is an equilibrium by uniqueness for the projected scalar
equation. There can be only one equilibrium in the set. This gives
the final contradiction.
