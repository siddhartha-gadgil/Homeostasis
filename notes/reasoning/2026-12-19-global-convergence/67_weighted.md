# A weighted frequency test for finite output binding

This is an alternative to the [positive kernel test](11_kernel.md)
for abundant regulator and slow growth. The dephosphorylation binding
step remains dynamic. Its finite release rate controls how quickly a
weight in a dissipation integral can increase. A transfer function may
then pass the test even with an impulse response that changes sign.

## Theorem

Fix positive rates except for b, and fix the enzyme total E. Use the
[limiting flux balances](09_projection.md) with $j=c$:
\[
 B_b z=A_b a,\quad C_b z=(D_b+F_b)t,\quad
 F_b t=J_b j=O_b h=f,\quad kay=(N_b+O_b)h,\quad
 a+z+t+j+h=E .
\]
Here subscripts b distinguish physical first-order rates from signals,
and b alone denotes transfer association. Set
\[
 q=A_ba/f,\quad d=D_b t/f,\quad n=N_b/O_b,\quad
 \beta=1/(1+n),\quad u=t/(1+d),\quad l=z+t+j,\quad \lambda=al/(q(a+l)).
\]
A sufficient condition is
\[
 \boxed{\,2\beta h\ge l+\lambda,\qquad
   \beta+(1-\beta)\frac{h-(l+\lambda)/(2\beta)}{E}\ge 3/4.\,}       \tag{1}
\]
Then for all sufficiently large regulator totals R and sufficiently
large $bR$, convergence holds for all sufficiently small $m\ge0$.
The thresholds are simultaneous. Use arbitrary nonnegative starts at
positive growth and the conserved totals with the usual stationary
boundary exception at zero growth. In particular the test applies to
fixed positive b. It is independent of the limiting value of free
output y, although the thresholds can depend on k.

## A weighted convolution inequality

For a real strictly proper stable rational filter F suppose that
$F(s-\rho)$ is stable with nonnegative real part on the imaginary
axis, for some $\rho>0$. For any real bounded input v and positive
bounded differentiable weight W on complete trajectories, suppose
$W'\le 2\rho W$. Then under invariant averaging
\[
                         [Wv\,F(\partial)v]\ge0 .             \tag{2}
\]
This is a weighted version of the
[positive-real dissipation argument](https://people.eecs.berkeley.edu/~arcak/EECI/Lessons/Lesson1.pdf).
For a direct proof, truncate the input to $[0,T]$. Against the
multiplier $e^{2\rho t}$ the supply integral up to each $s\le T$
is nonnegative. Indeed truncate again at s, apply Plancherel to the
input multiplied by $e^{\rho t}$ and use causality and the shifted
filter. The integral against W is therefore nonnegative by integration
by parts with the positive nonincreasing factor $W e^{-2\rho t}$.
The missing history changes the integral by a bounded amount
independent of T by exponential decay. Average, divide by T and
pass to the limit. This proof also works for each separately
normalized invariant average used below.

## The shifted filter

Write $g=1/q$ and define
\[
 B=z(1+us)(1+js)+t(1+js)+j,\qquad
 M=a(1+us)(1+js)+B+agsB ,
\]
\[
 F(s)=\frac{l/(a+l)-B(s)/M(s)}s
     =\frac{N(s)}{(a+l)M(s)} .
\]
The filter satisfies the hypothesis of (2) whenever
$0<\rho\le 1/(l+\lambda)$. The [exact check](computations/verify_shift.py)
uses the cubic Routh–Hurwitz criterion on $M(s-\rho)$ and expands
$\Re\{N(\mathrm i\omega-\rho)M(-\mathrm i\omega-\rho)\}$ as a
quadratic in $\omega^2$. Put $L=a+l$, $R=(w+l)L+agl$ and
$\rho=L/R$ with $w\ge0$. Use $t=u(1+d)$, and clear denominators
by multiplying the shifted M and N by $R^3$ and $R^2$ respectively.
The four cubic tests after the positive leading coefficient have
2,124, 2,177, 1,270 and 59,234 positive terms. For the frequency
polynomial the counts in descending powers are 9,590, 27,816 and
24,658. Each polynomial has a term independent of w. No root approximation enters this check.

## Applying the weight

Use the contradiction sequence, flux time and rescaled invariant
averages of [09](09_projection.md) with $R,bR\to\infty$ and $m\to0$.
That reduction still applies: free r is $R-O(1)$, $br\to\infty$
uniformly and $bp_*=O(1/R)$ by the transfer balance. These are the
only estimates on b needed to eliminate free p in deviations.
Use U,Z,T,P,H,Y for the six relative deviations in a,z,t,j,h,y.
Thus P denotes transfer complex deviation, not free p. Write
$V=(1+U)(1+Y)-1$ and $D=q(U-Z)$. As in [11](11_kernel.md),
$1+Y,1+H$ stay uniformly positive on the selected sets. Put
$x=zZ+tT+jP$. The filter replacements in 09 give, up to errors
vanishing in the normalized norm,
\[
 x\simeq BP,\quad D\simeq sBP,\quad MP\simeq-hH,\qquad
 aU+x\simeq-hH .
\]
The polynomials act on the filtered P. In particular
\[
                D\simeq -h s(B/M)H .
\]
The substitution is legitimate even for D since $sB/M$ is proper
and stable. The actual H has bounded normalized derivative by the
complex equation. Integration by parts now gives
\[
 [D\log(1+H)]\simeq -h[H'(F H')/(1+H)],\qquad
 [DH]\simeq -h[H'(F H')]\simeq -(a/h)[DU] .
\]
Indeed $(B/M)H=lH/(a+l)-F H'$ and the first term integrates
to zero in both pairings. Also $[Dx]\simeq0$ by $x'\simeq D$ for
the filtered replacement.

Choose $\rho=1/(l+\lambda)$ and write $h_*$ for the actual complex
equilibrium along the sequence. The exact equation is
$\eta_* H'=V-H$, $\eta_*=f/(N_b+O_b+m)\to h\beta$.
For $0\le\theta<1$ with $2\rho h\beta(1-\theta)>1$, use
\[
                    W=\frac1{1+H}-\theta h_*/E .
\]
Since $h_*(1+H)\le E$ and $V\ge-1$, one has
$W'\le W/(\eta_*(1-\theta))\le2\rho W$ eventually.
By (2),
\[
            [D\log(1+H)]\le -\theta(a/E)[DU]+o(1).           \tag{3}
\]
Take $\theta$ up to $1-1/(2\rho h\beta)$ by continuity of the
limiting bound. At equality in the first condition of (1) one may
slightly increase $\rho$ first: strict Hurwitz and strict positivity
of all three frequency coefficients persist on a neighbourhood.
All quantities paired with the limiting constants have bounded
normalized norms.

## Finishing the estimate

In the reciprocal estimate of 11 use (3) in place of kernel
nonnegativity. More explicitly,
\[
 [H'/(1+Y)]\le[(1+U)H'/(1+H)]
       \simeq [D\log(1+H)]/a ,
\]
by the complex equation and $aU'+hH'\simeq-D$.
Using the [square-root minorant](10_reciprocal.md) $f_1$ with
Lipschitz constant $9/8$, put $G(p)=f_1(1+p)-1$. The Y balance
multiplied by $1/(1+Y)-1$ gives, as in 11,
\[
 0\ge 2[(U-P)G(P)]+\gamma[UD]+S/h-o(1),\qquad
 \gamma=\beta+(1-\beta)\theta h/E,\quad S=[U(aU+x)] .
\]
Here the term from the transfer complex is bounded below by
$2[(U-P)G(P)]-[UV]$, and
$[UV]\simeq[UH]-\beta[UD]$ by the U balance.

For precision the needed threshold on $\gamma$ is only $3/4$.
The successive pairs of the chain $P+D,Z,T,P$ satisfy
$[(X-Y)G(Y)]\ge-o(1)$: the first difference is
$zZ'+d(Z-T)$ and the others are scalar filter derivatives.
Extend G linearly below its original domain when applying the
[chain estimate](20_nonlinear_filter.md). The three-step chain
gives $2[DG(P)]\ge-(3/4)\|D\|^2-o(1)$.
The last two steps give $2[(Z-P)G(P)]\ge-(9/16)\|Z-P\|^2-o(1)$.
Moreover
\[
 [ZD]\ge[Z(Z-P)]-o(1)\ge(3/4)\|Z-P\|^2-o(1),
\]
since $\|Z\|^2-\|P\|^2$ is the sum of the squared successive
differences through T up to vanishing errors. With $U=Z+D/q$
the first two terms in the reciprocal bound therefore sum to at
least $-o(1)$. Now $S\ge a\|U\|^2+z\|Z\|^2-o(1)$ by 09.
The same recovery as there forces all six deviations to vanish
in normalized norm, a contradiction.

## An example missed by the earlier tests

Take $(a,z,t,j,h,y)=(1/10,10,10,10,100,10)$ and
$(q,d,n)=(1,1/10,1/10)$, with any positive flux f. The balances
give physical rates and $E=1301/10$. Condition (1) holds already
with $\theta=0$ in the argument. The left side in 09 never exceeds
$4(1+n)\sqrt{a/y}<1$ and the bound of 10 fails. The cubic M has
a nonreal pair closer to the imaginary axis than the real pole,
with no cancellation, so the kernel in 11 changes sign. In fact
the real pole is below $-9$ and the sum of the three decay rates
is less than 12. The frequency polynomial in 23 is
$-38223407/21296000$ at $\omega=1/20$. The checker verifies these
last root and frequency tests exactly. The new conclusion concerns
finite, sufficiently high regulator totals, including zero dilution.
