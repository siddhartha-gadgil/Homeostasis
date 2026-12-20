# A derivative multiplier for rapid dissociation

This gives a fourth test for the [high-regulator theorem](09_projection.md).
For fixed rates and enzyme total, the conclusion is global convergence
at all sufficiently large regulator totals and all sufficiently small
dilutions, with only the stationary boundary exception at zero dilution.
In particular the test works for every sufficiently large dissociation
rate N with the other rates fixed. The bounds on regulator and dilution
can depend on N. This complements [small dissociation](10_reciprocal.md).

Use the limiting amounts and flux ratios of the projection theorem.
Write $j=c$, $u=t/(1+d)$, $l=z+t+j$, $\beta=1/(1+n)$, $\eta=h\beta$.
Define polynomials in a formal derivative s by
\[
 T_0=1+js,\quad Z_0=(1+us)T_0,\quad X_0=z Z_0+t T_0+j,\quad
 D_0=sX_0,\quad A_0=Z_0+D_0/q.
\]
Form the real polynomial of $v=\omega^2$ by evaluating at
$s=\mathrm i\omega$, with $(B,C)=\operatorname{Re}(B\overline C)$,
\[
 Q(v)=(A_0,1)+(1-\beta)(A_0,D_0)
 +\frac{a|A_0|^2+(A_0,X_0)}h
 +\eta\big((s A_0,1+D_0)+a|s A_0|^2\big).
\]
The test is $Q(v)>0$ for every $v\ge0$. It suffices to check
$Q_1+2\sqrt{Q_0 Q_2}>0$, subscripts denoting coefficients.
Indeed $Q_0=1+(a+l)/h$ and all coefficients from degree two to
degree four are positive. To see this, put $K=z(u+j)+tj$,
$L=zuj$, $B=u^2+uj+j^2+du^2$. Then
\[
\begin{aligned}
(A_0,1)&=1-(uj+K/q)v,\\
(A_0,D_0)&=Bv+(1+d)u^2j^2v^2+v|X_0|^2/q,\\
(A_0,X_0)&=l+(dj^2u+z(j^2+u^2))v+zj^2u^2v^2,\\
(sA_0,1+D_0)&=(z+du-l/q)v+
  (dj^2u+z(j^2+u^2)+L/q)v^2+zj^2u^2v^3 .
\end{aligned}
\]
Also $|X_0|^2=l^2+(K^2-2lL)v+L^2v^2$ with $K^2>2lL$,
and $|A_0|^2=|Z_0|^2+2(Z_0,D_0)/q+|D_0|^2/q^2$.
At $\beta=0$, $Q_1$ is positive since $B>uj$ and $l^2>K$.
As N grows the limiting amounts other than y, as well as q,d, are
unchanged, proving the claim about sufficiently large N.

## A nonlinear identity

For this step only, use any positive smooth signals A,H,Y and any D
on a compact invariant set, with derivative averages zero and
\[
 V=AY=H+\eta H',\qquad a A'+hH'=-D .
\]
Here A denotes the free ADP-bound ratio. Then
\[
 [(A+\eta A')Y']=
 -[D\log A]/h
 -\frac{\eta}2[(H+V)(A'/A)^2]
 -\frac{\eta^2}h[(D'-DA'/(2A))A'/A].                       \tag{1}
\]
Indeed $[AY']=-[A'H/A]-\eta[A'H'/A]$ with
$[A'H/A]=[D\log A]/h$. Adding $\eta[A'Y']$ leaves
$\eta^2[A'H''/A]-\eta[V(A'/A)^2]$ besides the log term.
Substitute for $H''$ and use $[A'A''/A]=[(A')^3/(2A^2)]$.
The same proof permits vanishing errors in the second balance
and its first derivative, provided the multipliers of the errors
have bounded norms. In the logarithm term we need $[\log A]$
only paired with an error.

Suppose now $D=q(A-Z)$ and Z is a convolution of A against
a probability measure on past times. Jensen's inequality for
$x\log x$ and the supporting line at A give $[D\log A]\ge0$.
Moreover
\[
 2[(D'-DA'/(2A))A'/A]/q
 =[(A')^2/A-(Z')^2/Z]+[Z(A'/A-Z'/Z)^2]\ge0.
\]
The first difference is nonnegative by Jensen for the convex
function $(x,b)\mapsto b^2/x$ and invariance of the average.
Thus (1) gives a sign for a quantity whose unweighted version
$[AY']$ is harder to control.

## Passing to the limit

Use the contradiction sequence and normalized averages of the
[projection proof](09_projection.md). Here A,Z,T,C,H,Y are **ratios**
to the actual equilibrium, so C is the ratio for transfer complex.
All are bounded above and A,Z,H are uniformly bounded away from
zero. Indeed the limiting complete orbits used in the
[positive filter proof](11_kernel.md) cannot have a zero of A or Z
by the same backward propagation of zeros.

Use the fixed limiting flux f as time scale. Take $\eta_*=f/(N+O+m)$,
so $AY=H+\eta_*H'$ exactly. With $D=q(A-Z)$ the second balance
in (1) holds to vanishing error in normalized norm, using a and h
at the actual equilibria. Its first derivative does too. This follows
from the equation of the sum of the two concentrations, since the
actual flux coefficients converge and $A',Z',H',Y'$ have bounded
norms and are pointwise bounded by the equations. Likewise $A''$
is bounded in norm. The log multiplier has bounded norm by the
lower bound on A. Thus the integrated identity holds with $o(1)$
error, with constants replaced by their limits.

Replace $Z,T,C$ by the bounded complete response to A of
\[
 z Z'=q(A-Z)+C-Z+d(T-Z),\quad u T'=Z-T,\quad j C'=T-C.
\]
This is a stable positive linear system, since its matrix is
irreducible with nonnegative off-diagonal entries, nonpositive
row sums and one strictly negative row sum. Its response to constant
one is one, so Z is a probability convolution, bounded below as A is.
For precision, first replace the transfer complex concentration by
the sum of that complex and free phospho-enzyme, **in deviations**
and divided by the actual equilibrium complex amount. By the projection
proof this changes the ratio by a vanishing norm and gives the three
equations up to errors tending to zero in norm. Convolution with
the exponentially decaying matrix exponential then gives vanishing
replacement errors for all three ratios and also for $Z'$ by its
equation. This justifies both sign arguments in (1), using the
replacement only on the right. We obtain
\[
                   y[(A+\eta A')Y']\le o(1).
\]

With the filtered ratios on the right and tildes denoting subtraction
of one, the Y balance and enzyme total give
\[
 yY'\simeq \widetilde C+
 \frac{a\widetilde A+z\widetilde Z+t\widetilde T+j\widetilde C}{h}
 +D+a A'.
\]
Use $A-1$ instead of A in the left multiplier since $[Y']=0$.
All deviations on the right are now the indicated polynomials
in differentiation applied to $\widetilde C$, including
$\widetilde A=A_0(s)\widetilde C$. Thus the averaged product
is exactly the quadratic form of Q up to vanishing errors,
using $[\widetilde A'\widetilde X]=-[\widetilde A D]$ for
$\widetilde X=X_0(s)\widetilde C$.

A strictly positive Q with positive leading coefficient dominates
$\epsilon(1+v^4)$ for some $\epsilon>0$. This gives the corresponding
norm inequality by integration by parts. Indeed the even polynomial
$Q(\omega^2)-\epsilon(1+\omega^8)$ is a sum of squares of real
polynomials by pairing conjugate roots. Average its representation
at $\omega$ and $-\omega$ to separate even and odd parts. Each
square becomes a squared norm after replacing $\omega^2$ by $-s^2$
and an extra factor $\omega$ by s. Equivalently apply this argument
after subtracting a smaller multiple of $1+v+v^2+v^3+v^4$.
The filtered variables have the required derivatives from the
equations and smoothness on each compact set. We conclude that
$\widetilde C$ and its first four derivatives tend to zero in norm.
The polynomial relations and enzyme total then force the other
enzyme deviations to vanish. The Y equation as in the projection
proof gives vanishing Y deviation, contradicting normalization.

For finite free regulator, the transfer input is a product of
two varying species. Formula (1) still holds in the closed model,
but the probability convolution used for both signs need no longer
be available.
