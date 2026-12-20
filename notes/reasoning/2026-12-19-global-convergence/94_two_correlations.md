# Two opposite correlations in the slow phosphorylation limit

There is a three-dimensional limit in which phosphotransfer still
has an explicit association, dissociation and catalytic step.
For this system we prove global convergence at **every positive
dilution rate**, with no restrictions on the positive kinetic
constants and totals. We then transfer the result to a regime
of the eight-species system. The main point is a nonlinear
identity for the output which keeps its sign under dilution,
when the closed-set-point estimate of [93](93_closed_resets.md)
is no longer available.

## The reduced system

Use the amounts Z of sensor outside the phosphorylated sensor
pool, u of phosphorylated regulator, and c of transfer complex.
Write $p=E-Z-c,\ r=R-u-c$. For positive $s,\kappa,b,I,J,m$
consider
\[
 \begin{aligned}
 Z'&=Jc-sZ+m(E-Z),\\
 u'&=Jc-\kappa Zu-mu,\\
 c'&=bpr-(I+J+m)c .
 \end{aligned}                                                  \tag{1}
\]
The same sensor pool Z supplies phosphorylation at effective rate
s and removes free output with second-order constant $\kappa$.
This approximation retains sequestration in the transfer complex
and drops the concentration held in the dephosphorylation complex.
Its asymptotic interpretation is given below.

The polytope where all five amounts are nonnegative is invariant.
In particular
\[
 p'=sZ+Ic-(br+m)p,\quad
 r'=\kappa Zu+Ic+mR-(bp+m)r .
\]
At equilibrium $Z=(Jc+mE)/(s+m)$ and $u=Jc/(\kappa Z+m)$
are increasing in c, strictly so for positive m. Hence p,r
decrease and the c equation has a unique root between zero and
the first zero of p or r, by opposite endpoint signs.
Every complete trajectory in the polytope is interior, since at
a zero the derivative must vanish, and the source terms force
successively $Z,r,p,c,u$ positive.

Use stars for equilibrium and $X,U,C,P,L$ for deviations of
$Z,u,c,p,r$. Write $A\simeq B$ if the difference is the time
derivative of a continuously differentiable function of state
bounded on the compact invariant set in question. We will derive
two inequalities for the same product PL, each up to such terms.

## Binding imposes a negative correlation

On any compact invariant set let
\[
           \gamma=1+(s+m)/J,\qquad D=I+m+br_* .
\]
Since $P=-X-C$ we have
\[
 X'=-J(P+\gamma X),\qquad
 b P L=\frac{((s-I)X-DP)P}{p_*+P}-\frac{PP'}{p_*+P}.
\]
The last term is a derivative. The first fraction is concave in P
at fixed X since its second derivative at t is
\[
 -\frac{2p_*(Dp_*+(s-I)X)}{(p_*+t)^3},\qquad
 Dp_*+(s-I)X=sZ+I(E-Z)>0 .
\]
As in [83](83_correlation.md) take the tangent at $P_0=-\gamma X$.
The denominator $p_*+P_0$ stays bounded away from zero, because
adding $1/(J\gamma)$ times its derivative gives p, so it is
an exponential average of p over the past. The tangent slope
times $P-P_0=-X'/J$ is another derivative, the slope depending
only on X. Hence
\[
 b PL\le -\frac{\gamma(s-I+D\gamma)X^2}{p_*-\gamma X}
                       + B_1'                                  \tag{2}
\]
for a bounded state function $B_1$. The coefficient in the
numerator is strictly positive.

## The output balance imposes the opposite sign

Set $G=X-U$, $a=m+\kappa Z_*$ and $d=m+s-\kappa u_*$.
Here $d>0$ since $\kappa Z_*u_*\le Jc_*\le sZ_*$.
Subtract the first two equations in (1). The exact error relation
and a product identity are
\[
 G'=(a+\kappa X)U-dX,\qquad
 (a+d+\kappa G)XU-GG'=aU^2+dX^2 .                              \tag{3}
\]
The denominator $a+d+\kappa G=2m+\kappa V$ is positive, with
$V=s/\kappa+Z-u$. Indeed
$V'=\kappa Z(Z-V)+m(E+s/\kappa-V)$, so V has positive minimum
on the set. Thus
\[
                   XU\simeq\frac{aU^2+dX^2}{a+d+\kappa G}
\]
by a primitive in G. This identity avoids treating the output
as a linear response with a fixed binding coefficient.

Finally $P=-X-C,L=-U-C$ and
\[
 JC=X'+(s+m)X=U'+(m+\kappa Z)U+\kappa u_*X .
\]
Consequently
\[
 PL\simeq C^2+\frac{s+m}{J}X^2+\frac{m+\kappa Z}{J}U^2+
       \left(1+\frac{\kappa u_*}{J}\right)
              \frac{aU^2+dX^2}{a+d+\kappa G}.                   \tag{4}
\]
Combining (2) and (4) bounds $C^2+X^2+U^2$ by a constant times
a bounded state derivative. On a complete trajectory its integral
over the line is finite. By uniform continuity the deviations tend
to zero at both ends. The derivative then integrates to zero over
the line, forcing the trajectory to be constant. Every omega set
therefore consists of the equilibrium alone.

The same proof applies to bounded whole-line solutions of the
linearization, replacing p in the denominator by $p_*$, Z in
the U coefficient by $Z_*$ and dropping $\kappa XU$ from $G'$.
In (2) take the quadratic tangent with constant denominator.
The new primitives are quadratic. Thus even the linearized system
has no nonzero bounded complete solution.


## Transfer to the eight-species system

**Theorem.** Keep the bounds on $A,B,N,O,D+F,C/(D+F)$ of
[93](93_closed_resets.md) and any fixed $\eta>0$. For sufficiently
small $f=CF/(D+F)$ there is global convergence whenever
$m\ge\eta f$, uniformly over **all** $b,k,I,J,E,R>0$.

Suppose failures with $f\to0$, scaling $E=1$. By 92 we can
assume $I+J\le Kf$. Return to physical rates temporarily, using
$Z=a+h+z+t,u=y+h$ and the notation for deviations and M in 93.
In particular $|\Delta c|\le M$ by the same comparison with
additional damping m. The stable nucleotide estimates hold also
with this common damping. If $M=0$ the same argument as in 93
gives equilibrium. Work on compact interior invariant sets in the
prescribed class as in 04.

At equilibrium $ky_*\le Kf$. Indeed $Oh_*\le Ft_*\le f z_*$
and $Bz_*=Aa_*+m(a_*+h_*)$; m is bounded by [65](65_catalytic.md),
so absorb the small multiple of $h_*$ and use the h balance.
Uniformly on the sets and at equilibrium,
\[
 Z\ge m/(m+2f),\qquad u\le J/m
\]
by $Ft\le2fZ$ and the two pool equations. Also
$\|\Delta Z\|_\infty\le (J M+f\|\Delta t/r_0\|_\infty)/m$,
where $r_0=C/(D+F)$.

We give details on the output estimates. If $k\to0$, then
$\|\Delta h\|_\infty=o(M)$ by the same scalar estimate as in 93.
If k is bounded below then $u=o(1)$ by the long interval proof
of 93: $j\le J=O(f)$, $Z\le1$, and on the putative interval
with u bounded below, $\int h,\int kay$ are bounded by the u,h
equations. Thus $\int a$ is bounded. Integrating the X-pool
equation for $a+h$ bounds $\int z$ since m is bounded, hence
$\int t$ is bounded, contradicting the positive lower bound on Z.
In this case a is bounded below too. In fact if m has positive
limit use the minimum argument in 91. For $m\to0$,
$Z'=O(f+m)$ and $h=o(1)$, so the stable block of 90 tracks the
stationary response to Z with error $o(1)$ as in 93. In particular
$ka$ is bounded below. The weighted two-state estimate in 93,
with added dilution, gives $\|\Delta h\|_\infty+\|U\|_\infty
=O(fM)$.

Thus in all cases $\|\Delta h\|_\infty=o(M)$. If $m/f\to\infty$,
the same two-state equation in ordinary absolute sum norm gives
$\|U\|_\infty\le K fM/m$ by the common dilution shift, and the
Z bound gives $\|X\|_\infty\le K fM/m$. This contradicts M.
So take $m/f$ tending to a finite positive value. When $k\to0$,
$h=o(1)$ also in absolute amounts by the boundedness of u, and
the same tracking proves a is bounded below. If $k/f\to\infty$
the weighted two-state estimate now gives
$\|U\|_\infty\le K f M/\min(k,1)=o(M)$.
In every case the nucleotide estimates give, with
$\zeta=(1+B/A+r_0)^{-1}$,
\[
 \Delta t/r_0=\zeta X+o(M),\qquad
 \Delta a=(B/A)\zeta X+o(M),\qquad a=(B/A)\zeta Z+o(1).
\]
Use $X'=O(fM)$ and the stable block as in 93. The corresponding
absolute t estimate follows in exactly the same way.

### Limit on the slow time scale

Use time $f t_{\rm physical}$ and henceforth let $m,I,J,b$
denote the physical rates divided by f. Use $s=\lim\zeta>0$.
Pass to limits of the bounded first-order rates, with $m>0$
in the limit and $I,J\ge0$. Normalize all deviations by M from
now on, and translate a maximum of $|X|$ or $|U|$ to time zero.
Both are bounded by one and $|C|\le1$, with $C=\Delta c/M$.

For finite limiting physical $k/f$ the limiting X,U equations
are exactly the deviation equations of (1), with
$\kappa=\lim (k/f)\beta(B/A)\zeta$ using physical k and
$\beta=O/(N+O)$. In the normalized equations the bilinear
error term has coefficient $\kappa\lim M$. To see this without
differentiating any small error, use the pool $u-\beta h$,
whose physical derivative is
\[
              J_{\rm phys}c-\beta k ay-m_{\rm phys}(u-\beta h).
\]
Its normalized deviation is $U+o(1)$ with bounded derivative in
slow time. The absolute and normalized tracking estimates above
justify the limiting product. Similarly X has bounded derivative.
For infinite limiting $k/f$ use just $U\to0$ and the X equation.
Thus X,U have locally uniform subsequential limits, with at
least one of modulus one at zero. Take a weak local limit of C
against integrable tests by boundedness, so the integrated X
equation passes to the limit. If limiting J is zero then X and
U vanish by their stable scalar equations on the whole line
(or the bound on U for infinite $k/f$), impossible.

In the finite output case the limiting equilibrium balances imply
$d=m+s-\kappa u_*>0$ by the same argument as in (1).
The scaled identity (3) uses $\kappa\lim M$ in front of G
in the denominator. Its positive lower bound $2m$ follows from
the same V equation for the limiting absolute solution
$Z_*+(\lim M)X,u_*+(\lim M)U$ if $\kappa>0$, and is immediate
for $\kappa=0$. Thus (4) holds for the limiting deviations.
For infinite output binding use instead
\[
                    PL\simeq C^2+(s+m)X^2/J
\]
since $U=0$. Here and below $P=-X-C,L=-U-C$ are the limiting
normalized free deviations. The identities hold almost everywhere
with locally absolutely continuous primitives.

### The transfer equation at arbitrary association speeds

The actual u is uniformly bounded. If $R\to\infty$ then
$r/R\to1$ uniformly. For bounded $bR$ the normalized c equation
in the limit is $C'=-g(X+C)-(I+J+m)C$ with constant
$g=\lim bR$ and the convergence is locally uniform. Together
with X this is a stable constant system by its trace and
determinant. For $bR\to\infty$ scalar comparison gives
$C+X\to0$ since $bp_*/(br)\to0$ and X has bounded derivative.
Again the X equation forces zero, then so does the U equation.

Take R bounded. At finite limiting b the c equation passes
directly to the limit, with normalized product coefficient
$b\lim M$. The limiting absolute p is bounded below by the
positive source $sZ$ in its equation and bounded loss, since
$Z\ge m/(m+2)$ in scaled units. Thus (2) applies with denominator
$p_*+(\lim M)P$ before the tangent and $p_*-(\lim M)\gamma X$
afterwards. Its concavity test uses the limiting absolute Z,
and also works at $\lim M=0$. If b tends to zero, C vanishes
by its homogeneous limiting equation. Otherwise (2) and (4)
give the same whole-line contradiction as for (1). With merely
measurable C one needs only uniform continuity of X,U and their
square integrability to conclude they vanish at both ends, since
the primitives in (4) use just these variables. In this finite
b case C is itself uniformly Lipschitz.

It remains to take $b\to\infty$ and bounded R. In this case
\[
                          PL\le0\quad\hbox{a.e.}                \tag{5}
\]
Indeed $b(p_*+r_*)\to\infty$. Otherwise $p_*,r_*\to0$ and
$b p_*r_*\to0$, so $c_*\to0$ and $Z_*\to1$, contradicting
the limiting Z balance with $s>0$. We show that C before passage
to the limit lies within $o(1)$ of the interval with endpoints
$-X,-U$. If it lies below by $\epsilon>0$ at some time, keep
the endpoint value of C as a barrier on a fixed short preceding
interval. Both $P,L$ there are at least $\epsilon/2$ whenever C
is at or below the barrier, by the uniform modulus of X,U up
to vanishing errors. The normalized association difference is
$b(rP+p_*L)$, at least $b(r_*+p_*)\epsilon/2$ since $r\ge r_*$.
Thus the derivative of C is uniformly large positive below the
barrier, impossible by backward integration and boundedness.
Above the interval use $P,L\le-\epsilon/2$ and
\[
 (p_*r_*-pr)/M
 \ge \max\{r_*(-P),p_*(-L)\}
 \ge (p_*+r_*)\epsilon/4 .
\]
This gives the opposite contradiction. The interval constraint
passes to the weak limit because its two endpoints converge
locally uniformly. This proves (5).

Now (4) or its zero-U version gives an integrable bound on
$X^2+U^2+C^2$ on the whole line. The bounded derivatives of
X,U force them to vanish at both ends. All primitives agree at
the ends, so reintegration forces the deviations to vanish,
contradicting the normalization. This proves the theorem.

The [symbolic checker](computations/verify_two_correlations.py)
tests the scaled identities, including the tangent calculation.
The dynamical and limiting arguments are analytical.
