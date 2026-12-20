# Uniform convergence region around equal rates

**Theorem.** There exists an open neighbourhood of the all-ones vector
of eleven rates such that for **every** rate vector there, every pair
of positive totals and every dilution $m\ge0$, global convergence holds
with the [usual boundary classification](04_execution_trace.md), using
the actual closed set point. The neighbourhood is common to all these
choices. No numerical radius is asserted.

In particular one may take the nine first-order constants equal to any
positive number and both association constants equal to any other positive
number, or perturb these rates by sufficiently small relative changes.
Indeed scale time by the common first-order constant and concentrations
by the ratio of the association to the first-order constant.

We continue the [exact unit-rate certificates](42_unit_totals.md).
The extra [rank and strictness checks](computations/verify_unit_open.py)
use the same integer data. Run both checkers with Python and SymPy.
The argument needs special care at unbounded totals. Pointwise openness
of local exponential stability would not prove the theorem.

## Parameters

Use the physical notation of [04](04_execution_trace.md).
Write H,M,G for $p_*,a_*,r_*$ as in 42. Keep $g=M/H$.
Let
\[
 \tau=D/(D+F),\quad f=ACF/(B(D+F)),\quad
 z_0=A/B,\quad t_0=f/F,\quad c_0=f/J,\quad h_0=f/O,\quad
 \gamma=(I+J)c_0/b,\quad S=f(N+O)/(kO).
\]
Thus a closed positive equilibrium with the same H,M would have
regulator total
$R_0=S+(c_0+h_0)M+\gamma M/H$.
We need only treat $0\le m\le1+o(1)$ by [40](40_diameter.md).
Here and throughout, $o(1)$ means a bound tending to zero as the
rates approach one, independent of totals and m in that range.

The following estimates allow an overlap at $H=1$. There is a constant
$H_b>1$, arbitrarily close to one, such that, on shrinking the rate
neighbourhood,
\[
                  R\le R_0\quad\text{if }H\ge H_b
                       \text{ or }g\le4 .                     \tag{1}
\]
To see this, put
$P=(J+m)/J$, $U=CF/(B(D+F+m))$, $K=k/(N+O+m)$.
Then
\[
 h_*=KMy_*,\quad t_*=\frac{U}{F}((A+m)M+mh_*),\quad
 J c_*=(O+m)h_*+my_*,\quad
 y_*=\frac{U(A+m)M-mH}{\Delta},\quad
 \Delta=P m+ K M(P(O+m)-m U).
\]
Also $G=(I+J+m)c_* /(bH)$. The denominator is positive near unit
rates. Consider $D_0=(R_0-R)H\Delta/m$, cancelling m first using
the closed identities. This is a polynomial in H,M with continuous
coefficients in the rates and m, including at zero growth. At unit rates
it equals the polynomial from the high-H test in 42 divided by
$(2+m)^2$, since $\Delta$ here is the denominator in 42 divided by
$2+m$.

For clarity, the polynomial $(2+m)^2 D_0$ **at unit rates** has
the following coefficients in powers of M.
\[
\begin{aligned}
 [M^2]&=H(1+3m+m^2)-1,\\
 [M]&=H^2(m+2)^2+H(2m^3+10m^2+16m+7),\\
 [1]&=H^2(m^3+5m^2+8m+4)+H(m^4+7m^3+17m^2+16m+4).
\end{aligned}
\]
The same six monomials suffice at general rates by the displayed
balances. Thus after division of these three coefficients respectively
by $H,H^2,H^2$, strict positivity persists uniformly on $H\ge H_b$,
using compactness in $1/H$. For $M=gH$, divide $D_0$ by H and use
$0\le H\le H_b$, $0\le g\le4$. At unit rates the coefficient of H
after scaling by $(2+m)^2$ is at least $-g^2+7g+4>0$, the constant
term is positive and the quadratic coefficient nonnegative.
Compactness proves (1). At $m=0$ there is equality directly.

The other bounds used below are
\[
 \begin{aligned}
 E&\le H+(7/2+2m+o(1))M,& R&\le 1+o(1)+(1+o(1))M+G,\\
 G&\ge(1-o(1))g-\min(2m,3/2)-o(1),&
 y&\le S+(3/2+o(1))(E-p).
 \end{aligned}                                                \tag{2}
\]
Indeed the formula for $y_*$ gives $y_*\le1+o(1)$ by dropping
$-mH$ and the $Pm$ denominator term. Then use the same estimates
as in 42 for h,z,t and $c_*\le Ft_* /(J+m)$. For G use
\[
 G=\frac{I+J+m}{b(J+m)}
     \left(U(A+m)g+U m h_*/H-m\right).
\]
The output bound is the [shifted integrator estimate](06_logarithm.md)
with the coefficient of each of a,z,t,h bounded by $3/2+o(1)$.

## Linear equations for the two polynomial matrices

Use the same six error coordinates as 42. Write $\mathcal B(v,w,l,n)$
for the undiluted matrix obtained with binding deviations
$b(v\tilde r+w\tilde p)$ and $k(l\tilde a+n\tilde y)$ in the physical
equations. In the triangle of 42 the artificial vertex
$\mathcal B(H,0,R_0,M)$ has the following right and left null vectors:
\[
 \begin{aligned}
 v_*&=H v_0+\gamma e_6,\qquad
 v_0=(1,z_0,t_0,c_0,h_0,0)^\top,\\
 \ell&=((1+f/A)R_0,R_0,\tau R_0,S+h_0 M+fM/(bH),
                    (1+f/A)R_0+f/k,S+h_0 M)^\top .
 \end{aligned}
\]
These identities follow by multiplication. Put $w_c=e_4-e_6$,
$w_h=e_5-e_1$, $s_0=(1,1,1,1,1,0)^\top$. In particular
$w_h^\top\ell=f/k$, $w_c^\top\ell=fM/(bH)$.

In the high region use $H=H_b+x$, $P_1=(c_0+h_0)H+\gamma$,
$M=Hd/P_1$. In the small region $H=H_b x/(1+x)$,
$g=4d/(1+d)$, $M=Hg$, $P_1=(1+x)(1+d)$.
In both let $L_1=P_1\ell$. Let $V_1=v_*$ in the high region and
$V_1=(1+x)v_*$ in the small region. These are polynomials of
bidegrees at most $(1,1)$ and $(1,0)$ respectively.
Seek a symmetric matrix polynomial $Q=\sum_{i,j=0}^2Q_{ij}x^id^j$
and a scalar polynomial $\rho$ of bidegree at most $(2,1)$ such that
\[
                         Q V_1=L_1\rho.                      \tag{3}
\]
All constraints below are homogeneous linear equations on their
coefficients.

* In the small region require $Q_{0j}e_6=0$ and omit terms of
  $\rho$ independent of x. The 18 constraints already force the
  x-constant part of (3), leaving at most $3\cdot3\cdot6$ further
  constraints. Thus rank is at most 72.
* In the high region require $Q_{i2}w_h=0$,
  $Q_{i2}w_c\in\mathbb R s_0$ for $i<2$,
  $Q_{22}w_c=0$ and $Q_{2j}w_c\in\mathbb R e_6$ for $j<2$.
  This costs at most $18+2\cdot4+5+10=41$ constraints, since
  symmetry and $w_h^\top s_0=0$ remove one condition in each of
  the first three $w_c$ tests. Of the 72 equations of (3), four
  disappear by pairing the $d^2$ coefficient with $w_h$. Three
  more disappear by pairing the $x^3$ coefficient with $w_c$,
  since $w_c^\top L_1=fd/b$ and $e_6^\top v_0=0$.
  The overlaps use independent covectors. Hence rank is at most 106.

At unit rates and $H_b=1$ the checker verifies that the stored
solutions satisfy these equations and that both rank upper bounds
are attained exactly. Thus a maximal minor stays invertible and the
rank stays constant. Keeping the free coefficients fixed and solving
for the pivots gives continuous nearby solutions, jointly in the rates
and $H_b$. Choose $H_b>1$ sufficiently close to one for this and the
strict estimates below, then shrink the rate neighbourhood as in (1).


## Persistence of the matrix signs

Use the three vertices and the same tests as in 42, scaling the
matrix $\mathcal B$ by $P_1$. The first vertex has dissipation
annihilating $V_1$ by (3), so consider its leading five by five block.

In the small region the other two vertices use the congruence scaling
the last coordinate by $1/H$. The polynomial degrees remain at most
$(3,3)$. Indeed both Q and the scaled field matrix kill $e_6$ at
$x=0$, supplying a double factor x in the bottom diagonal and a
single factor on the rest of that row and column. The checker verifies
strict positivity of all 16 coefficient matrices in each of the three
tests at the original parameters. It therefore persists.

In the high region the undiluted matrix has r-variation
$-b w_c s_0^\top$, y-variation $k w_h e_1^\top$, M-variation
$-k w_h(e_4+e_5+e_6)^\top$, and H-variation $b w_c e_6^\top$.
The auxiliary linear constraints imply:

* For $d^3$ only the vertex with $r=R_0$ can have nonzero
  coefficients. They are nonnegative multiples of $s_0 s_0^\top$
  since $Q_{i2}w_c$ for $i<2$ are strictly positive multiples of
  $s_0$ at the original parameters and remain so.
* The $x^4$ coefficients are nonnegative multiples of
  $e_6e_6^\top$, with no $d^2$ term. Indeed $Q_{2j}w_c$ for $j<2$
  are strictly negative multiples of $e_6$ and $Q_{22}w_c=0$.

For $0\le i\le3$, $0\le j\le2$, strict positivity holds at both
vertices with $y=0$ by the checker. For the remaining vertex write
$B_{ij}$ for the full dissipation coefficients and $C_{ij}$ for their
leading five by five blocks. Write u for the first five entries of
$v_0$. The relation $B(x,d)V_1=0$ at this vertex implies
\[
               C_{3j}u=0,\qquad u^\top C_{22}u=0 .
\]
Indeed compare the $x^4$ coefficients, then the $x^3d^2$ coefficient,
using $B_{42}=0$ so $B_{32}v_0=0$. All $C_{ij}$ with $i\le2$
other than $C_{22}$ are strictly positive at the original parameters.
The $C_{3j}$ and $C_{22}$ there kill u and are strictly positive
on its orthogonal complement by the checked minors.

For the perturbed $C_{22}$ the mixed term requires care. For a vector
$v=t u/|u|+w$, $w\perp u$, the quadratic form is bounded below
by $-\delta |t||w|$ with $\delta\to0$, since the restriction on
the complement stays positive. The $C_{12}$ and $C_{32}$ terms
contribute at least $c(x t^2+x^3|w|^2)d^2$ for some fixed $c>0$.
This absorbs the possible loss $\delta x^2 d^2 |t||w|$ by the
arithmetic-geometric mean inequality. Hence the polynomial sign
persists on the entire unbounded region. The remaining strict
constant term ensures strict positivity of the block. Positivity of Q
itself follows by the connectedness argument of 42, retaining strictness
at the single test point by continuity.

## Regions using the second representation

Here $H\le H_b,\ g\ge4$. Put
$B_G=-b w_c s_0^\top$. Its direction does not change. In the small-M
test of 42 replace $5/2$ by a slightly smaller positive constant and
$23/4$ by a slightly larger one, using (2). The polygon becomes
\[
 0\le p\le K M,\qquad 0\le y\le S+L(KM-p)
\]
with K near $23/4$ and L near $3/2$. Use exactly the stored matrices.
The test on $B_G$ persists by scaling. For the congruence by $1/M$ on
the last coordinate, $A e_6=0$ and the unscaled field at the lower
G bound kills $e_6$ when $M=0$ on each vertex. Hence no pole remains.
All three polynomial coefficient matrices per vertex are strictly
positive at the original parameters by the checker.

For $M\ge1/2$ set $d=1/M$ and $L=G/M$. In the boxes of 42 increase
the final upper endpoint of m slightly, decrease the initial L
endpoints slightly, and increase K slightly. This is legitimate by
(2) and $H_b$ close to one. In the polygon for $(p/M,y/M)$ replace
the top by
\[
 \min\{S d+L_0(K-p/M),\ (1+\eta)d+1+\eta+L_+\}
\]
where $L_0$ is slightly larger than $3/2$ and $\eta$ is arbitrarily
small positive, chosen so $1+\eta\ge S$. Equivalently, to keep the
vertices affine in d, enlarge the first intercept from $S d$ to
$(1+\eta)d$ as well. The new vertices have the same form as in 42
with the common intercept $(1+\eta)d$, $U=\min(L_0 K,1+\eta+L_+)$
and horizontal cut $K-U/L_0$. All approach the original ones.

The matrices A,X in each box can again be kept fixed. At $d=0$
the product of A with the scaled field vanishes identically since
$A w_c=A w_h=0$ and only the binding terms remain. The semidefinite
tests on $B_G$ are unchanged up to a positive factor. Every other
required dissipation inequality is strict, hence persists at all
finitely many tests. The same positive interpolation argument completes
this region. Taking one neighbourhood satisfying the finitely many
continuity requirements proves the theorem.
