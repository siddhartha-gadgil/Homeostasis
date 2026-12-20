# Three total quasi-steady reductions and a stable choice of projection

The obstruction in [54](54_outward.md) concerns projection to a constant
product. Instead project each complex onto the zero set of its actual
time derivative, including release and dilution. This is the total
quasi-steady-state construction for enzyme systems, as in
[Ciliberto, Capuani and Tyson](https://doi.org/10.1371/journal.pcbi.0030045).
Here we test stability for the ADP-dependent model. The graph can
also be used in an exact change of coordinates without discarding
any differential equation, as in [56](56_one_graph.md).

**Theorem.** Eliminate either or both of the transfer and
dephosphorylation complexes by the total quasi-steady construction.
For all positive kinetic constants and every $m\ge0$, every positive
equilibrium of the resulting system is locally exponentially stable
on the class of prescribed totals. If h is eliminated, the stronger
conclusion holds that at every positive point of the class the error
from the positive equilibrium evolves by a Hurwitz secant matrix.
This last statement concerns a matrix evaluated at a single point.
It gives no conclusion about switching between matrices.

## Construction and matrix

Use [physical notation](04_execution_trace.md), and put
\[
 K_c=I+J+m,\quad K_h=N+O+m,\quad
 X=a+h,\quad g=y+h,\quad P=E-X-z-t,\quad R_1=R-g .
\]
Thus $P=p+c$ and $R_1=r+c$. The four equations common to all cases are
\[
\begin{aligned}
 X'&=Bz-A(X-h)-mX,\\
 z'&=A(X-h)+Dt+Jc-(B+C+m)z+mE,\\
 t'&=Cz-(D+F+m)t,\qquad g'=Jc-Oh-mg .
\end{aligned}
\]
Use $c'=b(P-c)(R_1-c)-K_c c$ and $h'=k(X-h)(g-h)-K_h h$
for retained complexes. For an eliminated complex use the root with
nonnegative free amounts of the corresponding right side. Each root
exists uniquely by opposite endpoint signs on the interval from zero
to the smaller pool and a strictly negative derivative throughout that
interval. It is smooth up to the boundary by the implicit function
theorem. Equilibria correspond exactly to those of the full system.

Write the linearized equations in the same coordinates, now omitting
the source and using $P=-X-z-t,\ R_1=-g$ for perturbations. Put
\[
 i=br_*/K_c,\quad j=bp_*/K_c,\quad
 u=ky_*/K_h,\quad v=ka_*/K_h .
\]
An eliminated complex is represented by
\[
            c=(iP+jR_1)/(1+i+j),\qquad h=(uX+vg)/(1+u+v).
\]
A retained one has equation $c'=K_c(iP+jR_1-(1+i+j)c)$ or
$h'=K_h(uX+vg-(1+u+v)h)$. These same equations describe **exact
deviations** if i and u are kept at their equilibrium values and
j and v use the current absolute free p and a. For example the
product difference in the h equation is $y_*\Delta a+a\Delta y$.
This choice matters for the bounds below.

## Two parameter inequalities

With $W=A+m+mu,\ U=D+F+m$, at equilibrium
\[
 CF W i J v = B U u\big(i(J+m)+m\big)\big((O+m)v+m\big).
\]
Indeed $h_*=u a_*=v y_*$, $c_*=i p_*$, $Bz_*=W a_*$,
$Ut_*=Cz_*$, $Ft_*=(J+m)c_*+mp_*$, and
$Jc_*=(O+m)h_*+my_*$. Thus
\[
 B U O u\le CF W,\qquad
 ACF i J v\le B U u\big(i(J+m)+m\big)\big((O+m)v+m\big).
\]
The first inequality also implies $BOu\le CW$. It is independent
of j and v so remains true for the secant choices. The second is
needed only when h is retained.

## Exact verification

Run [verify_qss.py](computations/verify_qss.py) with Python, SymPy
and python-flint and assertions enabled. The script constructs the
field matrices above, transposed, and forms the characteristic
polynomial multiplied by the denominator $1+i+j$ or $1+u+v$ for each
eliminated complex. Write the coefficients in descending order as
$a,b,c,f,g$ in degree four, appending h in degree five, solely for
this calculation. The polynomial variables in the script use d for
the retained dissociation constant, I or N.

* The quartic constant coefficient plus $Jj(BUOu-CFW)$ has strictly
  positive nonzero coefficients and includes a term independent of m.
  Each quintic constant is the quartic constant multiplied by the
  retained $K_c$ or $K_h$ by elimination at zero frequency.
* In both degrees the leading coefficient, first Hurwitz minor b,
  and second $D_2=bc-af$ test strictly positive by coefficients.
  In degree five the third $D_3=fD_2-b^2g+abh$ passes the same test.
* For the last required minor use $fD_2-b^2g$ in degree four and
  $gD_3-h(cD_2-abg+a^2h)$ in degree five. Lower the polynomial by
  replacing factors $BOu$ in negative terms by $CW$ until none of
  these terms remains eligible. For c alone eliminated, in the remaining
  negative terms independent of u replace $ACFiJv$ by its upper bound
  above. For h alone eliminated the remaining negatives are covered by
  pairs of positive monomials with the negative exponent vector as
  their midpoint. The checker doubles the polynomial and subtracts
  nonnegative squares, tracking all debits.

| Eliminated | Negative counts under first substitution | Last positive terms |
|---|---|---|
| both | 590, 17, 0 | 61,830 |
| h only | 22,911, 1,688, 12 | 2,449,602 |
| c only | 13,606, 1,355, 313, 270 | 2,851,551 |

Every final polynomial has a surviving term independent of m. The
last Hurwitz minor is the constant coefficient times the preceding
minor. Routh–Hurwitz proves the theorem. Because neither case with h
eliminated uses the second inequality, the same signs apply to all
positive secant choices of j and v.

In particular the retained part of the full Jacobian in coordinates
using deviations from these nullclines as errors is Hurwitz at zero
errors. This removes the specific outward direction in 54. It does
not establish a block diagonal Lyapunov matrix for all rates.
