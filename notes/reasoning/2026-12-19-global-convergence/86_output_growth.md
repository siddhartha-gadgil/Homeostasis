# Fast output binding at every growth rate with unrestricted transfer

Keep $A,B,C,D,F,N,O$ in compact positive ranges satisfying
\[
 \boxed{\qquad O\le B,\qquad
        3(B+O)\ge4(B+C),\qquad
        (B+F)C+B^2\le B(D+F+BD/F).\qquad}                    \tag{1}
\]
Then there is a finite K depending only on these ranges such that
\[
                        k\min(E,R)\ge K
\]
implies global convergence for all positive $b,I,J$ and **every**
$m\ge0$. R denotes total OmpR, k its phosphorylated form's
association rate with ADP-bound EnvZ. The full set of transfer
rates is unrestricted. Use arbitrary nonnegative starts at
positive dilution and prescribed totals with the usual stationary
boundary exception above threshold at zero dilution.
For example $B=D=F=O=1,\ C=1/2$ works for arbitrary fixed
positive A,N. The result also holds on an open set, for instance
near $B=D=F=1,\ O=0.9,\ C=0.3$.

This removes the slow-growth restriction of [85](85_release.md)
when $O\le B$. At positive growth dilution replenishes the supply
of unphosphorylated regulator. We control that additional supply
using the maximum output on a complete trajectory.

## Reduction

Suppose failures occur with $k\min(E,R)\to\infty$. We have $C<O$
by (1). By [40](40_diameter.md) we may use $m<B$, and 85
excludes $m\to0$. Take subsequences with limiting $0<m\le B$.
Use the scales, normalized deviations and compactness argument
of [84](84_output_only.md). As there take $E=1$ in the new
concentration unit, with R bounded below by [74](74_output_graph.md)
and k diverging. The parameters
\[
 d=bRJ/(I+J+m),\quad \lambda=1/J,\quad
 \tau=1/(I+J+m),\quad \kappa=1/R
\]
have subsequential limits, with d possibly infinite.
By [78](78_uniform_transfer.md), d and J stay bounded below.
If both diverge use [81](81_switch_barrier.md) for bounded R
and [80](80_rapid_growth.md) for diverging R. Indeed $C<O\le B$
and $(B+F)C\le B(D+F+BD/F-B)$ imply both tests of 81.

Here are the details needed to use 84 at positive dilution.
On absolute limiting trajectories write $j=Jc$ for the release
flux (retaining j as a variable even for $\lambda=0$),
$P=p+c,\ W=r+c$. At equilibrium z is bounded below by
$mE/(B+C+m)$, so t has positive limit. Also
\[
 (A+m)a_*\ge
 \left(B-\frac{mCF}{(D+F+m)(O+m)}\right)z_*
\]
by the balances as in 81. Thus a has positive equilibrium
limit since $C\le B$. Consequently $y_*\to0$. If $j_*\to0$,
then $h_*,c_*\to0$, $r_*/R\to1$ and $p_*\to0$ by
$j_*=d p_* r_*/R$. This violates the balance for P. Hence
$j_*,h_*$ stay bounded below.

All derivative bounds and projection estimates of 84 now apply:
the equations for the two pools are
\[
 P'=Ft-mP-j,\qquad W'=Oh+m(y+h)-j.                            \tag{2}
\]
In particular even for diverging R the dilution terms have
bounded deviations of order M, the largest absolute species
deviation. When d is finite the exact equation is
$\tau j'=d(P-\lambda j)\kappa(W-\lambda j)-j$ before taking
limits, so the same differentiated estimate controls $j'$.
When d diverges with J finite the p projection still applies
for bounded R, and for diverging R the loss $br+m$ in the p
equation controls the deviation as in 84. The output projection
has vanishing relative error because $h_*$ stays positive.
Thus it suffices to show that the absolute limiting trajectories,
including all translates and their limits, have $y=0$.
For $M\to0$ the normalized y deviation already vanishes by
the projection and the positive lower bound on $a_*$.

## Bounding both inputs

Use absolute limiting concentrations with $ay=0$. Let Y be
the maximum of free y over the compact closure of the translates
of a complete limiting trajectory. For diverging R use $\rho=r/R$
in this closure. Set
\[
 L=B+C,\qquad Q=Oh+Bz+mY,\qquad g=j-Q .
\]
We claim that
\[
                      Ft-mP\le Q,\qquad Oh+m(y+h)\le Q .       \tag{3}
\]
For the first use $w=Ft-Bz$. The proof of 84 now gives
$w'\le-(D+F+BD/F+m)w-BmE$, so $Ft\le Bz$.

For the second set $x=y+h-Y-z$. By (2) and the z equation,
\[
 x'=-(O+m)x+(L-O)z-O(Y-y)-mY-Aa-Dt-mE .
\]
Since $x\le h-z\le E-2z$ and $L\ge O$, comparison on the
whole line yields
\[
          x\le\frac{L-O-2m}{L+O+2m}E,\qquad
          z\ge\frac{mE}{L+m}.
\]
Thus $mx\le(B-m)z$ by
\[
 (B-m)(L+O+2m)-(L-O-2m)(L+m)
             =O(2B+C)-C L+2Bm>0 .
\]
The sign uses $O>C$. This proves (3).

The required comparison estimates are
\[
 \begin{array}{ll}
 Q'\ge(B+O)j-LQ & (g\le0),\\
 Q'\ge Bg+B(O-C)z & (g\ge0).
 \end{array}                                                  \tag{4}
\]
Indeed at $y=0$, $h'=j-(O+m)h$ almost everywhere, and at
$y>0$ one has $h'=Bz-mh$. Hence for $g\le0$ use
$h'\ge j-(O+m)h-mY$, and for $g\ge0$ use $h'\ge Bz-mh$.
In both cases the residual contains
$B(Aa+Dt)+m(BE-Bz-Oh)\ge0$ since $O\le B$.
The [symbolic check](computations/verify_output_growth.py)
verifies these bounds and the identities in (2)–(3).

## A strict bound at maximum output

In the case of diverging d and finite J, $j'=J(Ft-mP-j)$
on $p=0$ and $j'=J(Oh+m(y+h)-j)$ on $r=0$ almost everywhere.
Thus $j'\le0$ wherever $g\ge0$. For finite d and $\tau=0$
differentiate $j=d p\rho$ as in 84, replacing the two inputs
there by those of (3), with the same conclusion. In either case
the positive part of g decays at rate at least B by (4),
so $g\le0$ on a bounded complete trajectory. In fact g cannot
attain zero. By (3), $j'\le J(-g)$ in the first case and
$j'\le d(\rho+\kappa p)(-g)$ in the second. The first bound
of (4) is strictly positive near any contact since
$B+O>L$ and $Q\ge Bz$ is bounded below. Thus g would be
strictly decreasing on a neighbourhood of that contact.

For finite d and $\tau>0$ put $v=j+\lambda j'$. This equals
$bpr-(I+m)c$ before taking limits, with the product interpreted
as $(\lambda/\tau)d p\rho$ in the limit. Equations (2) give
\[
 j'=J(v-j),\quad
 v'=(\lambda/\tau)d\{\rho(Ft-mP-v)+
       \kappa p(Oh+m(y+h)-v)\}+(I+m)(j-v).
\]
Consequently v is nonincreasing whenever $v>\max(Q,j)$.
If g attains a nonnegative maximum in the translate closure,
we have $j'>0$ there. For a positive maximum use the second
bound in (4) and the left difference quotient. At zero use
the first bound and $B+O>L$. Thus $v>j\ge Q$ at the maximum.
Take the preceding interval with $v>\max(Q,j)$ as in 85.
It starts at $v=Q>j$, and (4) and (1) give the hypotheses of
the [exponential comparison](85_release.md). This contradicts
$j\ge Q$ at the final point.

If $Y>0$, take a translate limit attaining it. Near the maximum,
$y'=j-Oh-Bz-my$ since $a=0$. This is a continuous equation,
forcing $g=0$ at the maximum, impossible in every case. Therefore
$Y=0$.

## Normalized conclusion

For diverging d use the first frequency test of [44](44_fast_limits.md)
as in 84. For finite d apply [83](83_correlation.md) with
$\alpha=O+m$. The normalized identities of 84 now have
$H'=U-(O+m)H$ and $d p_*\rho_*=(O+m)h_*$ in the limit.
The required positive lower bound for $\rho$ follows as in 84.
At a zero for finite R we would have $r'=0$ and
$h+\lambda j=R$. If $\tau>0$, then $j'=-j/\tau$ and
$(O+m)h=(1-\lambda/\tau)j\le0$, impossible since $h=0$
forces $j=0$. At $\tau=0$, $j=0$ and $j'=0$ at the minimum,
again impossible. Both tests thus exclude the nonzero
normalized trajectory, proving the theorem.
