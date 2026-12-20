# Fast output binding alone at slow growth

Keep the seven rates $A,B,C,D,F,N,O$ of [78](78_uniform_transfer.md)
in compact positive ranges satisfying
\[
 C\le O,\qquad
 (B+F)C+B^2\le B(D+F+BD/F).                                   \tag{1}
\]
There are finite K and positive $\epsilon$ depending only on
those ranges such that global convergence holds for
\[
                  k\min(E,R)\ge K,\qquad 0\le m\le\epsilon,
                  \qquad I\ge B+O.                            \tag{2}
\]
There is **no restriction on b or J**. If one adds
$bJ\min(E,R)/(I+J)\ge K$ the lower bound on I can be dropped,
even when J varies over all positive values. Here I is transfer
dissociation, J is catalytic release and R is total regulator.
The usual conclusions hold for arbitrary nonnegative starts at
positive dilution and imposed totals at zero dilution, including
the stationary boundary exception above threshold. For example
$B=C=D=F=O=1$ satisfies (1), with A,N arbitrary.

The proof combines a bound on the supply from the ATP-bound
state with a bound on the velocity of free output. Once output
vanishes in the limit, the [correlation lemma](83_correlation.md)
handles a finite transfer binding rate.

## Scales along hypothetical failures

Suppose failures occur with $k\min(E,R)\to\infty$, $m\to0$,
and either $I\ge B+O$ or $bJ\min(E,R)/(I+J)\to\infty$.
Take subsequences throughout, with the seven rates converging.
By [74](74_output_graph.md), $E/R$ stays bounded. Scale
concentrations by using E as unit, multiplying b,k by the
original E. Then $E=1$, $R$ stays bounded below and $k\to\infty$.
By [78](78_uniform_transfer.md), J and
\[
 d=bRJ/(I+J+m)
\]
stay bounded below. Write $\lambda=1/J$, $\tau=1/(I+J+m)$,
$\kappa=1/R$, all bounded, with limits denoted by the same
letters. On compact interior omega sets disjoint from equilibrium
write
\[
 j=Jc,\quad P=p+c,\quad W=r+c=R-y-h,\quad \rho=r/R .
\]
Use the shifted bound of [81](81_switch_barrier.md), so y is
uniformly bounded even when R diverges. Thus all deviations
from equilibrium are bounded, including that of r.

If both d and J diverge, (1) implies the rate test of 81.
For bounded R apply 81 and for diverging R use
[80](80_rapid_growth.md). Therefore either d has a finite
positive limit, or d diverges with J tending to a finite
positive value.

## Equilibrium and normalized complete trajectories

The steady balances give $j_*\le Ft_*$,
$j_*=(O+m)h_*+my_*$, $j_*=d p_*\rho_*$ and
$a_* y_*\to0$. The limiting z is positive. Otherwise t,a,j,h,c
vanish, $p=1$ and $\rho=0$. This forces bounded R since
$r=R-O(1)$, and $y=R$ violates the shifted bound. Thus
$t,a,j,h$ have positive limiting values by the t, $a+h$,
P and $y+h$ balances at $m=0$, and $y_*\to0$.

Let M be the largest absolute species deviation on the set.
We extract limits of trajectories through points attaining M
both in absolute variables (using $\rho$ instead of r if needed)
and in deviations divided by M. Write $\Delta$ for unscaled
deviations. All limiting trajectories are bounded and Lipschitz.
The normalized one is nonzero at time zero. We give the
compactness details for the two transfer regimes.

**Finite d.** The equation
\[
             \tau j'=d(P-\lambda j)(\kappa W-\kappa\lambda j)-j
\]
bounds j uniformly by comparison since $p,\rho\le1$. Also
$\Delta j=O(M)$ by subtraction, using
$\Delta(p\rho)=\rho\Delta P+p_*\kappa\Delta W
 -\lambda(\rho+\kappa p_*)\Delta j$.
The derivatives of $P,W,a+h,z,t,y+h,a-y$ are therefore
$O(M)$ by the balances. Differentiate the displayed equation.
The coefficient of $j'$ on the right is
$-1-d\lambda(\rho+\kappa p)$ and the remaining terms are
$d(\rho P'+\kappa p W')=O(M)$. Comparison on complete orbits
gives $j'=O(M)$, even when $\tau\to0$.

**Diverging d, finite J.** Here $\Delta j=O(M)$ directly.
If R remains bounded, use the projection of
[82](82_residence.md) without its rate test. Indeed
$b/(I+J+m)\to\infty$ and $c_*$ stays bounded below, so the
error is $o(M)$ and $pr=0$ in absolute limits. If R diverges
then $r/R\to1$ uniformly and $p_*\to0$. The difference equation
\[
 (\Delta p)'=-(br+m)\Delta p+F\Delta t+I\Delta c-bp_*\Delta r
\]
gives $\Delta p=o(M)$ since $(1+I)/(bR)\to0$. Thus $p=0$
in the absolute limit. In both cases the normalized p,r
deviations are on a static graph as in [44](44_fast_limits.md),
including the constant zero p deviation in the second case.
The other slow coordinates above again have derivatives $O(M)$.
The limiting transfer derivative on the face $p=0$ is
$j'=J(Ft-j)$ and on $r=0$ it is $j'=J(Oh-j)$ almost everywhere,
by the P,W balances and zero limiting dilution.

In both regimes the output projection of [45](45_two_pools.md)
has forcing $O(M)$ and damping at least
$\sqrt{k(N+O+m)h_*}\to\infty$, so the error is $o(M)$.
The free differences and corrected pools yield the asserted
compactness exactly as in 82. Pass the balances to the limits
by integration. In particular $ay=0$ on absolute trajectories.

## Two bounds on the absolute trajectories

All rates from here on are limiting rates. First $Ft\le Bz$.
Indeed for $w=Ft-Bz$ and $L=D+F+BD/F$,
\[
 w'=-Lw-\big(BL-B^2-(B+F)C\big)z-B(Aa+j)\le-Lw .
\]
Use boundedness in the infinite past. Next set
$Q=Oh+Bz$ and $g=j-Q$. When $y>0$ we have $h'=Bz$
and $y'=g$ almost everywhere. At $y=0$ we have $h'=j-Oh$
almost everywhere. Hence with
$D_0=B(O-C)z+BOh+B(Aa+Dt)\ge0$,
\[
 Q'\ge D_0+\begin{cases}
      B g & g\ge0,\\
      (B+O)g & g<0 .
 \end{cases}                                                   \tag{3}
\]
These identities have [symbolic checks](computations/verify_correlation.py).

For diverging d and finite J the two inputs $Ft,Oh$ are
at most Q. Thus for $g\ge0$ we have $j'\le0$.
The same holds at finite d if $\tau=0$. In fact
$j=d p\rho$ and differentiation gives
\[
 (1+d\lambda(\rho+\kappa p))j'=
           d\{\rho(Ft-j)+\kappa p(Oh-j)\}.
\]
In both cases $g_+'\le-Bg_+$, so $g\le0$.

For finite d and $\tau>0$ the limiting J is finite and
$I=1/\tau-J\ge B+O$, since the alternative with diverging
effective binding is impossible. Use the net association flux
$v=j+\lambda j'$, or equivalently
$v=(\lambda/\tau)d p\rho-I\lambda j$. Then
\[
 j'=J(v-j),\qquad
 v'=(\lambda/\tau)d\{\rho(Ft-v)+\kappa p(Oh-v)\}+I(j-v).
\]
Write $f=v-Q$. Wherever $g\ge\max(f,0)$, $g'\le-Bg$ by (3).
Where $f\ge\max(g,0)$, the two input terms in $v'$ are
nonpositive. Thus
\[
 f'\le I(g-f)-B g\le-B f \quad(g\ge0),\qquad
 f'\le -I f+(I-B-O)g\le-B f \quad(g<0).
\]
The positive maximum of the two excesses decays at rate at
least B. Boundedness on the whole line gives $f,g\le0$.

Consequently y is nonincreasing in every case. A backward
translate limit with constant positive y would have $a=g=0$.
Then $h'=Bz$ and $j'\le0$ by the same estimates, including
$v\le Q$ when present. Thus (3) forces $h=t=0$ identically.
Then $z=j=c=0$, contradicting the shifted bound. Therefore y
is identically zero. The normalized y deviation vanishes also.
Indeed when $M\to0$, $a_*$ stays bounded below, so the output
projection as in 81 gives $\Delta y=o(M)$ directly.

## Eliminating motion with zero free output

For diverging d and finite J this follows from the first test
in 44, contradicting the nonzero limit. For finite d use
[83](83_correlation.md). To verify its hypotheses, denote by
$P_1,L_1,H,U$ the limits of the normalized deviations of
$p,r,h,j$ respectively. Write $\nu=\lim M/R$. Then
\[
 H'=U-OH,\quad L_1=-H-\lambda U,\quad
 U+\tau U'=d\big((\rho_*+\nu L_1)P_1+\kappa p_* L_1\big).
\]
The last equation follows by subtracting equilibrium before
taking limits. Moreover $\rho_*+\nu L_1=\rho$,
$d p_*\rho_*=Oh_*>0$, and $\kappa h_*+\nu H\ge0$.

We check that $\rho$ stays bounded below. This is immediate
when $\kappa=0$. Otherwise r is bounded, and translate limits
are compact. At any zero of r we have $h+\lambda j=R$ since
$y=0$. For $\tau>0$, $j'=-j/\tau$ there, so $r'=0$ implies
$Oh=(1-\lambda/\tau)j\le0$. Thus $h=0$ and $h'=0$ implies
$j=0$, impossible. For $\tau=0$, $j=d p\rho=0$ there.
If $\lambda>0$ then $j'=0$ at this minimum by the differentiated
algebraic equation above, a continuous equation. In either
case $r'=0$ forces $h'=0$, again impossible. Thus the lemma
applies, ruling out the remaining normalized trajectory.
This proves the two assertions.
