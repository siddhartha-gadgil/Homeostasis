# The fourth free reactant and the only small relative excursion regime

In [46](46_fluctuations.md) one may include free ADP-bound EnvZ a in
the oscillation claim. Thus each of p, r, y, a must have oscillation
at least a positive multiple of M along any sequence of failures with
both totals diverging. In particular all four minima divided by E
must tend to zero, by applying the last argument of 46 also to y.

## A fourth frequency test

Take normalised limits through maximizers of M as in 46. Suppose
the normalised a deviation is constant. Then the absolute scaled a
limit is constant as well. If it is strictly positive, the absolute
scaled y vanishes, and the normalised y deviation is constant too.
Indeed for any two fixed times the partner difference divided by M
tends to zero by the product graph estimate in 46. This is impossible.
Hence the scaled absolute a vanishes identically.

At zero limiting dilution this is impossible: scaled h has derivative
$Bz\ge0$. Take any limit of translates towards the past. Then h is
constant so $z=0$, hence $c=t=0$ by the z equation and $h=0$ by
the $y+h$ equation and boundedness. As in 46 this violates $W\ge R-S$
after scaling. Thus $m>0$ in the limit.

Take time averages along a subsequence of intervals of increasing
length in the absolute scaled limit. With the notation of 46 we have
\[
 B\bar z=m\bar h,\qquad K\bar z=J\bar c+m,\qquad
 J\bar c=(O+m)\bar h+m\bar y .
\]
Hence $\bar z,\bar h>0$ and $mK>B(O+m)$.

Return to normalised deviations in [flux coordinates](44_fast_limits.md),
now using a for the reference capacity and A for the signed signal.
Subtract any constant time average solving the linear equations,
so $A=0$. Set $s=m+\mathrm i\omega$ and
\[
 T_0=(1+us)^{-1},\quad V=1+q+zs+dus/(1+us),\quad
 X=(1+cs)V,\qquad Q=q/(hs).
\]
Then $T=T_0 Z$, $C=VZ$, $H=QZ$, and
\[
                      sP=(T_0-X)Z,\qquad sR_f=(Q-X)Z .
\]
Here $R_f$ denotes the signed free regulator coordinate. At real
argument m, V equals the physical K times the reference capacity z.
Therefore $Q(m)<V(m)$ by $mK>B(O+m)$. At $\omega\ge0$,
\[
 |X|\ge\Re V\ge V(m)>\max(1,Q(m)),\qquad \Im X\ge0 .
\]
Indeed the real part of $us/(1+us)$ is minimal at zero frequency.
Both $T_0,Q$ lie in the closed fourth quadrant with real parts at most
$1,Q(m)$ respectively. Consequently
\[
 \Re((X-T_0)\overline{(X-Q)})\ge
 (|X|-\Re T_0)(|X|-\Re Q)>0 .
\]
See the [Lean sign proof](lean/FourthRow.lean). Conjugation gives the
other half of the axis.

As in 46 choose the subtracted constant to put the remaining pair
on its graph. This is possible since the zero-frequency solution with
$Z=1$ has both P and $R_f$ strictly negative by the same inequalities.
The product $(sP)(sR_f)$ in time therefore has integral bounded above
on all intervals by the first-row argument of 44. Apply its first
cutoff argument with Z as input. Two bounded derivatives suffice since
$C=VZ$ is Lipschitz, and the z balance gives this regularity.
Here the frequency form is even bounded below by a positive constant,
so the translated Z belongs to $L^2$ and vanishes at both ends.
All translate limits at infinity are constant by the linear balances.
Restoring the subtracted offsets, these constants vanish by 46. Thus
the original A was zero. Repeat the same estimate without offsets:
the cutoff errors now tend to zero, since $Z,Z'$ vanish by the z
equation, and $sP,sR_f$ vanish by their linear balances. The endpoint
product tends to zero too. This gives $Z=0$ in the original normalised
limit, forcing all signals zero and contradicting the maximizer.

## A double transition is necessary for small relative excursions

If $M/E\to0$, all four equilibrium reactants must consequently vanish
after division by E. The limiting dilution is positive by 45.
With $\rho=\lim R/E$ and $U=CF/(D+F+m)$ as in 46, the limiting
equilibrium balances reduce to
\[
 Bz=mh,\quad Ft=Uz=(J+m)c,\quad Jc=(O+m)h,\quad
 1=z+t+c+h,\qquad \rho=c+h .
\]
All four surviving amounts are strictly positive. In particular
\[
 \boxed{m U J=B(J+m)(O+m)},\qquad
 \boxed{\rho=\frac{1+(O+m)/J}{
   1+(O+m)/J+(m/B)(1+C/(D+F+m))}} .
\]
These are necessary conditions only. For fixed rates the first equation
is a cubic after clearing the denominator. There are at most two positive
solutions since the cubic has negative constant and negative leading
coefficient when written with the left side first (three positive roots
would give opposite signs). In particular there are none if
$CF/(D+F)\le B$ since $(J+m)(O+m)>mJ$.

The calculation isolates a possible singular regime which a proof by
compactness at the concentration scale alone would miss. Elsewhere
any failure at large comparable pools requires macroscopic oscillations
of all four free reactants.
