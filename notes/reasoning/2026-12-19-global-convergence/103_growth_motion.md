# Uniform catalytic motion at every growth rate

**Theorem.** The [finite-window theorem of 102](102_flux_motion.md)
holds with a common positive excursion fraction for **all $m\ge0$**.
As there, $B/A,C/D,J/F,O/F$ range in compact positive intervals,
$A/F,D/F$ are bounded below by positive constants, and $b,k,I,N$
and both protein totals are unrestricted. The fluxes are measured
relative to the equilibrium for the actual dilution rate and totals.

At positive growth this applies on the limiting class even if the
initial totals differ from the targets. The main difficulty is the
limit of weak growth. The normalized total phosphorylated regulator
can then be unbounded. We compare different points of the same
invariant set to avoid assuming any uniform bound on it.

## Frozen balances

Use the contradiction setup, units $F=1$ and notation of 102.
We may take $m>0$ bounded by [65](65_catalytic.md) and pass to
subsequences throughout. Indeed global attraction with local
stability precludes a larger compact invariant set by uniform
attraction on that set. Zero flux deviation again forces the
equilibrium by the linear equations. Write
\[
 H=d/O,\quad X={\bf1}^\top n+H,\quad U=Y+H,\quad
 P=-X-q/J,\quad R_1=-U-q/J .
\]
These last two are normalized free p and r deviations.
Exactly $U'=q-d-mU$, so $|mU|\le2$ by extrema.
The nucleotide estimate of 102 with $L-m\,{\rm Id}$ gives
\[
 n=(m\,{\rm Id}-L)^{-1}(e_2 q-m e_1 H)+o(1),
 \qquad n_1=\xi_m q-\zeta_m H+o(1),\qquad
 X=\chi_m q+\theta_m H+o(1).                                  \tag{1}
\]
Here $\xi_m,\chi_m,\theta_m$ are uniformly bounded above and
away from zero, and $0\le\zeta_m=O(m)$. To check these claims
put $T=C/(D+1+m)$ and $D_0=m+Bm/(A+m)+(1+m)T$.
The frozen z row is $(q-AmH/(A+m))/D_0$, the t row T times
this, and the a row $(B\Delta z-mH)/(A+m)$. In particular
$\theta_m=AT/((A+m)D_0)$ by $mX=q-\Delta t$ for frozen rows.
The equilibrium has an additional positive source $mE$ in the z
row. Thus with $\gamma=ky_* /(N+O+m)=h_*/a_*$,
\[
 (1+\gamma\zeta_m)h_*=\gamma\xi_m(Jc_*+mE),\qquad
 \gamma\xi_m/(1+\gamma\zeta_m)\le1/O,                         \tag{2}
\]
using $Oh_*\le Jc_*$. In particular $\gamma$ stays bounded
as $m\to0$.

Here are the comparison rules used below. Translate a selected
point to time zero. On every fixed bounded interval q,d and n
are constant up to $o(1)$ by 102 and (1). When U also has
oscillation $o(1)$ there, the same holds for P and $R_1$, even
if U itself diverges. If in a comparison of two such points
both free reactants are strictly higher by fixed positive
normalized margins at the first, then the limiting q there
cannot be strictly smaller. Indeed subtract
$c'=bpr-(I+J+m)c$ on the two translated intervals, divide by M
and integrate over a unit interval. A fixed negative difference
of q gives a uniformly positive derivative difference, impossible.
The equilibrium is also available for comparison.

For H use
\[
 H'=(N+O+m)(\gamma n_1-H)+kaY .                              \tag{3}
\]
In particular a uniformly negative Y precludes a strictly positive
limiting gap $H-\gamma n_1$, by the same integration. More
generally, if $\gamma$ is bounded and Y at the first point is
higher by a fixed margin, the limiting H difference cannot be
strictly below $\gamma$ times the $n_1$ difference when comparing
to equilibrium. For two nonequilibrium points the coefficient
of the $n_1$ difference in the subtracted law is instead the
scaled free output at one of those points. We handle that
coefficient explicitly below.

## Excluding positive limiting growth

If m stays bounded below, then $U=(q-d)/m+o(1)$ by its
exponential filter. Take any translated limit. Reverse signs of
all deviations if necessary to make $q\ge0$ in the limit, leaving
actual coefficients unchanged. If $U<0$, then $H>q/O$.
By (1),(2),
\[
 \gamma n_1-H=(1+\gamma\zeta_m)
   \left(\frac{\gamma\xi_m}{1+\gamma\zeta_m}q-H+o(1)\right).
\]
The error inside is small since $\zeta_m$ is bounded below
when m is bounded below. This contradicts (3) since $Y<0$.
If $H<0$ then $U>0$ and the opposite comparison gives the same
contradiction. Thus $U,H\ge0$. For $q>0$ both free reactant
deviations are strictly negative by (1), contrary to transfer
comparison. For $q=0$, $OH+mU=0$ forces both zero.
This excludes a normalized maximum.

## Weak growth and the two extremal pools

Now $m\to0$. First $mU=o(1)$ uniformly. Otherwise take a
maximum of $|U|$ and orient deviations by its sign there so
$mU$ has positive limit. At the point $q-d=mU$, and U varies
by $o(1)$ on bounded translated intervals by its equation.
Here $\zeta_m\to0$ and $O\gamma\xi_m\le1+o(1)$.
Since Y diverges positively, (3) requires $d\ge\rho q$
in the limit with $\rho=\lim O\gamma\xi_m\in[0,1]$.
Hence $q>0,d\ge0$, contradicting transfer comparison.

In what follows use limiting constants in asymptotic formulas.
From (1), $n=\xi q+o(1)$ with $\xi$ of 102. Use the shifted
row $V=L_1-Y$ there, so
\[
 V=B_1q+D_1d-U+o(1),\quad
 B_1=(1+\alpha)\xi_1+\xi_2+\tau\xi_3,\quad
 D_1=(1+\alpha+\beta)/O .
\]
At an extremum of V we have $q=d+o(1)$. Indeed on each bounded
translated interval the change in V is $-(q-d)t+o(1)$ by
the U equation. Both time directions are available.

We claim **every sequence of points with $q-d\to0$ has
$q,d\to0$**. Otherwise orient so the common limit is positive.
U varies by $o(1)$ on bounded translated intervals. Transfer
comparison with equilibrium requires $U\le-q/J+o(1)$ since
$P$ is strictly negative. Thus V is strictly positive there.
At a maximum of this oriented V we again have equal limiting
flux deviations. A strictly negative common value would imply
$U\ge-q/J+o(1)$ by transfer comparison, giving negative V.
A strictly positive common value would give $U\le-q/J+o(1)$
and $Y<0$ bounded away from zero.

To exclude that positive value use the exact derivative
\[
 V'=k\beta aY+k\beta(y_*-S)n_1-mV,\qquad S=A\alpha/(k\beta).
\]
The coefficient of $n_1$ need not be negative. At equilibrium
[06](06_logarithm.md) gives
\[
 k\beta(y_*-S)=m(V_*-E-S)/a_*
       \le m(\alpha+(\alpha+\beta)\gamma),
\]
where $V_*$ denotes the absolute shifted weight at equilibrium.
This follows by subtracting the sensor total from the weighted
sum. Since $n_1=\xi_1 q+o(1)>0$ and
$\gamma\xi_1\le1/O+o(1)$, the positive contribution divided by
m is at most $(\alpha\xi_1+(\alpha+\beta)/O)q+o(1)$.
But $V\ge(B_1+D_1)q+o(1)$ strictly exceeds that bound.
Thus $V'<0$ at the maximum, impossible.

Consequently at this maximum both flux deviations tend to zero.
There P tends to zero and U equals $-\max V+o(1)$.
Compared with the original positive common-flux point, both P
and $R_1$ are higher by fixed margins, since U is lower by at
least $(B_1+D_1)q+o(1)$. Transfer comparison is again impossible.
This proves the claim. In particular at both extrema of U,
$q,d=o(1)$ and $P=o(1)$, since $q-d=mU$ there.

## Comparing an arbitrary peak to a pool extremum

Take a point with a nonzero limiting pair. Orient so that
$q>0$ if q is nonzero, otherwise $d<0$. Compare to a minimum
of the oriented U, where both flux deviations tend to zero.
For $q>0$ we have $R_1$ lower than at the minimum by at least
$q/J+o(1)$, so transfer comparison requires $P\ge0$ in the
limit. Here and below use a sufficiently short fixed translated
interval to preserve strict gaps, since $|U'|$ is bounded.
By (1) this forces $d<0$.

In all cases H is strictly lower and Y strictly higher than
at the minimum, because $Y=U-H$. For $q>0$ also $n_1$ is
strictly higher. This contradicts the h equation directly
by monotonicity of the product ay and integration as for transfer.

It remains to check $q=0,d<0$, where $n_1=o(1)$ at both points.
We need a bound on $ky/(N+O+m)$ at the chosen peak, now using
physical unsigned concentrations. If $a_*/M$ stays bounded below,
then $a\ge a_*/2$ and $h=O(a_*)$ throughout the translated
interval, since $\gamma$ is bounded. Integrating
$h'/(N+O+m)=a\,ky/(N+O+m)-h$ bounds the integral of this
coefficient uniformly, which suffices.

Otherwise pass to $a_*/M\to0$. Then $h_*/M\to0$ and the
physical H deviation at the peak must be positive, so the
orientation is reversed. If $kM/(N+O+m)$ stays bounded,
the required coefficient is bounded pointwise by
$y\le S+(1+\alpha)a+z+\tau t+(\alpha+\beta)h$ from 06.
Indeed $z_*,t_*=O(a_*)$ by the equilibrium nucleotide balances
and $kS/(N+O+m)$ is bounded. If $kM/(N+O+m)$ diverges, the
same inequality gives a uniform bound on $y/M$ and hence on
the unsigned pool $u/M=(y+h)/M$ throughout the set. This
is impossible since on arbitrarily long fixed translated
intervals the normalized pool has derivative tending uniformly
to the nonzero constant $q-d$.

Finally subtract the h balances on the two translated intervals,
dividing by $M(N+O+m)$ and orienting as before. The product
difference contributes
\[
 \frac{k y_{\rm peak}}{N+O+m}(n_{1,\rm peak}-n_{1,\min})
 +\frac{k a_{\min}}{N+O+m}(Y_{\rm peak}-Y_{\min}).
\]
Here subscripts specify trajectories, with actual free concentrations
in the coefficients. The first term has integral $o(1)$ and the
second is nonnegative. The negative H difference contributes a
strict positive margin, whereas the integrated derivative tends
to zero. This last contradiction proves the theorem.
