# Slow transfer without a bound on regulator abundance

Fix compact positive ranges for the seven first-order rates
$A,B,C,D,F,N,O$ in the [physical notation](04_execution_trace.md)
and any upper bound on $kE$. There is a common $\delta>0$ such that
\[
               \min\{J,\ b(E+R)J/(I+J)\}<\delta
\]
implies global convergence for every $m\ge0$. Here R is total
regulator. There is no constraint on $R/E$, no positive lower bound
on $kE$, and no separate constraint on the transfer rates $b,I,J$.
The conclusions at zero growth include the usual closed boundary
classification and stationary exception above threshold.

In particular, sufficiently slow transfer catalysis J works even
with arbitrarily rapid association and arbitrarily small dissociation.
The earlier [slow-transfer theorem](14_transfer.md) used compact
positive ranges of both totals. Here the two potentially slow coordinates
are treated by the area spanned by two variations. At an extremum
of this area the recent history must have had little damping.
This permits freezing the enzyme subsystem just on that history.

## Bounds independent of R

Multiply every concentration and total by k, replacing b by $b/k$.
This preserves both terms in the test. Thus set $k=1$ and assume
only an upper bound on E. Suppose failures along a sequence with
the displayed minimum $\eta\to0$. Dilution stays bounded by the
[diameter criterion](40_diameter.md). Work on the compact invariant
support supplied by [36](36_transverse.md), disjoint from equilibria,
in the prescribed class. The [shifted weight](06_logarithm.md)
bounds y uniformly since the enzyme total and closed set point
are bounded. In particular $u=y+h$ is bounded even for unbounded R.

Use the [transient subsystem](14_transfer.md)
\[
 X=(a,z,t,h),\quad p=E-c-\mathbf1^\top X,\quad r=R-u-c,\qquad
 X'=(\mathcal L(y)-m)X+e_z(Jc+mE),
\]
\[
 u'=Jc-Oh-mu,\qquad c'=bpr-(I+J+m)c.
\]
Here $\mathcal L(y)$ has reversible channels $a,z$ and $z,t$,
exit F from t and transitions $a\to h$ at y and $h\to a$ at
$N+O$. As in 14 its propagator decays uniformly exponentially,
also with any bounded nonnegative additional rate from h to a.
All constants below are uniform along the sequence. Comparison
from the past gives
\[
 Jc\le E\eta,\qquad |X|\le K E(m+\eta),
\]
using $c\le E$ and $c\le bER/(I+J+m)$. With differences between
two complete trajectories the c equation is
\[
 \Delta c'=-(I+J+m+b(r_1+p_2))\Delta c
            -br_1\mathbf1^\top\Delta X-bp_2\Delta u .
\]
Consequently
$J\|\Delta c\|\le K\eta(\|\Delta X\|+\|\Delta u\|)$
in the supremum norm over the past. Indeed use either absorption
by $b(r_1+p_2)$ or the bound $b(E+R)$ against $I+J$.

If m stays bounded below, $u\le E\eta/m$. The contracting $(y,h)$
equations with dilution have difference forcing bounded by
$J|\Delta c|+2y_2|\Delta a|$ in 1-norm. Thus the norm of their
difference is bounded by $K\eta(\|\Delta X\|+\|\Delta u\|)$.
The X difference equation, forced by $J\Delta c$ and $a_2\Delta u$
with the extra rate $a_2$ from h to a, gives the same estimate.
Absorption forces the set to be a point, a contradiction.

Hence $m\to0$. If J stays bounded below use the preceding c estimate
with the past supremum weighted by $\exp(\lambda t)$ for $t\le0$,
$\lambda=\sqrt{m+\eta}$. This costs a factor at most two since
$\lambda<(I+J)/2$ eventually. The X estimate gives
$\|\Delta X\|\le K(m+\eta)\|\Delta u\|$ by absorption.
Integrating the u difference backwards yields
\[
 \|\Delta u\|\le|\Delta u(0)|+K(m+\eta)\|\Delta u\|/\lambda .
\]
Projection to u therefore has a Lipschitz inverse. The induced
scalar equation is Lipschitz for each fixed member, so a maximum
on the compact invariant set gives an equilibrium by uniqueness.
This is again impossible.

## The two slow coordinates

It remains to consider $J\to0$. Put $\epsilon=m+J$,
$g=br$, $v=bp$, $L=I+J+m+g+v$, $e=e_h-e_a$.
Now $|X|+|u'|\le K\epsilon$. Write tangent rows for two
solutions as $U,C,Q$ in $u,c,X$ respectively. The matrix Q has
four rows. They obey
\[
 U'=-mU+JC-OQ_h,\quad C'=-LC-g\mathbf1^\top Q-vU,\quad
 Q'=H Q+a e U+J e_z C ,
 \qquad H=\mathcal L(y)-m\,\mathrm{Id}-a e e_h^\top .
\]
Use determinants of two rows denoted by $\wedge$ and put
\[
 S=U\wedge C,\quad V=U\wedge Q,\quad W=C\wedge Q,\quad
 T_{ij}=Q_i\wedge Q_j .
\]
Writing $H^{[2]}$ for the additive compound and using antisymmetric
entries of T, the equations are
\[
 \begin{aligned}
 S'&=-(m+L)S+OW_h-g\mathbf1^\top V,\\
 V'&=(H-m\,\mathrm{Id})V+JW-O T_{h,\cdot}+J e_z S,\\
 W'&=(H-L\,\mathrm{Id})W-g\textstyle\sum_i T_{i,\cdot}-vV-a e S,\\
 T'&=H^{[2]}T+a e\wedge V+J e_z\wedge W .
 \end{aligned}                                                   \tag{2}
\]
Here the last two wedges are ordinary exterior products of columns.

Multiply all area variables by $\exp(\epsilon t/2)$ and retain the
letters. This adds $\epsilon/2$ to each diagonal. On a forward
interval use supremum norms and write B for the initial area norm.
Uniform exponential decay for H and its exterior square gives
\[
 \begin{aligned}
 \|V\|&\le K(B+\epsilon\|W\|+\|T\|+\epsilon\|S\|),\\
 \|W\|&\le K(B+\|T\|+\|V\|+\epsilon\|S\|),\\
 \|T\|&\le K(B+\epsilon\|V\|+\epsilon\|W\|).
 \end{aligned}
\]
For W retain $\exp(-\int_s^t L)$ and integrate $g+v\le L$
against it. This is why arbitrarily large association derivatives
do not affect the estimates. Absorption yields
\[
 \|V\|+\|W\|\le K(B+\epsilon\|S\|),\qquad
 \|T\|\le K(B+\epsilon^2\|S\|).                                  \tag{3}
\]

## The history of a record value

For each sufficiently late member of the failure sequence these
weighted area propagators are unbounded over times and points on
the support. Indeed the invariant transverse measure of 36 has
nonnegative average growth, so at each duration some transverse
variation has length ratio at least one. Wedge with the velocity,
whose magnitude lies between two positive constants on this support.
The unweighted area ratio is bounded below for these choices,
also in the present linear coordinates for fixed parameters.
The exponential weight proves unboundedness.

Thus by (3) we can choose a first crossing of an arbitrarily large
absolute S relative to B. The durations can be taken arbitrarily
long since the coefficients are bounded for each fixed member.
Translate the crossing to time zero, change orientation and rescale
so that the intervals extend back to times tending to $-\infty$,
$B=o(\epsilon^2)$, $S(0)=1$, $|S|\le1$ and $S'(0)\ge0$.
In particular $V,W=O(\epsilon)$ and $T=O(\epsilon^2)$.

On every fixed past interval $[-T_0,0]$ one has
\[
 S=1+O_{T_0}(\epsilon),\qquad
 \int_{-T_0}^0 L\,dt=O_{T_0}(\epsilon).
\]
Indeed while $S\ge1/2$ the weighted S equation gives
$S'\le -L/4+K\epsilon$ by $g\le L$. Integrating backwards
precludes a crossing of $1/2$ for small $\epsilon$, and integrating
again with $S(-T_0)\le1$ gives the second estimate.

Extract limits of the compact first-order rates, $J/\epsilon$,
$m/\epsilon$ and E. On fixed past intervals u and c converge
after a subsequence to constants, since $|u'|\le K\epsilon$ and
$|c'|\le K L$ by bounded p and c. Thus y converges to a constant
$y_0$ and $H\to H_0=\mathcal L_0(y_0)$ uniformly there. The
bounded $X/\epsilon$ converges on these intervals to the constant
solution of the limiting stable system with constant forcing.
Indeed integrate from an earlier time and use uniform exponential
decay to discard the initial value as that time tends to $-\infty$.
Write $a_0\ge0$ for the limiting $a/\epsilon$.

Apply the same argument to $W/\epsilon$. On each fixed past
interval all terms containing $L,g,v$ have vanishing integral
in absolute value by (3) and the history estimate. The limiting
equation is $w'=H_0w-a_0 e$. Its bounded past solution is constant,
\[
                 w=a_0 H_0^{-1}e
                   =-\frac{a_0}{N_0+O_0}e_h ,
\]
since $H_0 e_h=-(N_0+O_0)e$. In particular $W_h(0)\le o(\epsilon)$.
The first equation of (2) at the crossing now gives
\[
 0\le S'(0)\le -m-L(0)+\epsilon/2+o(\epsilon)+K\epsilon L(0)<0
\]
because $L(0)\ge\epsilon$. This rules out the last sequence.
The sign is obtained from the recent history regardless of the
instantaneous size of $br$ or $bp$.
