# All eight individual species detect convergence, even with bounded error

[Eight.limit and Eight.uniform_readings](lean/NetSlowCoreBoundaryEight.lean)
complete [34](34_any_species.md) and extend [450](450_five.md) to every
species. On the same admissible classes the existence of a limit of
any one species forces full convergence. [Eight.noisy](lean/NetSlowCoreBoundaryEightNoise.lean)
gives one finite set of nonnegative offsets and one error tolerance
ε>0 common to all species and parameters in a compact physical range.
At every sufficiently late base time, pick any single species. Allow
arbitrary errors up to ε in the baseline and every scheduled reading.
Convergence is equivalent to all scheduled readings differing from
the observed baseline by at most 4ε. The error tolerance is one eighth
of the exact detector margin. Both margins are existential, and there
is no prescribed time to start measuring. The result does not require
access to OmpR-P if a different species can be resolved individually.

## Reduction of the remaining cases to [451](451_harmonics.md)

On a minimal failure set take any complete trajectory. Call a signal
regular here if bounded with derivative in the complex linear span of
the eight species and 1. By the balances z and t are regular, and
[regularity of c and h suffices](lean/NetSlowCoreBoundarySpace.lean)
for regularity of all, hence stationarity by [451](451_harmonics.md).
Recurrence then makes the minimal set a singleton, contradicting
variation of c.

If p or r is constant it is positive, since otherwise c vanishes at
its maximum and so throughout. Then c' is affine in the species, so c,
p and r are regular, and c' itself is regular. If r is constant then
r'=0. If p is constant, bp r'=Ft'+Ic', also regular. Hence the r+c
balance makes h regular ([reactant](lean/NetSlowCoreBoundaryReactantFlat.lean)).

For constant a write L=ka, H=N+O. The a+h equation gives h'=Bz−Aa−m(a+h).
Thus h and h' are regular, as are y, t' and z'−y' by cancellation of
the common Jc input. Differentiate Bz−Ly+Hh=(A+m)a.
If B≠L this gives regularity of z'. When B=L substitution gives a
constant (H−C)z+Dt+Oh. Its derivative gives regularity of z' unless
H=C. In that case substitute into Dt'+Oh'=0 and differentiate to get

    (DC+OB)z'=D(D+F+m)t'+Omh'.

The coefficient is strictly positive. In all cases the z equation
now makes c regular. See [identities](lean/NetSlowCoreBoundaryAdpFirst.lean)
and [closure](lean/NetSlowCoreBoundaryAdpFlat.lean).
