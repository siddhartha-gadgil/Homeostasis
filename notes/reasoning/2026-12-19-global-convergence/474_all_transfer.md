# 474. Global convergence with no lower bound on transfer binding

**Theorem** ([transfer_free](lean/NetSlowCoreBoundaryWindowLooseGlobal.lean)).
Retain the first-order rate inequalities from [473](473_free_removal.md).
Assume

    R ≥ Y + 63E,      KE ≤ q.

For every positive transfer association constant b and every dilution
rate m ≥ 0 the positive equilibrium is globally asymptotically stable,
with compact uniform attraction at fixed parameters. As before, all
nonnegative starts qualify at positive growth. Take the prescribed
totals and exclude the absorbing corner at zero growth.

At fixed sensor and regulator totals the test allows transfer binding
to become arbitrarily slow. Thus even severe slowing of the encounter
between EnvZ-P and unphosphorylated OmpR is compatible with eventual
adaptation in this regime. Both protein binding steps can be slow.
The condition concerns a large regulator reserve and places an upper
bound on removal association times sensor total. It does not imply
a short response time or assert that these scales are measured in vivo.

## Correcting the donor coordinates

Use V,X,G,U,Z,T and H from 473, all deviations from equilibrium.
Write g = br*, where stars denote equilibrium, and let M be the
maximum of the six absolute deviations divided by these weights.

    g ≥ 3q/2       (11,12,100,108,26,13)
    g ≤ 3q/2       (23,21,100,108,28, 2)

Assume M > 0 on a compact invariant core. The [equilibrium reserve](lean/NetSlowCoreBoundaryWindowLooseData.lean)
gives r* ≥ 60E, so bp ≤ g/60. The removal complex equation gives
[|H| ≤ 7M](lean/NetSlowCoreBoundaryWindowLooseSize.lean) using
|Δy| ≤ 129M, Ky* ≤ q/5 and KE ≤ q.

Use the same balanced observable L as in 473. Its coefficients satisfy
δ ≤ 21/20 and j ≤ i. The contribution iX + jΔc = (i−j)X + jV costs
at most max(|X|,|V|). Since the larger of the first two weights plus
the last is 25, [|ΔL+G| ≤ 34M](lean/NetSlowCoreBoundaryWindowLooseDistance.lean).
At an extremum of L the balance gives |G| ≤ 28M. Consequently
[|G| ≤ 96M](lean/NetSlowCoreBoundaryWindowLooseBalance.lean) everywhere,
and |U| ≤ 103M. The Z row uses H directly and excludes Z as a
[maximizing coordinate](lean/NetSlowCoreBoundaryWindowLoosePeak.lean).
In the [faster case](lean/NetSlowCoreBoundaryWindowLooseQuick.lean)
the first, second and sixth scalar tests close the proof.

In the slower case, at a peak of |Δc| the transfer equation gives

    J |Δc| ≤ g |V| + bp |G−V| ≤ 38 q M.

Thus [|Δc| < 2M](lean/NetSlowCoreBoundaryWindowLooseComplex.lean).
At a peak of |Δz|, use |Δa| ≤ 35M, |T| ≤ 2M and D ≤ 2q.
Then B |Δz| ≤ 77 q M. Hence [|Δz| < 4M and |T| < 2M](lean/NetSlowCoreBoundaryWindowLooseFree.lean).

The key step is to cancel the common forcing −FT of X and V.
Put Q = αZ − (1−τ)T, so |Q| ≤ 2.7M. With s denoting differentiation
plus dilution, [direct calculation](lean/NetSlowCoreBoundaryWindowLooseDrift.lean) gives

    s(X+Q) = J(V−X) − αA Δa,
    s(V+Q) = I(X−V) − g V + bp Δr − αA Δa.

Suppose |X| reaches 21M. Take a joint absolute maximum of the two
corrected coordinates and orient the deviations so its value is
positive. It is at least 18.3M. Since |V−X| < 2M, both X and V
are then at least 13.5M. Thus Δa = X−Δz−T−H > 0 and
−gV + bp Δr ≤ 0 using Δr = G−V. See the
[sign estimate](lean/NetSlowCoreBoundaryWindowLooseSign.lean).
Both possible active derivatives are strictly negative, contradicting
stationarity. Now |X| < 21M and |V| < 23M, which
[excludes the remaining maxima](lean/NetSlowCoreBoundaryWindowLooseSlow.lean).
