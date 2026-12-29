# 496. Global stability at low ATP capture for arbitrary other rates

**Theorem** ([slow_capture](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean)).
Fix any positive EnvZ and OmpR totals E,R and any positive values
of the ten rates other than ATP capture C. There exists C₀ > 0
such that for every 0 < C ≤ C₀ and every dilution m ≥ 0 the positive
equilibrium is globally asymptotically stable. Attraction is uniform
on compact sets of admissible starts at fixed parameters. At positive
growth allow all nonnegative starts. At zero growth fix the totals
and exclude the absorbing corner.

**Theorem** ([prescribed](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean)).
For any closed interval [y₀,y₁] inside (0,R), one positive cutoff
works for every target y in the interval if K is set to

    K = ACF(N+O)/(B(D+F)Oy).

Then the undiluted set point is exactly y. Stability holds for every
dilution under the same convention. More generally
[cutoff](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean) works for
all positive removal association rates K bounded above by a fixed
constant, provided Y ≤ Ymax < R for a fixed ceiling Ymax.

The previous ADP and catalytic comparisons have disappeared. This
covers arbitrary relative speeds of all remaining steps and any
abundance ratio. A slow ATP capture step restricts the phosphate
supply. Holding all other rates fixed sends the undiluted output to
zero. The second theorem separates that effect from stability by
slowing removal association as well. Neither a measured regime, a
uniform relaxation time nor preservation of the target under growth
is asserted. C₀ depends on the fixed parameters and the theorem
leaves larger ATP capture rates open.

## Proof

Write a,z,t,p,r,c,y,h for the eight concentrations in model order,
α = CF/(B(D+F)), β = O/(N+O), Y = αA/(Kβ). Work on a compact
invariant core. Stars denote equilibrium values and Δ denotes a
deviation from them. The [explicit criterion](lean/NetSlowCoreBoundaryWindowLowInputGlobal.lean)
uses three small positive numbers ε, η, U chosen before C.

### Absolute bounds

Choose ε ≤ 1 so (1+ε/9)Ymax+εE ≤ R. At a peak of t,
(D+F)t ≤ CE. Use the adjusted store with weight (1−ε/10)β.
At its minimum either it is at least E+R or y ≤ (1+ε/9)Y
and h ≤ εE/80. The latter follows from 800αA ≤ ε²O.
Let P = p+(1−w)c, w = εJ/(10(I+J)). With 100C ≤ ε(D+F)
the [store bound](lean/NetSlowCoreBoundaryWindowLowInputStock.lean)
is E+R−(1+ε/9)Y−max P−εE/8. At a minimum of r−p,
Oh ≤ Ft ≤ CE. Using 100C ≤ εO and α ≤ ε/100 gives

    r−p ≥ 0.8 εE − max P.

At a [peak of P](lean/NetSlowCoreBoundaryWindowLowInputPool.lean),

    wbpr + Jc/2 ≤ CE.

Thus c ≤ 2CE/J ≤ εE/50 and r ≥ εE/2 at this peak. Given U > 0,
4CE ≤ JU and 40C(I+J) ≤ ε²bJU give c,p ≤ U/2 there, so p ≤ U
everywhere. The [steady balances](lean/NetSlowCoreBoundaryWindowLowInputEquilibrium.lean)
give r* ≥ εE/2 and Ky* ≤ η(N+O). For the latter use
Bz* ≤ 2(A+m)a*, obtained using 2C ≤ B, and then
Ft* ≤ ηOa* using 2C max(A,F) ≤ ηBO. These estimates hold for
every m ≥ 0.

### Deviation bounds

Let M be the largest absolute deviation over all species and points
and H the maximum of |Δh|. Suppose M > 0. Choose η ≤ 0.01
with 1000ηKE ≤ N+O. Write T,P₁,C₁ for maxima of |Δt|,|Δp|,|Δc|.
Then (D+F)T ≤ CM. As in 495, combine the [two donor peaks](lean/NetSlowCoreBoundaryWindowLowInputDonor.lean):

    (I+J)C₁ ≤ br*P₁ + bUM,
    br*P₁ ≤ FT + IC₁ + bUM.

Taking C+2bU ≤ ηJ and (C+2bU)(I+J) ≤ ηb(εE/2)J
gives C₁,P₁ ≤ ηM. Also T ≤ ηM and FT ≤ ηOM by taking
C ≤ η min(D+F,O).

The [balanced observable](lean/NetSlowCoreBoundaryWindowLowInputRow.lean)
uses the closed constrained integrator at zero growth and the driven
balance identity at positive growth. With α ≤ η and C ≤ ηO its
removal coefficient d lies in [0,1+η] and its nucleotide coefficient
in [0,η]. Its deviation differs from −Δr−dΔh by at most 6ηM.
At an absolute peak its derivative vanishes, giving

    A₁ Δr − B₁ Δy + m(Δr−Δp) = 0,

where A₁,B₁ ≥ 0 and A₁+B₁+m > 0. Using regulator conservation,
each of Δr, −Δy, Δr−Δp is within H+2ηM of Δr+dΔh.
The [peak comparison](lean/NetSlowCoreBoundaryWindowLowInputWeight.lean)
therefore gives |Δr+dΔh| ≤ H+14ηM everywhere.

At an absolute peak of Δr−Δp, OΔh = FΔt + m(Δr−Δp).
The sign of the dilution term yields |Δr| ≤ H+18ηM throughout.
At a peak of |Δh| the deviation equation is

    (N+O+m+Ka)Δh = Ky*Δa − Ka(Δr+Δc).

Cancel KaH using the previous bound. The [result](lean/NetSlowCoreBoundaryWindowLowInputFree.lean)
is H ≤ M/20. A peak of Δa+Δh now gives |Δa| ≤ M/5.
Both conservation laws then bound every deviation by M/2, a
[contradiction](lean/NetSlowCoreBoundaryWindowLowInputRigid.lean).

Finally [choose ε,η,U](lean/NetSlowCoreBoundaryWindowLowInputChoice.lean)
in that order with strict slack in the two donor bounds at C = 0.
All remaining [inequalities](lean/NetSlowCoreBoundaryWindowLowInputLimit.lean)
hold for sufficiently small positive C by continuity. No stability
or positive equilibrium at C = 0 is used.
