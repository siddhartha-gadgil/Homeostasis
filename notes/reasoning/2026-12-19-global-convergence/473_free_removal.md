# 473. Arbitrarily slow removal binding with a regulator reserve

**Theorem** ([removal_free](lean/NetSlowCoreBoundaryWindowExcessGlobal.lean)).
Let E be the positive sensor total, R the regulator total and Y the
undiluted free OmpR-P set point. Use the positive rates and order of
[472](472_fast_window.md). Suppose for some q > 0

    max(A,C,F,I) ≤ q,     2C ≤ D+F ≤ 3q,     N ≤ 40q,
    min(B,J,O) ≥ 20q,     R−Y ≥ 6E,          b(R−Y) ≥ 40q.

For every dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable with uniform attraction on compact sets of
admissible starts at fixed parameters. At positive dilution all
nonnegative starts qualify. At zero dilution take the prescribed
totals and exclude the absorbing corner.

This replaces both association comparisons in 472 by conditions on
available regulator above the set point. In particular for every pair
of positive association constants b,K it suffices that

    R ≥ Y + max(6E,40q/b).

As K decreases, Y = Aα/(Kβ) increases, so the required total also
increases. The theorem compares transfer binding with the regulator
reserve, as appropriate for capture of free unphosphorylated OmpR by
EnvZ-P. It allows bE and KE to approach zero together. It does not give
a uniform time to equilibrium or a joint experimental calibration.

## Keeping the free regulator available

Write V,X,G,U,Z,T for the deviations of

    −p, −p−c, r−p, r−p+h, a+h, t

in the notation of [471](471_donor_window.md). Use a compact invariant
core and include the equilibrium separately. At d=β, L=Y the reserve
estimate gives r ≥ R−Y−(1+α+β)E ≥ 5(R−Y)/8. Thus r ≥ 3E and br ≥ 25q.
At an EnvZ-P maximum, bpr ≤ Ft+Ic ≤ qE, so
[p ≤ E/20](lean/NetSlowCoreBoundaryWindowExcessSetup.lean).
At equilibrium Ky* ≤ q/5 follows from the flux estimates of 472.
For m ≤ q, 20z* ≤ 2a*+h* and sensor conservation then give
[a* ≥ 3E/4](lean/NetSlowCoreBoundaryWindowExcessSteady.lean).

Use weights (3,4,100,u,24,10) with u ≤ 110. At a positive
absolute weighted maximum the first, second, fifth and sixth
[rows point inward](lean/NetSlowCoreBoundaryWindowExcessOrdinary.lean)
by the six-coordinate comparison of 471 with br* and bp.
For KE ≥ q or m ≥ q take u = 99.45. The third row points inward.
In the fourth row use Ka and Ky* for m ≥ q. Otherwise use Ka* and
Ky, since d = 1/8 and L = E/5 give y ≤ 1.35E.
This [closes the strong case](lean/NetSlowCoreBoundaryWindowExcessStrong.lean).

## Replacing two derivative comparisons by a balance

For KE ≤ q use u = 110 and let M denote the maximum normalized
deviation. Write H = Δh. Then |Δy| = |X−U| ≤ 114M.
At a peak of |H|,

    (N+O+m+Ky*)H = Ky*Z + Ka Δy.

Hence [|H| ≤ 8M](lean/NetSlowCoreBoundaryWindowExcessHold.lean).
To bound G use the [balanced row from 254](254_balanced.md) at
positive growth, and the constrained integrator at zero growth.
In both cases the observable is, up to a constant,

    L = y+h+p+c − δh − i(p+c) + jc + gt − n(a+h)

with 0 ≤ δ ≤ 2, i,j,g in [0,1], and n in [0,1/20].
At any extremum of L it satisfies

    A₀ Δr − B₀ Δy + mG = 0,    A₀,B₀ ≥ 0,    A₀+B₀+m > 0.

See [positive growth](lean/NetSlowCoreBoundaryWindowExcessGrowing.lean)
and [zero growth](lean/NetSlowCoreBoundaryWindowExcessClosed.lean).
Thus (A₀+B₀+m)G = A₀V + B₀(X−H), giving |G| ≤ 12M there.
Everywhere [|ΔL+G| ≤ 39M](lean/NetSlowCoreBoundaryWindowExcessForm.lean).
Taking the largest |ΔL| gives |ΔL| ≤ 51M and then
[|G| ≤ 90M](lean/NetSlowCoreBoundaryWindowExcessRecovery.lean).
Since U = G+H, both remaining coordinates lie strictly inside their
bounds if M > 0. This [excludes every nontrivial core](lean/NetSlowCoreBoundaryWindowExcessWeak.lean).
