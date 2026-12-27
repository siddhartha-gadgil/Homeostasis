# 358. Weak transfer association at every growth rate

[Global theorem and independence](lean/NetAllCaptureGlobal.lean).
Fix the regulator total R>0 and arbitrary positive rates A,B,C,D,F,U,J,k,N,O.
Write b for transfer association (paper k₆, Lean index 5).
There is an explicit positive cutoff σ independent of b, E and m such that
bE < σ gives global asymptotic stability for every m≥0, with uniform attraction
of compact sets at fixed parameters. Use all nonnegative starts at positive
growth. At zero growth assume R>Y and use the prescribed class excluding the
absorbing state.

This removes the synthesis bound of [357](357_weak_capture.md) at the cost of
a smaller cutoff. The rate bE bounds the association hazard per free acceptor.
There is no condition on bR. Even an arbitrarily large pool of EnvZ can be
covered at sufficiently slow binding, independently of turnover by growth.
The informal slow transfer theorem 123 gives broader kinetic uniformity for
convergence with small b(E+R)J/(U+J). This proof gives explicit constants
and Lean-certified stability. The bound may be conservative and depends on R.

## Constants

Use Λ=Λ(R) from the cut projection and ρ from 357. Define fresh weights

    d=2/A, g=(1+Bd)/C, t=(1+Dg)/F, V=t+g, w=V+d,
    f=[1+(2N+O)w+N]/O, L=w+f+1, l=V+L+1.

Put

    Q=(B+C+1)(A+1+kR), q=min(1,J,kBRρ/Q),
    H=(1+N/O)Rk(2f+1), T=min(ρ,q/(l+H)),
    σ=min(Λ,T/(1+kR/Λ)).

These numerical comparisons use fixed time and concentration units.
[Positivity](lean/NetAllCaptureRadius.lean) and invariance under changes
in b are proved directly.

## Proof

If kE<Λ, then bE<Λ too, and bp+ka≤max(b,k)E suffices by the cut
projection with free output ≤R. Otherwise R/E≤kR/Λ, so b(R+E)<T.
For mE<Rρ apply 357. [It remains](lean/NetAllCaptureScale.lean) to treat
mE≥Rρ, hence m>0.

On every compact invariant core and at equilibrium,
[ka+m≥q](lean/NetAllCaptureSupply.lean). For m≥1 this is immediate.
For m≤1 take minima of z and a in turn. The equations give
(B+C+1) min z ≥ mE and (A+1+kR) min a ≥ B min z.
At equilibrium Jc*≤bER, Oh*≤Jc*, and
(ka*+m)y*=Jc*+Nh*. Thus [k y*(2f+1)≤1](lean/NetAllCaptureOutput.lean)
since HbE<q.

Maximize the weighted sum of absolute deviations from equilibrium in
(a,z,ATP-bound sensor,c,y,h) with weights (w,V,t,l,L,f) on the core.
[Freeze the signs](lean/NetAllCapture.lean) at a maximizer. The supporting
linear function also has a maximum and has derivative zero on a complete path.
Use [the exact splittings](lean/NetAllCaptureRows.lean)

    Δ(ay)=y*Δa+aΔy,   Δ(pr)=rΔp+p*Δr.

Write M for the unweighted sum of the six absolute deviations. The two
conservation laws give |Δp|,|Δr|≤M. In the [signed derivative](lean/NetAllCaptureColumns.lean)
the transfer binding term costs at most lb(R+E)M. The six remaining column
coefficients on the absolute deviations are bounded above by

    −2+ky*(2f+1), −1, −1, −J, −(ka+m), −1.

All are ≤−q. Therefore 0≤[lb(R+E)−q]M, forcing M=0.
[Every core collapses](lean/NetAllCaptureTest.lean) and the existing
compact core theorem supplies global stability.

Ten modules replayed with warnings treated as errors. All eighteen
printed axiom checks use only propext, Classical.choice and Quot.sound.
