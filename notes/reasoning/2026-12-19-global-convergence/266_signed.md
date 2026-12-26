# Signed regulator feedback at a mixed peak

Use [247](247_mixed.md) notation with the balance of [254](254_balanced.md).
On compact complete cores let X,T,Y,V,C₀,H be the absolute deviation peaks
of ADP stock a+h, ATP-bound sensor, donor, output P, transfer complex and
removal complex. Put D₀=max(X,E(V+C₀)/r).

**Theorem.** For positive rates and growth, R≥35E, 0.24R≤P≤0.30R,
16h≤a and O≥15m,

    nEX ≤ (0.95na+14.55E)D₀.

In particular for n≥291,

    rX ≤ (0.95a+14.55E/n)(V+C₀).

No ordering of release, ATP production and transfer rates appears.
The result controls how much ADP stock can vary on a sustained motion
when equilibrium free ADP-bound EnvZ is scarce and competition is strong.
It concerns the complete core, without bounding arbitrary transients.
This is one direction of a feedback estimate. The converse bound
needed for unrestricted convergence remains open.

## Proof

Write Z for the mixed observable and L for the balanced observable.
Put K=θ(Y+jC₀)+(γ−l)T and J₀=(1−θ)Y+θjC₀+lT+δH. Then

    |ΔZ+nΔ(a+h)|≤K,   |ΔL−(1−s)ΔZ−ΔP|≤J₀.

At u maximizing |ΔZ| choose ε=±1 with εΔZ(u)=|ΔZ(u)|.
At a maximum of |ΔL| the output deviation is bounded by B=max(Y,C₀,H)
by the stationary balance. Compare εΔL(u) with this maximum and
cancel (1−s)|ΔZ(u)| to obtain

    ε[r−r(u)] ≤ B+C₀+2J₀.

The opposite direction is harmless. Indeed stationarity gives

    [w+n(A+m)]Δ(a+h)(u)=nAΔh(u)+θjb p(u)Δr(u).

Multiply by −ε, use θjbr≤w and p(u)≤E. For every x,

    r[w+n(A+m)](|ΔZ(x)|−K) ≤ n[rnAH+wE(B+C₀+2J₀)].

These estimates apply before imposing the numerical hypotheses.
By 259 and 263 Y≤2D₀, T,C₀≤3D₀, H≤0.4D₀.
Use jC₀≤0.75D₀ from 261 and lT≤0.75(1−θ)D₀ from
4lt≤(1−θ)(z+t) and the ATP comparison. Thus K≤5.75D₀ and
J₀≤2.75D₀+δH. By δE≤E+(E+0.30R)/15 and r≥0.70R−E,

    E(B+C₀+2J₀) ≤ 0.55rD₀.

Return to X using K again. Since wE≤[w+n(A+m)](a+h),

    nE(X−H) ≤ (0.585na+11.5E)D₀.

Apply 260's removal estimate with multiplier nE, using EV≤0.76RD₀,
to get the stated bound. For n≥291 the coefficient of D₀ is strictly
below nE since a<E, so D₀=E(V+C₀)/r.

See [EnvZDrivenSignedPeak.lean](../../../LeanTheory/Design/EnvZDrivenSignedPeak.lean).
