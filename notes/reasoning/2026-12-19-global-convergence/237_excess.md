# 237. Supply at every relative abundance and phosphorylation fraction

Use positive totals, kinetics and growth m. At the positive steady state
let P=y+h, S=z+t, f=CF/(C+D+F+m), and B₀=fE−mP.

**Theorem.** The equilibrium is globally asymptotically stable with
compact-uniform attraction from all nonnegative initial data if

    23 B₀ ≤ 2mP,     80 B₀ ≤ 3m(R−P).

Equivalently the first inequality is 92 fE≤100 mP.
For P≤0.30R the second follows from the first. In particular
the measured fraction range needs no lower bound on R/E. The
criterion asks whether the excess of the steady supply bound over
replacement of growth losses is small relative to both regulator
pools. This excess includes supply unused because sensor lies
outside S, as well as catalytic removal and dilution of donor.
The comparisons remain hypotheses. At high phosphorylation the
second condition becomes increasingly stringent.

## Retain free regulator as a single input

Use the filter, speed bound and peak equations of [236](236_lag.md).
At equilibrium m(P+c)≤fE, so mc≤B₀ and 77B₀≤3mr, since R−P=r+c.
The core load estimate gives m(r−r(t))≤B₀. Hence r(t)≥0.8r.

Take w=(f+O)/m. Since mwh≤B₀, with σ=0.08E/h we have

    Ew ≤ (3/77)/0.08 rσ ≤ 0.49 rσ.

In the five driven rows the fifth variable is Δ(P+c)=−Δr.
The ATP comparison of 235 therefore bounds |Δr|≤wH, exactly
as for |ΔP|. Use this directly in the transfer filter. Thus W
can be taken as EwH/r≤0.49σH. This removes E/r from the gain.
See free_input in [DrivenTransit](../../../LeanTheory/Design/EnvZDrivenTransit.lean),
joint_speed in [DrivenSpeed](../../../LeanTheory/Design/EnvZDrivenSpeed.lean)
and input_stock in [DrivenLag](../../../LeanTheory/Design/EnvZDrivenLag.lean).

Now the same elimination and return as 236 work with Y=100P/92.
In particular 9σYh=0.72EY, wh≤8P/92, S≥0.92E, giving the
strict inequality (9σY+Sw)h<PS.
See [joint_input, excess_global and thirty_global](../../../LeanTheory/Design/EnvZDrivenExcess.lean).

## Exact realization

For each E,R>0 and 0<P<R there exist positive rates at m=1
satisfying the criterion, with this exact equilibrium output.
Choose u>0 with 200u≤min(E,P,R−P,E(R−P)/P). Put

    (a,z,t,p,r,c,y,h)=(u,u,E−5u,u,R−P−u,u,P−u,u),
    F=(P+3u)/(E−5u),   A=2+F,    B=4+F,    C=(2E+P−7u)/u,
    D=I=N=O=1,    b=(P+3u)/(u(R−P−u)),    J=(P+u)/u,    k=3/(P−u).

These satisfy all balances, A>D+F and B₀=u(3E+4P)/(E−4u),
which gives both comparisons. Kinetics vary with the prescribed
pools. See [realize_output](../../../LeanTheory/Design/EnvZDrivenExcessFamily.lean).
