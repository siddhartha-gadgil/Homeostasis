# 193. Global stability when either protein is scarce

[EnvZFilterScarcity](../../../LeanTheory/Design/EnvZFilterScarcity.lean),
Critical.Filters.either_axis. With positive rates fixed except transfer
association b, there is a single ρ>0 such that min(E,R)<ρ gives global
asymptotic stability for **every** b,m,E,R>0. The larger total can grow
without bound. The result includes uniform attraction over compact sets of
nonnegative starts for each parameter choice. The cutoff depends on the
remaining rates including I,J. The analytical argument in 71 has more
rate uniformity. Here the proof is fully checked, avoids invariant measures
and also gives explicit sufficient tests. Small absolute abundance of
either protein excludes sustained oscillations even when its partner is
abundant. A ratio alone and the location of experimental parameters
relative to the cutoff are separate questions.

## Peak equations

Use the notation of 04. In
[EnvZFilterRows](../../../LeanTheory/Design/EnvZFilterRows.lean) maximize
absolute displacements from the positive equilibrium on a compact core.
Use X,Z,T,P,U,C₁,H for the peaks of a+h,z,t,p+c,y+h,c,h respectively.
The two complex equations give C₁≤max(P,U) and H≤max(X,U) because
the association terms copy the pool displacements with signs and the
remaining terms damp the complexes. At peaks of the other rows,

    (A+m)X ≤ BZ+AH
    (B+C+m)Z ≤ A(X+H)+DT+JC₁
    (D+F+m)T ≤ CZ
    mP ≤ FT+JC₁
    mU ≤ JC₁+OH.

Consequently m>max(B,2A+D+J−B−C,C−D−F,F+J,J+O) suffices
independently of both totals and both binding rates (rapid).

## All positive growth rates

Write Y=JC₁+OH, α=1+2A/O, gₜ=α/F, g_z=(Dgₜ+α)/C,
g_x=Bg_z/A+1/O, g_p=g_x+g_z+gₜ+1/J and g_a=g_x+1/O.
The first three inequalities and conservation yield
|Δp|≤g_p Y and |Δa|≤g_a Y. Take the filters of 192 with
u=Δ(y+h), v=−JΔc, w=OΔh, L=bp*+I+J+m and K=ka*+N+O+m.
Their gains before division by L,K are Jbp*, Oka* and satisfy
the quarter bounds by AM–GM. Their errors after division are
bounded by JbRg_p Y/L and OkRg_a Y/K. Thus
[EnvZFilterGain](../../../LeanTheory/Design/EnvZFilterGain.lean),
filter_global proves stability if

    4R(Jb g_p/L+Ok g_a/K) < 1.

Vanishing of U,C₁,H forces all other displacements to vanish.

For m≤M the equilibrium equations imply E≤D₀(p*+R) with

    D₀=1+(1+(1+B/A)(D+F+M)/C)(M+J)/F.

Indeed Ft*=mp*+(m+J)c*, Cz*=(D+F+m)t*, Aa*≤Bz* and c*+h*≤R.
For any P₀>0 with D₀(P₀+R)≤E one therefore has p*≥P₀.
The direct test 4R(Jg_p/P₀+kg_a)<1 suffices (regulator_test).
Take M equal to the rapid cutoff and P₀ equal to a positive sensor
floor divided by 2D₀. For R smaller than P₀ and the direct test
cutoff, this covers all sensor levels above the floor uniformly in
growth and transfer association (regulator_floor). Use the sensor
cutoff in 191 as that floor to conclude.

## Concentration units and uniformity in removal association

[EnvZFilterScaling](../../../LeanTheory/Design/EnvZFilterScaling.lean)
proves scaled_axes. For fixed positive first-order rates one threshold
ρ>0 works whenever k min(E,R)<ρ, simultaneously for all b,k,m,E,R>0.
Multiply the concentrations and both totals by k and use association
rates b/k and 1. The scaled field is k times the original field.
Uniform attraction on the scaled image of a compact core forces it to
contain only the scaled equilibrium, by starting a complete path at
time −T and evaluating it at time zero. This also covers slow removal
association at fixed totals. The cutoff is qualitative.
