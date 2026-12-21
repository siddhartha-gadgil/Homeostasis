# 210. Two consecutive binding steps suffice at arbitrary protein totals

For positive rates, m>0 and arbitrary E,R>0 suppose

    k B (5R+E) ≤ m².

Then the unique positive equilibrium is globally asymptotically stable
for all nonnegative starts, with uniform attraction on compact sets.
See [capture_global](../../../LeanTheory/Design/EnvZDrivenCapture.lean).
Here B is ADP capture at free EnvZ and k is association of free OmpR-P
with ADP-bound EnvZ. Both binding events are needed to populate the
removal complex. The sufficient comparison permits one rate to become
arbitrarily large when the other decreases appropriately. No rate
of the transfer branch, ADP release or chemical exit from the removal
complex enters. In particular no phosphorylation measurement is needed.
The criterion is a model result, without a claim of joint calibration
or of a uniform relaxation time as the kinetics vary.

## Five variables driven by the removal complex

On a compact core of the prescribed totals take differences Δ from
equilibrium, X=Δ(a+h), H=Δh, v=Δ(y+h), d=v+Δc, T=Δt. Set
q=CF/(D+F), α=q/B. Use the normalized coordinates of
[168](168_single_input.md) given directly by

    wₜ=Δ(p+c)+v,   w_z=wₜ+F T/(D+F),   w_a=w_z−αX.

Write s=∂+m, g=b r at the current state and j=b p*.
The identities in [EnvZDrivenRows](../../../LeanTheory/Design/EnvZDrivenRows.lean)
give

    s w_a = A(w_z−w_a)−(O+Aα)H,
    s w_z = B(w_a−w_z)+CD/(D+F)(wₜ−w_z)+q(v−w_z)−OH,
    s wₜ = (D+F)(w_z−wₜ)−OH,
    s v = J(d−v)−OH,
    s d = g(wₜ−d)−jd+I(v−d)−OH,
    s H = k y(X−H)+k a*(v−H)−(N+O)H.

Let H₀=max|H|. The first five absolute maxima are at most
(a₁,z₁,t₁,v₁,d₁) times H₀ if substituting these constants and H=−1
makes each of the first five right sides at most m times the respective
constant, with t₁≤d₁ and omitting −jd₁. Indeed at a positive largest
excess orient the active variable positively. All differences in its
row are bounded above by the comparison differences times H₀.
The actual loss −jd at an active d peak is nonpositive after orientation.
The strictly positive additional dilution loss contradicts stationarity.
See [comparison and close](../../../LeanTheory/Design/EnvZDrivenGlobal.lean)
for the precise linear tests and the general sufficient return inequality

    k[R max(0,(z₁+a₁)/α−1)+a*(v₁−1)] < N+O+m.

## Eliminating the other nine rates

Take c₀=(q+O)/m. The constants (c₀+α,c₀,c₀,c₀,c₀) work.
Thus for X₀=max|X|, T₀=max|T|, P₀=max|Δ(p+c)| we have

    α(X₀−H₀)≤2c₀H₀,    P₀≤2c₀H₀,    max|v|≤c₀H₀.

For small q the first bound loses precision. Use Δz=−X−T−Δ(p+c).
At separate peaks the X and T equations give

    (A+B+m)X₀ ≤ AH₀+B(T₀+P₀),    T₀ ≤ X₀+P₀.

Hence m(X₀−H₀)≤2BP₀. For q≤m apply this bound. For q≥m
use the α bound and m(q+O)≤q(m+O). In both cases

    m²(X₀−H₀) ≤ 4B(O+m)H₀.

See [flat, stock_direct and stock_uniform](../../../LeanTheory/Design/EnvZDrivenStock.lean).
At equilibrium ma*≤Bz* and qz*≤(F+m)t*=Oh*+m(y*+h*+t*+p*+c*).
Using h*≤R and z*≤E gives ma*(q+O)≤B(R+E)(O+m) as proved by
equilibrium_cost. If H₀>0, orient the H peak positively and multiply
its balance by m². Then

    (N+O+m)m² H₀ ≤ k B (5R+E)(O+m) H₀.

This contradicts N>0 under the hypothesis. All five other peaks
vanish too. Recover equilibrium by conservation, then apply
global_of_attractor.

## An entire family in the measured range

Take E=m=1, R=35, C=116, D=I=1, F=376/15, J=14 and

    B≤1/100, b≥160/11, k B≤1/176, OB≤1/100.

Then 7≤y*+h*≤8.1. Indeed 14c*=y*+h*+Oh*, Ft*=15c*+p*,
z*=7t*/30 and bp*r*=16c*. These imply the upper bound by
the sensor total. Below 7 one would have r*≥27, a*+h*≤z*/100
and Oh*≤z*/100. Substitution contradicts the sensor total.
If also A≤1 then Bz*=(A+1)a*+h* implies the γ of [209](209_complex.md)
satisfies γ≥10B/21. Thus γα>40 where the older test needed γα≤1.
See [capture_family](../../../LeanTheory/Design/EnvZDrivenFamily.lean).
The family allows transfer association and removal dissociation to
grow without bound even at fixed B. It permits k to diverge as B
goes to zero through positive values.
