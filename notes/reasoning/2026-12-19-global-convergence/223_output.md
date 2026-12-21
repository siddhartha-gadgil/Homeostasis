# 223. Stability from a comparison with the closed output

Keep the positive rates, totals, m≥0, positive equilibrium and admissible
starts of [222](222_scaled.md). Let P=y*+h*, s=Aα/(kβ) the undiluted
set point, α=CF/[B(D+F)], β=O/(N+O).

**Theorem.** Suppose R≥35E, P≤0.30R and s≤1.2P. Either row gives
global asymptotic stability and compact-uniform attraction.

| Phosphorylated pool | Competition |
|---|---|
| P≥7E | α≤1.6 |
| P≥8.4E | α≤2 |

No comparison of a reaction time with growth is required. The
concentrations depend on growth. See output_pools in
[EnvZOutputPools](../../../LeanTheory/Design/EnvZOutputPools.lean).

## A concentration-only version

Observe the target equilibrium and two closed model settings.

* Without regulator, starting ADP-free, an ADP-bound fraction at
  least 5/13 or 1/3 suffices for the first or second row respectively.
  Assume the target competition odds do not exceed those in this
  observation as in [220](220_windows.md).
* At a positive undiluted equilibrium let the total phosphorylated
  regulator concentration be at most 1.2P. Its set point must be at
  least the target set point. Indeed free OmpR-P there equals the
  undiluted set point by absolute concentration robustness. Its
  total phosphorylated pool bounds the free concentration from above.

Both transfer assumptions are automatic under identical kinetics.
The closed and growing totals need not coincide. The second reading
is a concentration comparison in common units, not a comparison of
fractions at different totals. See concentration_readings. These are
conditional model results. The model does not establish constancy of
kinetics across conditions or availability of either observation.
The argument requires a positive closed equilibrium for the second
reading. A stationary boundary point does not suffice.

## Proof

Use the notation and numerical bounds of 222. Write d=1−w.
The cycle identity gives 0≤d≤1 and l.a≤αd. At the ADP state

    A l.a = λ + ky* (O+λ)/K,      K=N+O.

Hence if Aα≤(1+B)ky* and B≥0 then (O+λ)/K≤(1+B)d.
In particular e=max(0,(O+λ)/K−1)≤Bd. The same transfer weight
now reduces both terms of z=(l.a+e)E/S. Therefore it suffices that
(α+B)E≤ZS, with Z=2 or 2.4, since z≤Z(1−w) implies
w/(2+w)≤(Z−z)/4. See output_excess, output_budget and output_global in
[EnvZOutputShare](../../../LeanTheory/Design/EnvZOutputShare.lean).
Since P≥7E and h*≤E, 1.2P≤1.4y*. Thus Aα=kβs≤1.4ky* and B=0.4
works. Apply output_scale with the corresponding scale S of 222.

## Strict example at the measured scales

At m=E=1, R=35 take

    rates=(1371,1467,2934.5,1,2932.5,2932.5/25.54,1,2930.5,4180/17,0.1,20.9),
    x*=(0.01,0.01,0.01,0.01,25.54,0.01,8.5,0.95).

Then P=0.27R, α≤2 and the positive closed equilibrium with a=0.0001
and r=1 at the same rates meets the output comparison, yet K=21m.
Even the general test of 222 at S=1 fails since α+(y*+1−N)/K>2.4.
See balances and separation in
[EnvZOutputExample](../../../LeanTheory/Design/EnvZOutputExample.lean).
The example establishes the kinetic version, without claiming an
ADP occupancy trace or a fit to cellular data.
