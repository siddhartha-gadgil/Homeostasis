# 229. All competition ratios at slow chemical exit

Use the notation and positive kinetics, totals and growth of
[228](228_energy.md). In equilibrium concentrations let P=y+h.

**Theorem.** The equilibrium is globally asymptotically stable, with
compact-uniform attraction from all nonnegative starts, if

    P≥7E,    r≥2R/3,    16h≤a,    K≤3.4m.

In particular R≥30E and P≤0.30R imply the free regulator comparison.
See slow_exit and thirty in [EnvZEnergyBranch](../../../LeanTheory/Design/EnvZEnergyBranch.lean).
No comparison of nucleotide competition or phosphorylation, transfer
or release rates is imposed. The measured pool enters as an absolute
amount relative to EnvZ. This case concerns slow chemical exit and
low occupancy. It would be unsuitable for rapid turnover, which 228
covers under a separate competition hypothesis. The inequalities
are model hypotheses with no joint experimental calibration.

## Proof

Use stars for equilibrium concentrations. If Aα≥5m use averaged in
228. The estimate pool_flux there needs only P*≥7E as
17h*≤E gives P*+E+4.4h*≤1.2y*. Otherwise D*≤5E by the
phosphate balance, whereas D*≥P*−αE−h*. Thus α≥1.8.
See competition_floor.

For any c with O+Aα≤mc the driven comparison from [210](210_capture.md)
bounds the first five absolute peaks by cH, where H=max|Δh|.
In particular |Δ(a+h)|≤2cH/α and |Δ(y+h)|≤cH.
At a peak of |Δh| expand the association term with instantaneous a
and equilibrium y*. The exact equation there is

    (K+m+k(y*+a)) Δh = k [y* Δ(a+h) + a Δ(y+h)].

Consequently k(2c y*/α + cE)<K+m forces H=0, hence equilibrium
throughout the core. See return_bound. Take c=8.4. Then 2c/α≤10,
6E≤y* and 16ky*≤K+m from the complex balance. This proves the
strict comparison.

## Example

[EnvZEnergyFamily](../../../LeanTheory/Design/EnvZEnergyFamily.lean)
checks loaded_global for every R≥35 at E=m=1, K=2,
P=9.45, a=0.82 and h=0.05. The transfer association rate is
95.2/(R−9.46) and all other rates are fixed. Thus the example varies
a rate together with abundance. It has α>10, Aα<1, kR>0.6.
At R=35 the fraction is 27 percent and the competition test of 228
fails. The family is constructed for proof comparison.
