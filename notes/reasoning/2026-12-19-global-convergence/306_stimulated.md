# Catalytic exit can compensate for dilution in the stimulated range

Use the hypotheses and notation of [305](305_residence.md), narrowing the
pooled phosphorylation fraction to 0.24 ≤ f ≤ 0.30. Write d=m(fR+E)/E
and T=(C+D+F)/(CF)+1/J. The conclusion is ClassGlobal, including the
usual restriction at zero growth.

**Theorem.** It suffices that α ≤ 2 and 5d ≤ 7N+2O. More generally take
2 ≤ c ≤ 2.4 with α ≤ c. Either of the following suffices.

* d(1−cKT) ≤ N+(2.4−c)K
* 1 ≤ (2.4K+N)T

For c=2 the simple condition drops the helpful term 2dKT. The old d ≤ N
comparison allowed only noncatalytic exit to cover dilution. Now even for
arbitrarily small positive N, O ≥ 2.5d suffices. The comparison uses no
measurement of EnvZ occupancy or transfer kinetics. The abundance and
phosphorylation data motivate the range but do not establish the kinetic
hypotheses or jointly calibrate the model. At R=35E one can use O ≥ 28.75m.

**Proof.** In the notation of 305 let λ be the potential rate, w=λW,
a the ADP potential coefficient and z=a+max(0,(λ−N)/K). Time accounting
gives a+2w ≤ u(1−λT) for u ≥ c. For λ ≤ N use u=2.4.
Otherwise the target z+2w ≤ 2.4 follows with u=c from
λ(1−cKT) ≤ N+(2.4−c)K by λ ≤ d or the sign of the factor.
For the second test use u=2.4 and λT ≤ 1.
Applying share_of_width to z−0.4 gives transfer share ≤ (2.4−z)/4.

The centered gain argument of EnvZShareNumbers works with this new
share. For D₀=max(0,h/E−1/2) and normalized reciprocal bounds A,b
and norm bound L the gain before the 1.012 factor is at most
(1.7−1.2D₀)A+7.1b+(3.4+ρ)L. Set A=a₀+tD₀, L=n+tD₀.
The rational certificates (ρ,Y,a₀,b,n,t) for the three intervals
cut at 0.25 and 0.27 are in ResidenceStimulated.cover. They give
t(5.1+ρ) ≤ 1.2a₀ so the increase is absorbed, with strict gain
below one even after multiplying by 1.012. The existing endpoint
theorem now applies.

**Separation.** ResidenceRapid.rapid_example gives a constructed positive
equilibrium at m=E=1, R=35, f=9/35, N=1, O=22 with 5d=50 < 51.
It has α>1.99, misses the combined test of 305, d>N, turnover above
N+2K and 16h greater than free ADP-bound EnvZ. This checks specific
comparisons only.

Lean files in lean/ are ResidenceStimulated, ResidenceMargin,
ResidenceAllowance, ResidenceGrowth and ResidenceRapid. The last two
contain stimulated, stimulated_exit and rapid_example. All are in
check_chemical.sh --center.
