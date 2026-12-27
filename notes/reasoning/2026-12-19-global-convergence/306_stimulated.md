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

Apply ScaledShare.sucrose and scaled_endpoints from [222](222_scaled.md)
at S=E. The numerical gain and the simple growth condition are already
available there. The advance is retaining the time T in the same
inequality as the dilution cost.

**Separation.** ResidenceRapid.rapid_example gives a constructed positive
equilibrium at m=E=1, R=35, f=9/35, N=1, O=19.25. The first joint test
holds for c=2 despite d=10 > N+0.4K=9.1. Even with the true free pool,
m(y+E)=9.8 exceeds N+(2.4−α)K. In 222 the scale S must equal 1 and
G≥α, G+L≤2.4. Thus every allowed L fails the chemical exit comparison
(ResidenceRapid.outside_scaled). The example also misses the combined
test of 305, has turnover above N+2K and 16h greater than free ADP-bound
EnvZ. These are comparisons with specific sufficient tests.

Lean files in lean/ are ResidenceMargin, ResidenceAllowance,
ResidenceGrowth and ResidenceRapid. The last two contain stimulated,
stimulated_exit, rapid_example and outside_scaled. All are in
check_chemical.sh --center.

**High occupancy check.** The first separation example still satisfies
[225](225_sparse.md). For a second test, keep m,E,R,f,N as above and
take O=19.98, h=0.55, a=0.41, z=0.01, y=8.45. The exact rates and
steady balances are in [ResidenceCrowded](lean/ResidenceCrowded.lean).
Now h>a+z, so the conditional fraction h/(a+h+z) exceeds one half,
excluding 225. At the same time m(y+E)=9.45 still exceeds
N+(2.4−α)K, and the joint test succeeds at c=2. The two examples are
mathematical witnesses, with no claim about actual EnvZ occupancy.
