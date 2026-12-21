# Two turnover conditions independent of dilution

Use the hypotheses of 176 but allow either the earlier kinetic test or
the following new test. All results through global asymptotic stability
and compact uniform attraction hold. The new test involves no explicit
growth comparison. As always the phosphorylation fraction must hold
at the growth rate under consideration.

Put $K=N+O$, $H_0=3kR/10$ with k the removal association constant,
and
$$
 ν=CFJ/((C+D+F)J+CF), \qquad
 U=(ν+H_0(O+ν)/K)/A + \max(0,(O+ν)/K-1).
$$
Either of these is sufficient.

1. $α≤6/5$ and $ν≤N+(6/5)K$.
2. $U≤6/5$, without any comparison involving B, the ADP capture rate.

Here $1/ν=(C+D+F)/(CF)+1/J$ adds the time to phosphorylation
(including ATP retries) to the catalytic transfer time in the ideal
limit of immediate OmpR binding. These are model comparisons. No
new empirical claims are made.

## Dilution-independent sensor gain

EnvZEdgeGain proves edge_column. Use the same variables as 175.
Write $s=m+iω$, $ω≥0$, $H=ky_*$, $a$ for the relative association
input, $u$ for the old input, $K w_h u=H w_a a$. For the resolvent
solution v with source $s w_h u$ at h, elimination gives
$(s+KD)v_h=s w_h u$ with $D=1-z$, $z=H/(H+Z)$ and Z in the sector.
Thus $|z|≤1$ and $|D|²≤Re D$. Since
$(m+K)|D|≤|m+KD|≤1.011|s+KD|$ by applying the sector bound to
$iω$ and $m+KD$, the h deviation $v_h-w_hu$ is bounded by
$1.011w_h |a|$ using $H w_a≤(m+K)w_h$.
The free ADP coordinate satisfies $(s+KD)v_a=s z w_a a$.
The other four coordinates have weighted maximum at most the ADP
coordinate by propagation outside h. At zero frequency and dilution
the old static estimate applies since $|u|≤|a|$. Negative frequencies
follow by conjugation. Thus all sensor, window and endpoint estimates
now use $1/y_*$ instead of $(1+δ)/y_*$, with the same constant.

## Joint width

Use $d=\max(0,(O+λ)/K-1)$. The upper coefficient of L is at most
$l_a+d$, the upper coefficient of M at most $1+l_a+d$.
Use width $(1+l_a+d)E$ throughout. Since $l_a≤α$ and $d≤λ/K$,
the earlier test still applies. For $l_a+d≤6/5$ use the Bernstein
certificate at interpolation parameter zero even at positive growth.

EnvZTurnover proves branch_budget, turnover_width and turnover_potential.
The free, ATP and exit rows with $l_p≥l_c$ give
$B(D+F)J l_a + ((C+D+F)J+CF)λ ≤ CFJ$.
Thus $λ≤ν$ and $ν l_a≤α(ν-λ)$. Under condition 1, $νd≤(6/5)λ$,
so the required width follows. Under condition 2 use the ADP row
$A l_a=λ+H(O+λ)/K$, $H≤H_0$. The potential exists by the earlier
argument for $α≤6/5$. Otherwise condition 2 implies $HO/K≤Aα$,
so potential_exists applies directly. The entire chain of theorems
from measured_test through measured_stable now accepts either the old
inequality or turnoverTest.

## Strict extension

EnvZTurnoverExample proves unbounded_competition. At E = 1, R = 30,
m = 1 and 20% phosphorylation, take the sensor ADP state and removal
complex both at u for 0 < u ≤ 1/1000. The rates in rareRates give a
positive steady state with K = 5, ν ≤ 9 and H₀ ≤ 10, so condition 2
holds. The ratio is at least 1/(50u). It can exceed any finite bound.
This is a mathematical example, without a claim of physiological calibration.
