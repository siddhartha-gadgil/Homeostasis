# A predominantly free EnvZ pool

In the stimulated comparison range (R ≥ 35E, 0.24R ≤ P ≤ 0.30R),
assume z ≥ 0.99E and h ≤ 0.018a at the positive steady state.
Then the diluted model is globally asymptotically stable at all
positive rates satisfying those occupancy hypotheses. See
`Driven.supply_global` in `LeanTheory/Design/EnvZDrivenSupply.lean`.
These extra hypotheses are model conditions. The abundance and output
measurements alone do not establish them.

At a maximum of a+h the complex ceiling and free EnvZ supply limit
this stock to 1.2a*, independently of nucleotide ordering. The existing
modest flux, potential and twin estimates then give r ≥ 0.42r* on
every compact invariant core. For the common radius B of note 246,
the donor peak costs U*B. The stationary identity for free EnvZ and
the release estimate reduce its contribution to the ADP stock peak
to 0.022a*B, so the latter peak is at most 0.04a*B. Keeping these
costs separate in the output estimate (`supply_input`) closes the
comparison (`supply_return`) even when U*/a* is arbitrarily large.

`EnvZDrivenSupplyFamily.lean` verifies this last assertion with
E = m = 1, R = 35, P = 9.45, z = 0.99, U = 0.006, a = u,
h = 0.01u and 0 < u ≤ 0.001. The catalytic flux is 20 and
the load ratio is 29.456/(2.01u). This separates the result from
the donor comparison of note 246 and allows arbitrarily strong
competition. It does not imply that these occupancies occur in vivo.

## Stronger partition theorem

`supply_partition` replaces z ≥ 0.99E by 99U ≤ z. No lower bound
on the overall free fraction remains. If a ≥ 2(z+t), note 246 applies
directly because h+2U ≤ 0.03a. Otherwise the stock error 0.04aB
and the donor error UB sum to at most 0.10(z+t)B. This gives the
0.10 ATP coefficient in the generalized `supply_return`.

For A ≤ D+F, use the signed contrast bound of `supply_ceiling`
with E ≤ 1.02(z+t)+1.2a and B_rate z ≤ 1.018(A+m)a to retain the
1.2a stock ceiling. For A ≥ D+F only the weighted stock ceiling
is needed, since the wide output argument gives the regulator floor.
The earlier 99 percent free theorem is now a direct corollary.

## Kinetic sufficient condition

`supply_test` dispenses with individual sensor measurements. In the
same stimulated range r ≥ 0.67R and y ≤ 0.30R. Set
g(r) = Jbr/(br+I+J+m), increasing in r. Since (m+g(r))U = qₘz
and Qh = kay, sufficient conditions are 99qₘ ≤ m+g(0.67R)
and 0.30kR ≤ 0.018Q. These remain additional kinetic assumptions.
