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
