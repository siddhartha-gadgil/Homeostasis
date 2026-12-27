# Kernel verification of the four sign tests

[GrowthForm](../../../LeanTheory/Design/EnvZGrowthForm.lean) encodes the
[endpoint polynomials](08_corners.md) as expression trees. `corners_of_form`
proves their interpretation by reduction to the actual coefficient formulas.
The variables, in order, are $A,B,C,D,F,G,H,I,J,L,M,N,O,m$.

## Packing proof

Every monomial has degree 15 and each rate degree is at most 5. Thus
$\sum_{i=0}^{12}d_i6^i$ identifies a monomial uniquely, since the last
exponent equals $15-\sum_{i=0}^{12}d_i$. This is `corner_injective`.
The expression majorant is smaller than $2^{47}$, bounding the absolute
value of each coefficient even before cancellation. In each section, add
$2^{47}$ per 48-bit digit. A single bitwise AND checks whether every high
bit is set. This is sound because no biased digit spills into its neighbor.

The proof of `corners_of_sections` needs coverage of the support only.
A zero-growth evaluation with all rates equal to one is strictly positive
in each case, proved by `corner_witness`. Consequently at least one term
survives when growth vanishes. Nonnegative coefficients then imply strict
positivity throughout the full parameter domain, including zero growth.

## Coverage

The initial section of length $6^r$ is obtained by setting variables $r$
through $12$ to zero, the growth variable to one, and each remaining
variable $i$ to $2^{48\cdot 6^i}$. The theorem `Ex.prefix_eval` proves
that this evaluates precisely the packed section. These substitutions
select coefficients. They impose no rate restrictions on the final theorem.

| Lean theorem | Slots below | Nonzero terms per polynomial (external count) |
|---|---:|---:|
| `corner_prefix` in the library | $6^8$ | 55,966 |
| [`corner_prefix_nine`](lean/Prefix.lean) | $6^9$ | 214,763 |

The sections are nested. The larger check, including both endpoint choices,
ran in 35.03 seconds at 9,897,336 KiB peak RSS on the development host:

```sh
lake build LeanTheory.Design.EnvZGrowthForm
lake env lean notes/reasoning/2026-12-19-growth-stability/lean/Prefix.lean
```


## Fixing removal exponents

[KronSlice](../../../LeanTheory/Certificates/KronSlice.lean) proves that
scaling a variable by an indeterminate and extracting its degree selects
exactly the corresponding terms. Iterating the procedure leaves the first
nine variables free for the packed check.
[GrowthSlice](../../../LeanTheory/Design/EnvZGrowthSlice.lean) instantiates
this for $L,M,N,O$ with respective exponents $l,u,n,o$.

Before building the expression tree, cancel the two removal terms in
the upper endpoints. The identities `linear_cancel` and `constant_cancel`
justify this in the comparison with the actual characteristic polynomial.
Every resulting term satisfies

$$l+n+u\le5,\qquad l+n+o\le5.$$

Indeed both sums are bounded by computing degree boxes on the tree.
This leaves $\sum_{s=0}^5(s+1)(6-s)^2=196$ candidate blocks, including
the initial section. Each block checks four endpoint choices.

The four standalone checks
[LinearL](lean/LinearL.lean), [LinearM](lean/LinearM.lean),
[LinearN](lean/LinearN.lean) and [LinearO](lean/LinearO.lean) cover degree
one in the four removal variables combined. Each passed. Together with
the prefix they account for 1,024,045 nonzero terms per lower-linear
polynomial and 1,024,327 per upper-linear polynomial (external counts).
The theorem `corners_after_linear` reduces the remaining obligation to
the 191 tuples of higher degree within the two bounds.

## Reproducing the complete check

From the repository root on Linux run

```sh
python3 notes/reasoning/2026-12-19-growth-stability/computations/verify_blocks.py --jobs 1
```

The [driver](computations/verify_blocks.py) writes the generated Lean
sources, modules and logs to a build-specific subdirectory of
`.lake/growth-blocks`. It uses one Lean thread per worker. Allow tens
of GiB per worker. The run can take hours. Rerunning reuses the verified
modules with matching sources. For a fresh check use a clean checkout.
The large check is separate from the routine library build.

The generated `EnvZVerified.lean` imports the modules, enumerates all
admissible tuples in Lean and applies [the local stability proof](lean/Conclude.lean.in).
Its targets are `balanced_hurwitz`, `balanced_growing_local` and
`balanced_closed_local`. Only successful compilation of that final module and
its axiom check establish the full theorem.

## Completed verification

On 27 December 2026 the Lean 4.36.0 run completed all 196 modules and
compiled the combined proof at
[12dff31](https://github.com/siddhartha-gadgil/Homeostasis/tree/12dff3144b3e4264bde866b721880ecf12ac4a0b).
The build key was `78a4d4b8b4a1e13db825`. All three axiom reports listed
only `propext`, `Classical.choice` and `Quot.sound`. The external
coefficient enumeration is unnecessary for this proof. To reproduce the
completed check use that revision and the command above with
`--max-gib 38` (the final run used three workers).

For arbitrary positive reaction rates and nonnegative growth, the
six-dimensional block at every positive equilibrium is Hurwitz.
Positive growth gives local exponential decay in the full state space.
At zero growth both conserved totals must agree with the equilibrium.
These estimates control small perturbations. They leave open whether
every admissible trajectory converges for arbitrary positive rates.
