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
ran in 30.53 seconds at 9,990,824 KiB peak RSS on the development host:

```sh
lake build LeanTheory.Design.EnvZGrowthForm
lake env lean notes/reasoning/2026-12-19-growth-stability/lean/Prefix.lean
```

The remaining support consists of terms containing at least one of
$L,M,N,O$. For these sections we still need an efficient verified evaluation
of the coefficients in the outer variables. One approach is to keep the
inner variables packed and convolve truncated polynomials in the outer
variables. The full-support sign checks remain external.
