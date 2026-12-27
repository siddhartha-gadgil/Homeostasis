# 327. Global stability from ATP capture and removal catalysis alone

For positive rates, positive growth m and arbitrary positive totals, assume

    2C ≤ m,   2O ≤ m.

Then the equilibrium is globally asymptotically stable from all nonnegative
starts, with uniform attraction on compact sets at fixed parameters.
The two rates are ATP capture by free EnvZ and catalytic phosphate removal
in the removal complex. In particular both ADP exchange rates, transfer
kinetics and autophosphorylation can all be arbitrarily fast. This differs
from [157](157_two_rates.md), which bounds autophosphorylation instead
of ATP capture. The comparison describes slow capture and removal relative
to growth. It supplies no evidence for such rates in stimulated cells.

## The additional peak estimate

Use the coordinates of [323](323_reaction_radii.md), X = Δ(a+h), and
write w₄=M, w₆=L, w₁=Z. Take s to be the largest absolute stock or
scaled pair difference on a compact core. As before, at s>0 all pair
inequalities are strict. Put H = Δh = u₅−u₆ and V = u₄−u₆. Then

    H' = ka(V−H) + ky*(X−H) − (N+O+m)H.

Here a is current ADP-bound EnvZ, y* equilibrium free OmpR-P and N is
removal complex dissociation. If g≥1 and kE(M+L−g) ≤ (N+O+m)g,
then |H|≤gs. Indeed at a signed maximum exceeding gs the signed derivative
is negative since |V|≤(M+L)s, |X|≤s and 0≤a≤E. At a stock peak use

    (m+A+B)X = B(u₄−u₁)+AH.

Thus B(M+Z−1)+A(g−1) ≤ m excludes the peak by strictness of the
pair bound. For the stated theorem set all six radii to 1/2 except
w₁=Z=(3C+D)/(2(C+D+m))≤1/2 and w₅=3/2. The kinase condition
holds since CF/(C+D+F+m)≤C. Take g=1.

More generally with the serial P and Q of RadiiGlobal, set M=P/m and
L=Q/m. At g=1 it suffices that kE(P+Q−m) ≤ m(N+O+m) and
B(M+Z−1) ≤ m. In particular P+Q≤m and 2BP≤m² suffice independently
of A and of both totals since Z≤M+1.

Lean proofs in GlobalEnvZ.Width.Radii are Frame.complex_bound in
[RadiiComplex](lean/RadiiComplex.lean), Frame.feedback and release in
[RadiiRelease](lean/RadiiRelease.lean), and capture and free_release in
[RadiiCapture](lean/RadiiCapture.lean).

## Unrestricted removal catalysis

With the same capture bound 2C≤m one can replace 2O≤m by
2kHE≤m², where H here denotes the serial rate GJ/(G+J+m)
in 326. Indeed my* < HE by serial_flux, so ky* < m/2 and
Oh* < ka*y* < m(a*+h*)/2. By the guard of 326 we may reduce
w₅ to 1/2 + min(1,m/(2O)) while retaining the strict pair
inequalities. The separate complex peak proof is unchanged.
This permits unlimited R even for very fast catalysis, since the
amount available for binding is limited by phosphate supply.
See Frame.feedback_at, capture_at and capture_association.
