# Global convergence in Fig. 2D, N-008 and N-009

**Partial result.** See the [proofs](04_execution_trace.md) for the boundary
classification and sufficient conditions. Global convergence throughout the
positive parameter domain remains open. I found no nonconvergent trajectory.

## Unresolved step

At positive dilution all omega limit sets are compact and interior in the
target class. At zero dilution this holds above the threshold for trajectories
other than the stationary boundary point. In these cases there is exactly one
positive equilibrium, locally exponentially stable by the
[earlier computer-assisted proof](../2026-12-19-growth-stability/05_final_manuscript.md).
An omega limit set meeting its basin consists of that equilibrium.
It remains to rule out a nonempty compact invariant set in the interior
disjoint from this basin. Local stability and persistence alone do not do this.

## Two exact limitations

### Varying the two free regulator coordinates

With fixed enzyme equilibrium values $G=bp_*$, $M=ka_*$ and varying
$H=br$, $L=ky$, the error equation is linear in the error with a matrix
affine in the point $(r,y)$ of the regulator triangle. At unit rates the
[quadratic certificate](computations/verify_unit.py) works for the region in
the proof. For general rates, [obstruction.py](computations/obstruction.py)
constructs positive equilibria where the matrix at $(r,y)=(I_R,0)$ has
negative fifth Hurwitz minor. This excludes a common positive quadratic form
nonincreasing on all vectors at all vertices. Even a matrix with spectrum in
the closed left half-plane would have nonnegative minor by a limiting shift.
The corner matrix is neither an equilibrium Jacobian nor a separately
realizable linear evolution of arbitrary error vectors.

### Degree-three polynomial search

Write $d=(δa,δz,δt,δc,δh,δr)$, with deviations relative to a positive
equilibrium on the fixed-total class. Let F be the exact polynomial field
in these coordinates and let $x_i$ range over the eight original concentrations
as affine functions of d. Consider the certificate

    −∇V(d) · F(d) = Σ_{i≤j} x_i x_j dᵀ Q_ij d,      Q_ij positive semidefinite,

where V is any polynomial of degree at most three. The linear part must vanish
since the right side vanishes to second order and the equilibrium Jacobian is
invertible. This family includes the version with single concentration weights
or constant weights, by multiplying by a conserved total divided by its value.

The following two parameter points admit **no such identity with a nonzero
right side**. Use the same concentrations and five rates in each case, with
$m=0$ or $m=1/10000$.

    (a,z,t,p,r,c,y,h) = (0.1,0.01,0.1,0.1,100,0.01,100,100)
    (A,D,I,N,O) = (0.1,0.01,100,0.1,0.01)
    J = ((O+m)h+my)/c,      F_rate = ((J+m)c+mp)/t,
    B = ((A+m)a+mh)/z,      C = (D+F_rate+m)t/z,
    b = (I+J+m)c/(pr),      k = (N+O+m)h/(ay).

Here F_rate denotes the phosphorylation rate called F in the proof.
The balances give the stated equilibrium with totals obtained by summation.

**Proof of obstruction.** The rational vectors in
[witness0.txt](computations/witness0.txt) and
[witness2.txt](computations/witness2.txt) define linear functionals on
monomials of degrees 2 through 4 in descending lexicographic order.
[verify_dual.py](computations/verify_dual.py) checks that each annihilates
all 77 derivatives of degree-two and degree-three monomials along its field.
For positive dilution, applying the functional entrywise to each matrix
$x_i x_j dd^T$ gives a positive definite matrix by exact leading minors.
The trace pairing with any nonzero positive semidefinite coefficient matrix
is strictly positive, a contradiction.

For zero dilution evaluate the proposed identity at the boundary equilibrium
where $d=-e$ with $e=(a_*,z_*,t_*,c_*,h_*,r_*)$. For each weight involving
only p and y the corresponding form must vanish there, so its matrix kills e.
Such a form is a positive semidefinite form in the five coordinates
$d_i-e_i d_6/e_6$ for $1≤i≤5$. For those three weights the verifier uses
these five coordinates. The identical trace argument applies.

Neither functional can be the moments of a probability measure. On the
basis of six linear monomials followed by degree-two monomials in descending
lexicographic order, the moment matrix has a negative leading minor of order
9 at zero dilution and 17 at positive dilution. This is checked exactly.
Actual measures would be nonnegative on squares. Thus neither witness can
represent an invariant distribution of the dynamics. Additional unweighted squares
of arbitrary quadratic polynomials, higher degrees and nonpolynomial
Lyapunov functions fall outside this obstruction. Introducing the quadratic
squares gave inconclusive floating-point results. A useful next question
is whether an integral inequality that uses the dynamics of the binding
fluxes can force a compact interior invariant measure to be a point mass.

## Positive instances and verification

[lyapunov.py](computations/lyapunov.py) searches the smaller family with
single concentration weights and cubic terms in $a+h,z,t,c+r$ deviations,
which annihilate both bilinear directions. It uses numerical search followed
by exact rational reconstruction and positive definiteness checks. The
default two examples have all eight equilibrium concentrations and
$A,D,I,N,O$ equal to one, at $m=0,1$ with remaining rates as above.
The verified identity implies strict decrease at every interior point other
than equilibrium. A minimum of V on a compact interior omega set must then
be the equilibrium, proving convergence by local stability. Failure of this
search alone is inconclusive.

The proof status is informal with exact computer assistance. Lean verifies
only the drift identity and a threshold equality implication.
Run the following in this task's computations directory with Python assertions
enabled. The first three scripts require only SymPy (tested with 1.14.0).
The last uses CVXPY 1.9.4, NumPy 2.5.5 and SciPy 1.18.1 as well.

```sh
python3 verify_unit.py
python3 obstruction.py
python3 verify_dual.py
python3 lyapunov.py
```

From the repository root run
`lake env lean notes/reasoning/2026-12-19-global-convergence/lean/Boundary.lean`.
