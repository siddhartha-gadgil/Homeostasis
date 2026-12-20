# A logarithmic certificate that bypasses the polynomial obstruction

20 December 2026. **Computer-assisted proof** for the two parameter vectors
in the [obstruction report](05_failure_report.md) and their open neighborhoods
(relative to nonnegative dilution). The report's negative results about a
particular polynomial representation remain valid. Use the notation from
[the boundary argument](04_execution_trace.md).

## A constraint on the invariant set

On a compact interior invariant set in a fixed-total class, let

    V = W − I_R + s,     L = (1+α)a + z + τt + (α+β)h.

Then $V=L+s-y$ and exact differentiation gives
\[
 V'= k\beta a (L-V) + m(E+s-V).
\]
At a minimum of V the derivative vanishes along a complete orbit. Thus
$V\ge\min(\min L,E+s)>0$. This includes zero dilution. At zero dilution
the estimate excludes the stationary boundary point above threshold, which
could otherwise force a degeneracy in a strict polynomial certificate. The
boundary argument already excludes that point from the omega sets under
consideration.

## Logarithmic correction

For the positive equilibrium use stars and set

    Y = y/y*,     λ = (J c* + N h*)/y* = k a* + m,
    g₁ = J c/(J c* + N h*),      g₂ = N h/(J c* + N h*),
    l = (k a + m)/λ,     Y' = λ (g₁ + g₂ − l Y).

Write d for the column of six concentration deviations in order
$(a,z,t,c,h,r)$. Form a symmetric 13 by 13 polynomial matrix M in blocks of
sizes 1, 6 and 6. Its first diagonal entry is $l(Y-1)^2$, its two lower
blocks in the first column are $g_i(Y-1)d$, its other diagonal blocks are
$Yg_i dd^\top$, and its remaining off-diagonal blocks vanish.
Let $e_1$ denote the first coordinate vector, and put
$\Phi(Y)=Y^2/2-2Y+\log Y$. Since $\Phi'(Y)=(Y-1)^2/Y$,
\[
 M+\lambda^{-1}\frac{d}{dt}\Phi(Y)e_1e_1^\top
 =\sum_{i=1}^2(g_i/Y)\,v_i v_i^\top \succeq0,
\]
where $v_i$ has first coordinate $Y-1$, vector $Yd$ in block $i$, and
zeros in the other block. The logarithmic term makes the sign available
even though M itself need not be positive semidefinite.

Let $w_i$ be each of the eight concentrations divided by its equilibrium
value. For the undiluted example include also $V/V_*$ in this list.
Let b be the column of six degree-one and 21 degree-two monomials in d.
Our certificate is an exact identity on the fixed-total coordinates
\[
 -\dot P=\sum_{i\le j} w_i w_j d^\top Q_{ij}d+
          b^\top R b + \operatorname{tr}(B M).
\]
Here P is cubic with only quadratic and cubic terms, and all constant
matrices $Q_{ij},R,B$ are positive definite. It follows that
\[
 \mathcal V=P-(B_{11}/\lambda)\Phi(Y)
\]
strictly decreases except at equilibrium on the compact invariant sets in
question. Indeed, negating the derivative adds precisely the correction
inside the trace. A maximum and a minimum of $\mathcal V$ on any such set
are attained along complete orbits and must both be equilibria. Uniqueness
therefore makes the set a singleton. The previous boundary classification
proves global convergence for the undiluted example from every point of its
class except the stationary boundary point. At positive dilution all
nonnegative initial points are allowed.

## Exact checks and parameter dependence

Run `python3 computations/verify_log.py` in this task folder with SymPy 1.14
and assertions enabled. The [checker](computations/verify_log.py) uses the
[earlier model](computations/verify_dual.py) and reads the two rational
certificates [at zero](computations/log_y_0.json) and
[at 1/10000](computations/log_y_1.json). The data encode P in graded order,
followed by the upper triangles of the matrices in the displayed identity.
The R entry is a seed. The checker distributes the exact polynomial residual
equally among entries with the same product of basis monomials and adds the
resulting symmetric correction to this seed. It then checks the entire
identity, the free-output equation and strict signs by exact symmetric
elimination. Floating-point semidefinite search was used only to find the
seeds. The certificate requires no numerical tolerances.

For either point the proof persists under sufficiently small perturbations
of the rates, totals and dilution. Use the six fixed-total equilibrium equations.
Their derivative at the positive equilibrium is invertible by
[local stability](../2026-12-19-growth-stability/05_final_manuscript.md).
Thus equilibrium coordinates and all the normalizations vary continuously.
Keep P in the moving deviation coordinates and all matrix seeds fixed, and
continue using the extra V weight for perturbations of the undiluted point.
Every residual still has only terms of degrees two through four. Correction
of R is linear in its coefficients, so the strict definiteness persists.
The threshold gap in the undiluted example is strictly positive.

This does not establish a feasible certificate at arbitrary parameters.
