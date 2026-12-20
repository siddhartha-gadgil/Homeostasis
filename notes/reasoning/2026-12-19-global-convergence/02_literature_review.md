# Literature-guided attempts, 20 December 2026

The task is the [fixed model](01_problem_formalization.md), including
positive growth. The earlier entropy and transfer tests leave a question
about finite amplitude. The following are sources of techniques. Their
hypotheses matter, and none supplies the requested global theorem here.

## Robustness and convergence

* Johnston, Müller and Pantea, [A deficiency-based approach to parametrizing
  positive equilibria of biochemical reaction systems](https://arxiv.org/pdf/1805.09295)
  (v1, EnvZ–OmpR example) use equilibrium parametrizations. Hong,
  Rojas La Luz and Craciun, [Asymptotic robustness in biochemical
  systems](https://arxiv.org/pdf/2505.21900) (v3, Fig. 3 and Section 4)
  study asymptotics with conserved totals. These suggest varying
  the equilibrium amounts as independent parameters. An argument
  on the steady locus still requires control transverse to that locus.
* Joshi and Craciun, [Power-engine-load form for dynamic absolute
  concentration robustness](https://arxiv.org/pdf/2211.07868)
  (v3, Theorem 3.8). For scalar loss $f(x)(s-y)$ plus forcing g
  one needs divergent total exposure and a limit of $g/f$ along
  the trajectory. On a compact interior omega set put $f=ka+m$,
  $g=Jc+Nh-fs$. Exposure is automatic. Convergence of the ratio
  is not. [The output reduction](31_output.md) proves that scalar
  output convergence would suffice for the whole state.
* Fang and Gao, [Lyapunov function partial differential equations for
  chemical reaction networks](https://arxiv.org/pdf/1510.04044)
  (v3, Theorem 8, equations 15 and 19). The kinetic potential must
  solve an additional equation before the convexity argument gives
  dissipation. A sum of species entropies cannot be assumed to work
  here by [the two-state obstruction](29_entropy.md). A test with
  products times logarithms is below.

## Contraction of areas

Angeli, Al-Radhawi and Sontag, [A robust Lyapunov criterion for
non-oscillatory behaviors in biological interaction networks](https://arxiv.org/pdf/2009.10702)
(v2, Theorem 1, equations 12–13) give a geometric exclusion of
oscillatory invariant sets by uniform exponential decay of the
second variational system on a convex set. Their proof transports a
surface by the flow and estimates its minors. Wu, Kanevskiy and
Margaliot, [k-Contraction: Theory and Applications](https://arxiv.org/pdf/2008.10321)
(v2, Lemma 1 and Proposition 3) give compound formulas and distinguish
the stability hypotheses for the different orders of variation.
Stability of the equilibrium variational system alone does not give
a bound along other trajectories. The [two-point test](30_area.md)
uses the actual Jacobians of admissible states to exclude the
simplest infinitesimal norm proof even with affine log scaling.
It does not exclude decay with a prefactor.

## Control and time averages

* Arcak and Sontag, [A passivity-based stability criterion for a
  class of interconnected systems and applications to biochemical
  reaction networks](https://arxiv.org/pdf/0705.3188) (v1,
  Theorem 1, equations 15–17). Signed incremental supply bounds
  at links are combined by diagonal stability. Here the gain
  from the two substrates into one reaction is not a fixed
  single-input function. In [31](31_output.md) we group several
  linear steps and test a derivative supply directly. The result
  bounds variance without requiring a diagonal certificate.
* Turner, [Zames-Falb multipliers: don't panic](https://arxiv.org/pdf/2106.15913)
  (v2, Section 3.1, equations 8–12). A convex primitive of a
  monotone function gives a sign for comparison with any time
  shift. In place of square-integrable transients, integrate the
  supporting line inequality against a compact invariant measure.
  Arbitrary shifts preserve this measure. The projection below
  supplies monotone scalar nonlinearities even though a binding
  product itself is not a scalar function of a linear combination.
* Tobasco, Goluskin and Doering, [Optimal bounds and extremal
  trajectories for time averages in nonlinear dynamical systems](https://arxiv.org/pdf/1705.07096)
  (v3, equation 8, Sections 3 and 5). The vanishing of the mean
  of any total derivative relates the measure problem to auxiliary
  functions on compact invariant sets. Their duality does not
  imply that a finite polynomial or entropy ansatz suffices.
  Here the boundary atom in the closed problem must be excluded
  before using the positive equilibrium as target.

## Probes using those methods

[The moment probe](computations/lift_probe.py) uses monomial and
monomial-times-log moments. For positive monomials X and Y it imposes
$[X\log(X/Y)-X+Y]\ge0$. It also tests moments of the conserved
totals, derivatives of monomials and of monomials times a log of
one of their factors, and positive semidefinite moment inequalities
by separating negative eigenvectors. For closed cases the
[shifted coordinate](06_logarithm.md) imposes further nonnegative
moments. Without its quadratic localizing inequalities the first
sample admitted moments consistent at polynomial order with a mixture
of equilibrium and the stationary boundary. With those inequalities,
the degree-three numerical probe reported infeasibility for that
sample. Solver tolerances and time limits preclude using this as
a proof. The exact [area obstruction](30_area.md) also shows directly
why merely imposing zero mean species drift is too weak.

[The multiplier probe](computations/multiplier_probe.py) uses X,W
for deviations of the two ratios in one binding reaction and
$O=(1+X)(1+W)-1$. For $\rho>0$ put $s=X-W/\rho$ and define
b by $(1+b)(1+\rho(b-s))=1$ with positive factors. Implicit
differentiation gives $0<b'<1$. Moreover
$O=(X-b)(1+W+\rho(1+b))$. The coefficient is at least
$\sqrt\rho$ since it dominates both $\rho(1+b)$ and $1/(1+b)$.
If $1+X\le X_{\max}$ and $1+W\le W_{\max}$ it is at most
$W_{\max}+\rho X_{\max}+\sqrt\rho$ since $1+b\le
\max(1+X,1/\sqrt\rho)$ by monotonicity of the product.
The test includes the sectors and the exact area identity
$[b\dot s]=0$. Applying Turner's shifted inequality to b and
$s-b$ as monotone functions of each other gives, for any
unit-mass exponential filter K,
\[
 [b(1-K)(s-b)]\ge0,\qquad [(s-b)(1-K)b]\ge0 .
\]
The filter states are appended before enforcing the stationary
second-moment equations. The optional tighter ranges in the script
require separate proof if used. At zero dilution any relaxation
valid at the boundary retains its constant trajectory, so a strict
margin on the entire class is impossible. Positive margins appeared
for some positive dilution inputs but failed to be robust on the
large-complex test. These are exploratory computations only.
