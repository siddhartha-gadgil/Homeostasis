# Local exponential stability of the ADP-dependent EnvZ–OmpR equilibrium

19 December 2026 · N-009, N-008 · **Proof-ready, computer-assisted**

## Theorem

Use the eight-species Fig. 2D field of [EnvZOmpR](../../../LeanTheory/Design/EnvZOmpR.lean),
with all eleven rates positive in zero-based `envz_field` order. Add
$m((0,E,0,0,I_R,0,0,0)-x)$ as in [EnvZGrowth](../../../LeanTheory/Design/EnvZGrowth.lean).

* For every $m,E,I_R>0$, the unique positive equilibrium is locally exponentially
  stable in eight dimensions. Existence and uniqueness are supplied by
  [Growth.unique_equilibrium](../../../LeanTheory/Design/EnvZOptimum.lean).
* For $m=0$, every positive equilibrium is locally exponentially stable relative
  to its two fixed totals.

Here exponential stability means that sufficiently small initial perturbations decay
in norm with a bound $K e^{-\alpha t}$ times their initial norm, for some $K,\alpha>0$
at the specified parameters and equilibrium. There is no uniform rate claim.
The result covers the positive equilibria along the dilution crossover and at the
free-output optimum. It gives neither global convergence nor stability of a boundary
equilibrium at the undiluted threshold.

## Linearization

Write the equilibrium as $(a,z,t,p,r,c,y,h)$, and put

    A=k0, B=k1, C=k2, D=k3, F=k4, G=k5 r, H=k5 p,
    I=k6, J=k7, L=k8 y, M=k8 a, N=k9, O=k10.

In particular I here is a rate. The two totals are $a+z+t+p+c+h$ and $r+c+y+h$.
Summing the ODEs gives $m$ times target minus current total for each.
Use the six perturbations in $(a,t,p,c,y,h)$ followed by the two total perturbations
as coordinates. This change is invertible by solving for $z,r$. The linearization
is block upper triangular with lower block $-mI_2$. Its upper left block is

    [ -A-L-B   -B       -B    -B       -M     N+O-B ]
    [ -C       -C-D-F   -C    -C        0    -C     ]
    [  0        F       -G     H+I      H     H     ]
    [  0        0        G    -H-I-J   -H    -H     ]  − m Id.
    [ -L        0        0     J       -M     N     ]
    [  L        0        0     0        M    -N-O   ]

Indeed the two bimolecular differentials are $G\,dp+H\,dr$ and $L\,da+M\,dy$.
The verifier constructs the full differential first and performs the change of basis.

## Two restrictions on the Jacobian

Put $U=D+F+m$, $T=N+O+m$, $W=(A+m)T+mL$ and $V=G(J+m)+m(I+J+m)$.
Equilibrium gives

    La = Th = My,     Bz = (A+m)a + mh,    Ut = Cz,
    Jc = (O+m)h + my, Gp = (I+J+m)c,       Ft = (J+m)c + mp.

These follow from the h, a+h, t, y+h, c and p+c equations respectively,
including when m vanishes. Thus $BzT=Wa$, $GFt=Vc$ and
$JcMT=((O+m)M+mT)La$. Eliminating $z,t,c$ and cancelling $a>0$ gives

    C F W G J M = B U L V ((O+m)M + mT).

Using $V\ge GJ$ and $(O+m)M+mT\ge OM$ gives the first bound below.
Using $W\ge AT$ and $(O+m)M+mT\le T(M+m)$ gives the second.

    B U L O ≤ C F W,                 A C F G J M ≤ B U L V (M+m).

Also $BLO\le CW$ since $F\le U$. These inequalities retain enough of the
steady-state restrictions to determine stability. The [Lean draft](lean/Bounds.lean)
checks the two bounds from the displayed balances.

## Exact positivity certificate

Let $q(s)=\sum_{j=0}^6 u_j s^{6-j}$ be the monic characteristic polynomial of
the six-dimensional block. Let $D_i$ be the leading Hurwitz determinants
with entries $u_{2j-i+1}$ in row i and column j, extending the coefficients
by zero. The last column gives $D_6=u_6D_5$. We prove positivity using the
following finite calculations over the integers. [certify.py](computations/certify.py)
is the executable part of the proof, including verification of the minor formulas.

1. The lower bound $u_6+HJ(BULO-CFW)$ has 481 positive terms and no negative terms.
   The first four minors have 14, 516, 21,192 and 649,385 positive terms respectively
   and no negative terms.
2. Start with $D_5$. In each pass collect **all** terms with negative coefficient
   divisible by $BLO$. Write their sum as $R\,BLO$ and add $R(CW-BLO)$ to the
   current polynomial. Since $R\le0$, each result is a lower bound. Collect like
   terms between passes. The negative counts, including the initial count, are
   51,728 → 6,741 → 1,015 → 578 → 543.
3. Among these 543 take the negative terms independent of L and divisible by
   $ACFGJM$. Replace that factor by $BULV(M+m)$ in those terms, again lowering
   the value. Exactly 16 negative terms remain.
4. Double this last polynomial. For each original $-k X^t$ with $k>0$, find
   positive terms with exponents $u,w$ such that $u+w=2t$ and remove
   $k(X^u+X^w-2X^t)$. This is nonnegative by AM–GM. The script searches bounded
   integer exponents, checking available coefficients cumulatively. The resulting
   remainder has 12,209,091 positive terms and no negative ones.

Every strict positivity check includes a term independent of m. Thus the proof
includes $m=0$ without appealing to continuity of strict inequalities.
The Routh–Hurwitz criterion gives a Hurwitz six-dimensional block. At positive
dilution the other two eigenvalues are both $-m$. At zero dilution the six
coordinates parametrize the invariant class exactly.

For completeness, for either relevant Hurwitz matrix $K$, the integral
$P=\int_0^\infty e^{K^Ts}e^{Ks}\,ds$ converges by exponential decay of the
matrix exponential (Jordan form), is positive definite and satisfies
$K^TP+PK=-\mathrm{Id}$ by differentiation. In centered coordinates the field
is $Kv+O(\|v\|^2)$, so the derivative of $v^TPv$ is at most $-\|v\|^2/2$
in a small ball. A sufficiently small sublevel set stays inside this ball and
inside the positive domain. Quadratic norm equivalence and integration give
the asserted exponential estimate and continuation for all future time.

## Reproduction and evidence

From the project root, with SymPy 1.14.0 and python-flint 0.9.0 available, run

```sh
python3 notes/reasoning/2026-12-19-growth-stability/computations/certify.py
lake env lean notes/reasoning/2026-12-19-growth-stability/lean/Bounds.lean
```

The exact computation took about 13 seconds and 1 GiB peak memory here.
The full proof relies on Python, SymPy and FLINT for the polynomial checks.
Lean checks the equilibrium inequalities with standard axioms only.
The full stability result has yet to be formalized in Lean.
