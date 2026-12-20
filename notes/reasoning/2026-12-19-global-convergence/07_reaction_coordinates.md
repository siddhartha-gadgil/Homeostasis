# Slow nucleotide exchange and an explicit mixing test

Use notation from [the earlier proof](04_execution_trace.md). The conclusion
is global convergence to the unique positive equilibrium, from all nonnegative
initial points for positive m and within a fixed class other than its boundary
equilibrium at m zero above threshold. At and below the closed threshold the
boundary result applies. The method uses reaction coordinates, as in the
[monotonicity approach for futile cycles](https://www.sciencedirect.com/science/article/pii/S1468121806001155)
of Angeli and Sontag. The feedback estimate below treats the shared kinase.

## The test

Let $X=a+h$. Introduce coordinates U defined modulo adding the same number
to all six entries. In a fixed-total class write

    z=E−X+U₄−U₁,    t=U₁−U₂,    p=U₂−U₃,    c=U₃−U₄,
    r=I_R+U₆−U₃,   y=U₄−U₅,    h=U₅−U₆,    a=X+U₆−U₅.

The five consecutive differences and X determine the state. Subtracting
the following equations gives exactly the concentration equations,

    U' = (Cz−Dt, Ft, bpr−Ic, Jc, kay−Nh, Oh) − mU,
    X' = Bz − Aa − mX.

Use diameter (maximum minus minimum entry) as norm on the quotient.
For two complete orbits in one omega set let u and x denote differences
in U and X. At each time take arithmetic means of their concentrations,
using bars. Then

    u' = (Q(t) − m Id)u + (−C,0,0,0,kȳ,0) x,
    x' = B(u₄−u₁)+A(u₅−u₆)−(A+B+m)x.

The matrix Q has zero row sums and the following off-diagonal entries,
listed as source to recipient with the recipient indexing the row.

    4→1 C,      2→1 D,   1→2 F,   2→3 b r̄,   6→3 b p̄,    4→3 I,
    3→4 J,      6→5 k ȳ+N,         4→5 k ā,    5→6 O.

The arithmetic-mean decomposition of each product difference is exact.

Suppose the evolution of Q contracts diameter over duration t by at most
$C_0 e^{-\lambda t}$ for every such pair with $C_0,\lambda>0$.
Let $L=C+k I_R$. Suppose $A+B<\lambda$ and set $\gamma'=(\lambda-A-B)/2$.
Take the past suprema P and R over $t\le0$ of the diameter of u and absolute x
respectively, each weighted by $e^{(m+A+B+\gamma')t}$. They are finite.
Integrate the first equation from minus infinity in the quotient. In the
second remove the full linear decay and integrate backward from zero. This
gives
\[
 P\le 2 C_0 L R/(\lambda-A-B),\qquad
 R\le |x(0)|+2(A+B)P/(\lambda-A-B).
\]
Consequently a sufficient condition, stated with the full decay accounted
for, is
\[
 A+B<\lambda,\qquad 4 C_0 L(A+B)<(\lambda-A-B)^2 .
\]
Projection onto X has Lipschitz inverse on the omega set. At its two
extrema the projected scalar equation has zero derivative. Uniqueness for
the Lipschitz field implies that both are equilibria, hence they coincide
by the boundary and uniqueness results.

## Uniform mixing constants

The following conservative choices suffice. Along any complete trajectory
put $u_0=a+p$, $\delta=F/[2(D+F)]$, $v=u_0+\delta t$ and
$\zeta=A+\max(b,k) I_R+m$. Put $\sigma=\min(\delta C,F/2,I,N+O)$.
By summing the rate equations one obtains

    v' ≥ σ(E−v) − ζv,       u₀' ≥ (F/δ)(v−u₀) − ζu₀.

In the first inequality the loss from dilution of the t term is included
in ζ. Comparison from minus infinity shows
\[
 a+p\ge \rho=\frac{F}{F+\delta\zeta}\frac{\sigma E}{\sigma+\zeta}>0.
\]
Fix any duration $T>0$. On the middle third of each interval of length T,
either the integral of $b\bar p$ or that of $k\bar a$ is at least
$\rho\min(b,k)T/6$. In the first case the column from node 6 reaches
nodes 5 and 6 directly and reaches 3 via the variable edge, then 4, 1 and 2.
In the second case the column from node 4 reaches 3, 1, 2 directly or via
1, and reaches 5 via the variable edge and then 6. Put

    H = max(C+D,F,b(E+I_R)+I,J,k(E+I_R)+N,O),
    η = exp(−HT) min(1,ρ min(b,k) T/6)
                    min_{0≤j≤3} (min(C,F,I,J,N,O) T/3)^j / j! .

To see the column lower bound η, add H times the identity to Q. Its
evolution is a sum of nonnegative iterated integrals. For each target
retain the path just described, with the variable edge in the middle
third and all subsequent edges in the last third. Paths using only constant
edges may use the last third alone. Undoing the shift gives the bound.
The evolution of Q is row stochastic, so subtracting the common column
mass contracts diameter by at least the fraction η. Iteration permits
$C_0=(1-\eta)^{-1}$ and $\lambda=-\log(1-\eta)/T$.

In particular for kinetic constants other than A and B and positive totals
in compact subsets of the positive orthants, convergence holds for all
sufficiently small A+B **uniformly over all dilution rates**. For bounded
dilution and $A+B\le1$ all constants can be chosen uniformly positive
where required. Larger dilution is already covered by the fast-dilution
bound in the earlier proof. This result permits an arbitrary ratio A/B.
