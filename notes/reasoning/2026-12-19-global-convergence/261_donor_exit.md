# Effective transfer in place of ATP throughput

Keep the positive rates, growth m and stimulated abundance and output
range R≥35E, 0.24R≤P≤0.30R of [260](260_throughput.md). Write
d=D+F+m, n=CF/(Bd), γ=F/d, L=A+m and g=Jbr/(br+I+J+m).
Here r is equilibrium free unphosphorylated regulator and I denotes
transfer dissociation. The equilibrium rate per donor is g=Jc/(p+c).

**Theorem.** Global asymptotic stability with compact-uniform attraction
follows if

    16h≤a,    n≥4,    3g≤4A.

One may instead require 16k(0.30R)≤Q and 3J≤4A together with n≥4.
No upper bound on f/A is imposed. The new test concerns the rate
of phosphate delivery per donor, which can be much smaller than
the production rate per free or ATP-bound sensor when donor accumulates.
Like the two experimental ranges, kinetic estimates would need to be
matched to a single growth condition. The kinetic tests are hypotheses.

## Cancel the ATP input

Use 260 for A≥D+F and 230 for O≤15m. Otherwise take the same
radius d₀ as 260 and write u=Δ(p+c), x=Δ(a+h), t₀=Δt, h₀=Δh,
c₀=Δc, e=p(v)Δr/r for a core point v. Write j=J/(br+I+J+m),
λ=(D+F−A)/d. Then 0≤λ≤1. Define

    Z=γt₀−nx,     W=Z+λ(u−jc₀).

The equations give

    Z' = −LZ−λFt₀−nAh₀,
    (u−jc₀)' = Ft₀−mu−g(u+e),
    W' = −LW + λ[(A−g)u−Ljc₀−ge]−nAh₀.

By 259, Y≤2d₀ and C₀,T≤3d₀. Also |e|≤d₀. In fact
JC₀≤g(Y+d₀), so jC₀≤0.75d₀ by 4Jbr≤(br+I+J+m)².
Since 2|A−g|+g≤2A, at an absolute peak of W,

    |W|≤2.75λd₀+nH,    |Z+u|≤3.5d₀+nH

with the second estimate obtained by adding (1−λ)u+λjc₀.
Both hold everywhere on the core.

## Recover the stock

At an absolute peak of x,

    n(L+B+C)x = nAh₀ − nB(u+Z) − (1−γ)CZ.

If X≥H then |Z|≤nX by 257. Thus (1+n)(X−H)≤3.5d₀
using Cγ=nB. The same conclusion is immediate if X≤H.
Consequently X−H≤0.7d₀. Moreover n(La+mh)=(g+m)(p+c)
gives 3na≤4(p+c). The removal estimate of 260 at scales
n and 1 gives nH≤0.265(3.5+1.02)d₀ and H≤0.28d₀.
Thus X<d₀ for positive radius and |Z|≤4.7d₀ by 257.
The balanced peak estimate with correction 7.7d₀+δH gives

    E(V+C₀)≤(22.4E+0.56δE)d₀<rd₀,

contradicting positive radius. At zero radius use 260's reconstruction.

## Verified separation

Take m=E=1, R=35, 0<u≤0.01 and
(a,z,t,p,r,c,y,h)=(0.1,u,u,0.395−2u,25.05,0.5,9.445,0.005).
The rates exitRates give A=50, J=60.21+4u, n=31/5.105
and f=31/(2u). Thus f/A can exceed any given bound, with
P=0.27R fixed. The rates vary with u. This is a mathematical
separation from 260. It does not establish such rates in cells.

* [Cancellation and stock recovery](../../../LeanTheory/Design/EnvZDrivenDonorExit.lean)
* [donor_exit_global, donor_exit_test, donor_exit_family and donor_exit_unbounded](../../../LeanTheory/Design/EnvZDrivenDonorExitGlobal.lean)
