# No nonconstant finite-frequency motion of the full network

[Modes.stationary](lean/NetSlowCoreBoundaryFiniteMotion.lean) proves
that every complete solution of the eight equations whose coordinates
belong to a finite-dimensional complex space of bounded signals on ℝ
closed under differentiation is stationary. This requires only positive
rates and nonnegative growth, with no sign, initial-class or abundance
assumption on the solution. In particular the coordinates cannot all be
finite sums of sinusoids unless constant
([Modes.harmonics](lean/NetSlowCoreBoundaryRegular.lean)). Frequencies
need not be commensurate. A putative periodic orbit must have infinitely
many harmonics in at least one species. No finite frequency cutoff for
measurements or lower bound on a harmonic amplitude follows. This
restricts exact models of oscillation and leaves open both periodic and
aperiodic failure of convergence.

## Proof

In any such nonconstant space take a differentiation eigenvalue μ of
maximal absolute imaginary part. Boundedness on both time rays makes
each eigenvalue purely imaginary and excludes a nontrivial Jordan chain
by the elementary solutions exp(μt) and (a+bt) exp(μt). Generalized
eigenspace decomposition therefore gives finite exponential expansions.
The [coefficient functional](lean/NetSlowCoreBoundaryExtreme.lean)
at μ kills constants and intertwines differentiation with multiplication
by μ. For any two members whose product is also a member the two
coefficients multiply to zero, by extracting frequency 2μ. Independence
of the exponentials follows from independence of multiplicative
characters. Both pr and ay belong by the c and h equations.

Write s=m+μ and use the species letters for these coefficients.
The [balances](lean/NetSlowCoreBoundaryChannelZero.lean) include

    Bz=(s+A)a+sh, (B+G)z=Aa+Jc, (s+D+F)t=Cz,
    Ft=sp+(s+J)c, Oh=sr+(s+J)c, r+c+y+h=0,
    G=s+C(s+F)/(s+D+F).

Here ay=pr=0. The summands of G lie in the same closed quadrant
as s. In either case of ay=0 we have |Gz|≤|Jc|. For a=0 this is
immediate. For y=0 one has (s+O)h=Jc and

    (G+Bs/(s+A))z = Jc (s(s+O)+AO)/((s+A)(s+O)).

The extra term on the left is in the same quadrant, and the fraction
has modulus at most one since the squared denominator modulus minus
the squared numerator modulus equals
2A|s|²(Re s+O)+A²(|s|²+2O Re s).

If p=0 then |(s+J)c|=|Ft|≤|(s+F)t|≤|Gz|≤|Jc| forces c=0.
If r=y=0 then (s+J+O)c=0. If r=a=0 and c≠0, elimination gives
s(B+G)=OBJ/(s+J), impossible since the imaginary parts have opposite
strict signs. Thus c=0 always, and [all coefficients vanish](lean/NetSlowCoreBoundaryPhasorZero.lean).
The kernel of the coefficient functional within the signal space is
strictly smaller, closed under differentiation and still contains every
species. Induction on dimension removes any extraneous frequencies.
