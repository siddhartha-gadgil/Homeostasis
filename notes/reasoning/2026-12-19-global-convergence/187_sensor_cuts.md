# 187. Explicit sensor scarcity cutoff uniform over regulator totals and dilution

Lean sources [EnvZCuts](../../../LeanTheory/Design/EnvZCuts.lean),
[EnvZCutProjection](../../../LeanTheory/Design/EnvZCutProjection.lean) and
[EnvZScarceSensor](../../../LeanTheory/Design/EnvZScarceSensor.lean).
Use the physical notation of 04. Write L=1+α+β and s for the set point.
On every admissible compact core the W minimum is at least R−s by the
drift equation. Thus r≥R−s−LE and y≤s+LE. At a maximum of p the balance
also gives b p ≤ max(F,I) E/(R−s−LE) when the denominator is positive.

Fix Y≥s+LE. Set M=A+B+C+D+F+I+J+kY+N+O,
q=min(1,min(A,C,F,I,N+O)/(M+1)), c₀=q⁵/(8(J+O)), and
P₀=q⁵/(2(2+1/c₀)). The sufficient condition is

    max(b,k) E < P₀
    or R>s+LE and max(F,I) E/(R−s−LE)+kE < P₀.

This is global asymptotic stability for all positive dilution, and on the
closed supercritical class except for the fully phosphorylated start. Below
and at threshold in the closed model use 182. With Y=2s the explicit cutoff
min(s/L,P₀/max(b,k)) is positive, independent of m and R. The estimates
are conservative. No calibration to observed E is implied.

## Proof

For the displacement d=x−z in the enzyme list, each subset S defines a
cut mass d(S). Let n be 5 if p and c disagree on membership, otherwise
count the entries among a,z,t,h that disagree with p. Put w(S)=2−qⁿ.
At a positive maximizing cut d(S)=w(S)U, U=max |d(T)|/w(T).
For every edge i→j replace membership of i by that of j. Its signed
contribution per unit rate is the change in d(S), at most
U(qⁿ−qⁿ⁺) with n⁺ the new level. Binding p→c contributes nonpositively
even at unbounded rate. If p,c disagree then c→p decreases n. Otherwise
the first disagreement along p,t,z,a,h gives a decreasing edge from the
later vertex to its predecessor. Thus at least one rate ≥q(M+1) gives
the stronger bound U(qⁿ−qⁿ/q). The frozen sensor generator contributes
at most −q⁵U.

Write u=y+h. At a maximizing pair and cut for
(d(S)/w(S))²−c₀²(Δu)² on a compact invariant set, swap the pair to make
d(S) positive if this maximum is positive. The two nonlinear terms cost
at most P(z)(|Δu|+2U) where P=b p+k a. Meanwhile
|Δu'+mΔu|≤2(J+O)U. The gap derivative cannot vanish for a positive
maximum if P(2+1/c₀)+4c₀(J+O)<q⁵. Dilution contributes a nonpositive
term. Hence every enzyme difference is bounded by 2c₀|Δu|. The conserved
totals recover the other two coordinates. At either extremum of u along
a complete orbit in the set the derivative of every coordinate vanishes.
Uniqueness forces both extrema to coincide.

This gives a direct projection proof and an explicit cutoff where 04
required a bound on R. The qualitative argument in 70 handles more
unbounded transfer parameters. The second test here is independent of b
but requires a reserve of free acceptor.
