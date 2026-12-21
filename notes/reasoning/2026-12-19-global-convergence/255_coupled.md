# Removing the competition condition

Use the notation and stimulated range of [254](254_balanced.md).

**Theorem.** A≥D+F and h≤0.04a suffice, at every competition ratio
and every donor fraction. Alternatively use 0.30kR≤0.04Q in place
of the second comparison. Thus no rates in the transfer reactions,
nucleotide capture rates or individual sensor readings are required
in the kinetic tests beyond checking the output range. The two
comparisons require independent biological justification. See
`coupled_global`, `coupled_test` and `coupled_example` in
`EnvZDrivenCoupledGlobal.lean`. The example has E=m=1, R=35,
P=9.45, U=0.6485, 3<n<4, α>2 and Oh>20.

## Coupled tracking

Use u=ΔU, v=−FΔt, z₀=F(CΔ(a+h)−BΔt), p₀=A+m, d=D+F+m,
K=B+C+d, a₀=FC, b₀=B(p₀−d)≥0. Then

    v'=a₀u+z₀−Kv,   z₀'=−p₀z₀+b₀v+A a₀ Δh.

Put e=p₀K−b₀=p₀C+(p₀+B)d, g=p₀a₀/e. We have
4(p₀²+b₀)a₀≤4p₀C(p₀+B)d≤e². Taking absolute maxima in both
equations, then doing the same for v−gu and z₀−(b₀g/p₀)u, gives

    max |v| ≤ g(Y+H),    |v−gu| ≤ gH + max|u'|/4.

Indeed the derivative coefficient is (p₀²+b₀)g/(p₀e).
This keeps the ADP feedback inside the estimate. See
`coupled_track` in `EnvZDrivenCoupled.lean`.

Set d₀=max(H,E(V+C₀)/r), replacing X in 254 by H.
The transfer filter JΔc has the same quarter estimate as before.
With u'=−mu−v−JΔc the parallel argument gives Y≤3d₀, C₀≤4d₀.
See `coupled_gain` and `coupled_stock`.

## Intermediate competition

Use 230 if α≤2 or O≤15m, and 254 if n≥7. Otherwise
8m≤F from phosphate supply, so n≥1.7. At a maximum of L from
254 the drift identity gives y(x)≤P+E. Thus L≤P+2E everywhere.
Since L≥y(x)−(n+δ)E, n≤7 and δE≤E+(E+0.30R)/15,
y(x)≤0.61R everywhere. See `BalanceRow.free_cap`.

As (1+n)a≤E, (1+n)(X−H)≤2Y and kR≤0.17Q, at a complex peak

    (1+n)H ≤ 0.17(6·0.61+1)d₀ ≤ 0.8d₀,    H≤0.30d₀.

For 254's two corrections use l≤1−θ and T≤Y+H. Their costs are
at most max(Y+T,C₀) and Y+T+nH, both at most 7d₀. Hence
V≤18d₀+2δH and E(V+C₀)≤(22E+0.60δE)d₀. Since
22E+0.60δE<r this excludes d₀>0. When d₀=0 the removal peak
vanishes directly, giving convergence by reconstruction.
