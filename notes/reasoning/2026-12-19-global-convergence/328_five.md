# 328. A five-coordinate diameter and the sum of capture and removal rates

For all positive kinetics, growth m and protein totals the equilibrium
is globally asymptotically stable from every nonnegative start, with
uniform attraction on compact sets at fixed parameters, if

    C(A+B)/(m+A+B) + O ≤ m.

In particular **C+O≤m** suffices regardless of the other nine rates.
This subsumes the first test in [327](327_complex.md). The separate
alternative for arbitrarily fast removal there still applies. In the
sum test ATP capture and catalytic removal share a single allowance.
Either reaction can be faster than m/2 when the other is slower.
When ADP exchange is slow the first inequality even permits ATP
capture above m. These are sufficient comparisons for positive growth.
They provide no estimate of how fast those reactions are in cells.

## Proof

Use the coordinates of 323, discarding node 5. On a compact core take
the largest difference s between any two of nodes 1,2,3,4,6 at the
same point. For X=Δ(a+h), H=Δh, V=u₄−u₆, U=u₄−u₁ we have

    X' = BU+AH−(m+A+B)X,
    H' = ka(V−H)+ky*(X−H)−(N+O+m)H.

Both |U| and |V| are bounded by s. For either common sign, let x,h
be the respective signed maxima of X,H. If h≥s and h>0, the first
equation at its maximum forces x<h. At the H maximum this makes the
signed derivative negative, impossible. Hence |H|≤s, strictly if
s>0, and |X|≤t=(A+B)s/(m+A+B).

For s>0 choose a maximizing ordered pair. Remove the common translation
and dilution from the drifts. At a top node among 2,3,4 every term
is nonpositive. Node 1 contributes at most Ct, and node 6 contributes
strictly less than Os since its drift is OH. The same bounds apply
to the negative of a bottom drift. The two nodes are distinct. Thus
the drift difference is strictly below Ct+Os≤ms, contradicting
stationarity of the maximal difference. If s=0 then H=X=0 and all
the original nodes agree, forcing equilibrium.

Lean proofs in GlobalEnvZ.Width.Radii are [stock_peak](lean/RadiiFive.lean),
[five_gap](lean/RadiiFiveGap.lean), and [five_global and sum_global](lean/RadiiFiveGlobal.lean).
