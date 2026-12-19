# Q-3 follow-up plan, 19 December 2026

Status updated 2026-12-19. [N-009](../../cases/N-009-dilution-bounds.md) lists the Lean evidence.
Phase I (sections 1–3) and Phase II (threshold, sensitivity and optimizer in section 4) verified.
The compact estimates fix the rate vector and enzyme total. Phase III verified the joint law and a nonidentifiability example for unknown rates. Phase IV covers the additional networks and structural results. See [prior art](02_literature_review.md). Use Fig. 2D, rates k1 through k11 in envz_field order, all positive. Write m for dilution, E and I for total EnvZ and OmpR, sources mE and mI into free EnvZ and OmpR. Species order (a,z,T,p,r,c,y,h) as in the [first brief](05_research_brief.md). Here E denotes total EnvZ throughout.

## 1. All-rate reduction (moderate Lean difficulty)

Set

    H = k9/(k10+k11+m)           J = k3 k5/((k4+k5+m) k2)
    g = 1+m/k8                  b = (k11+m)H/k8
    n = (k7+k8+m)/k6
    D(y) = J(k1+m) + H(mJ − g(k11+m)) y
    f = m y/D(y)                s = y/p

Use m,y,s > 0 and D(y)>0. Reconstruct

    p = y/s                     a = f(1/s+g)
    h = H a y                   z = ((k1+m)a+m h)/k2
    T = k3 z/(k4+k5+m)          c = b a y + m y/k8
    r = n c/p

The p equation gives a D(y) = m(p+g y), proving the denominator sign. Totals E = a+z+T+p+c+h and I = y+r+c+h recover the two omitted equations. Prove exact equivalence before any asymptotics. The [rational test](computations/envelope.py) checks reconstruction, the inverse formula below and sampled inequalities. It does not prove global claims.

## 2. Exact target and abundance trade-off (easy algebra, moderate Lean)

For fixed y define

    A = (H+b)y f
    B = n(b g f + m/k8)
    C = y + m y/k8 + g A + n b f
    I(y,s) = C + A/s + B s.

Thus the minimum required OmpR total is C + 2√(AB), attained exactly at s = √(A/B). At fixed y, E decreases strictly from infinity to a positive floor as s increases. For I above the minimum, the quadratic B s² − (I−C)s + A = 0 gives two distinct positive s and hence two distinct E. At equality there is one. Below it there are none. These are different expression levels, not bistability.

The minimum increases continuously from zero to infinity on y>0, D(y)>0, since f increases and diverges at any finite right endpoint. Hence each I has a unique maximal achievable y and a unique E attaining it. This is the main target. It requires neither a perturbation limit nor a stability certificate.

## 3. Each pair of totals has one positive steady state (moderate analysis)

For fixed s, E(y,s) increases continuously from zero to infinity on the same interval. At fixed E solve uniquely for y(s), increasing continuously in s since E decreases in s. For the I equation use r = n[b f(1+g s)+m s/k8]. At fixed E check monotonicity carefully: c+h contains a y, which can decrease. Instead eliminate a using E = p + (U+V y)a + m y/k8, with U,V positive constants from reconstruction. Then

    a y = m y(E+y)/(D(y)+m(U+V y)).

The denominator is affine with positive intercept and positive on the feasible interval. Consequently a y increases in y. Thus I increases along fixed E. As s tends to zero, y ≤ E s, a ≤ E and r tends to zero. As s tends to infinity r ≥ n m s/k8. Apply continuity and IVT. This handles either slope of D. Prove continuity by bracketing or explicit scalar inversion. Combine with step 2 for a single peak in y versus E. No claim of dynamical attraction.

## 4. Threshold and discrimination between mechanisms (moderate informal, harder Lean)

Use subscript 0 for m=0. Let Y = J₀ k1/(H₀ k11), Δ = I−Y, e = Y−y. At fixed E>0 near threshold p tends to E. The leading coefficient predicted by the p balance and I equation is

    e(Δ+e) ~ m K(E)
    K(E) = Y(E+Y)(u+v/E)
    u = 1/k8 + 1/k11             v = (k7+k8)/(k6 k8).

Indeed D(y) = H₀ k11 e + O(m) near Y, and I−y = a H₀ k11 Y(u+v/E) + lower-order terms on the scaled branch. Apply the scaled proof of the first brief. At unit rates K(E) = 2(E+1)²/E, giving K(1)=8. The leading threshold error is minimized at E = √(Y v/u). Verify the exact maximizer from step 2 tends there at I=Y using s=√(A/B). Prove the sensitivity crossover by differentiating a regular scalar relation. Keep constants uniform on compact positive rate and E boxes. Avoid assuming this expansion for E approaching zero or infinity.

Phase III motivation (see N-009 for verified results). Add a competing loss y → r at rate λ y, conserving OmpR. In the joint small-loss scaling expect m(E+Y) to become m(E+Y)+λY in the leading product. Check by replacing m y in the y balance with (m+λ)y while retaining dilution in all other balances. At threshold the squared error then has distinct dependence on E for dilution and spontaneous loss. Ask which combinations are identifiable from free output alone when rate constants are unknown. Compare to the reverse-reaction quadratic before interpreting an observed square root as evidence for growth.

## 5. Generality and stopping conditions

- First deliver steps 1–2. They can stand alone if the analysis library becomes a bottleneck. Step 3 strengthens interpretation and step 4 connects directly to N-009.
- Test Fig. 2B next. Its XT multiplier enters both catalytic branches. Seek the same inverse form and extract a shared theorem for positive reconstructions with I = C + A/s + B s and strictly decreasing E at fixed y. Check whether using total phosphorylated output preserves the optimum before claiming experimental observability.
- For local stability near threshold, first separate the two total modes with eigenvalues −m and inspect the remaining slow eigenvalue at the boundary. Higher risk. Defer global convergence, noise, and claims about cellular operating ranges.
- Formalization estimates assume working pinned dependencies. This checkout lacks .lake/packages. No Lean build or API test was performed during planning.
