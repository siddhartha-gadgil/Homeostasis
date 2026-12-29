# 476. Sharper ADP capture and regulator reserve with both associations free

Historical version at [3badb57](https://github.com/siddhartha-gadgil/Homeostasis/tree/3badb57bdc249ed5f4b2b800924e337e34ffbd4f/notes/reasoning/2026-12-19-global-convergence/lean). See [477](477_both_free.md) for the stronger theorem.

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
Use the first-order hypotheses of 474, i.e.

    max(A,C,F,I) ≤ q,    2C ≤ D+F ≤ 3q,    N ≤ 40q,
    min(B,J,O) ≥ 20q.

Assume R ≥ Y + 63E and

    B ≥ 56A,      4B ≥ 161A + 44q.

Then the global stability conclusion of 475 holds with arbitrary
positive association rates b,K and arbitrary dilution m ≥ 0. The two
extra inequalities follow if B ≥ 56q or if 5A ≤ q, by the Lean lemma
capture. In particular sufficiently slow ADP release lets one keep
the original ADP capture floor of 474 while dropping KE ≤ q.
These are model inequalities and give no estimate of the response time.

## Improvements to the proof of 475

Use weights (23,21,110,110,28,2) or (11,12,110,110,26.9,13).
The [removal complex equation](lean/NetSlowCoreBoundaryWindowMobileBox.lean)
at a peak of |H| reads

    (N+O+m+Ky*+Kx₀) H = Ky* Z + Kx₀ (X−G).

Consequently |H| ≤ 131M independently of K. Take the top tilt 6/5
instead of 5/4. At its peak, G+(6/5)H > 50M implies G+H > 23M
and the negative term (6/5−δ)17qH still exceeds (6/5)(a+m)H.
The [score bound](lean/NetSlowCoreBoundaryWindowMobileControl.lean)
is now 77M, giving |G|,|U| ≤ 107M for m ≤ q. For m ≥ q
the direct tests work as before. At a Z peak use the bound 131M
on H directly. In the faster case the critical inequality is
1.9B > (131−26.9)A. In the slower case |Δa| ≤ 159M,
so B|Δz| ≤ (159A+44q)M < 4BM. The reduced regulator weights
allow bp ≤ br*/60 throughout. The corrected donor argument is unchanged.
