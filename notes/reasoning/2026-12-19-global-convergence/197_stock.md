# 197. Confinement of the ADP-side sensor pool

[EnvZADPStock](../../../LeanTheory/Design/EnvZADPStock.lean),
Critical.Filters.adp_stock and stock_range. Write Q=N+O+m,
W=Q+kR. On any compact core with the prescribed totals and m≥0,

    a+h ≤ σE,   σ=BW/((B+m)W+AQ),
    L ≤ (l.a+l.extra) σE.

At the maximum X of a+h the balance gives
(A+m)X≤B(E−X)+A max h. At the maximum of h we have
Q max h≤kR(X−max h). Combine both estimates. Only the ADP-side
coordinates have potentially positive coefficients in L.

## Next step

The bound shrinks with B even if the competition odds grow.
To turn this into a global theorem, modify both estimates in the
measured-pool method. For the extremum argument use the new upper
bound with the old lower bound −E. For the integral argument clip
the two coefficients in L at zero, apply centered to the clipped
form, and use the equilibrium masses of a,h for the positive remainder.
For M use the clipped L plus c+h. The resulting candidate common
width is (1+2σ(l.a+l.extra))E. The required gain and existence
arguments remain open for this test.
