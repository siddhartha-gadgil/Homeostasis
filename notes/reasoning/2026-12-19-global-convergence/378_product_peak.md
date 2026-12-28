# A product estimate for the large-supply case

Let M be the maximum on a compact invariant core of the sum of absolute
deviations in coordinates a,z,t,h,y from a positive equilibrium in the
same class. With η≤1, [product_range](lean/NetSlowCoreProductRange.lean)
proves throughout the core

    |K(ay−a*y*)| ≤ (A+m+B+N+O+1) M.

Here a*,y* are the equilibrium concentrations. Both a' and y' have
the form −K(ay−a*y*) plus linear errors bounded by the right side,
using the earlier estimate |Δj|≤η M for the flux.
At a maximum absolute product deviation the derivative of ay vanishes.
If a>0, the two derivatives cannot both be strictly positive or both
strictly negative, as y≥0. At a=0 the derivative of a vanishes by
nonnegativity on an entire trajectory. This is the general argument
in [product_peak](lean/NetSlowCoreProductPeak.lean).

## Proposed next proof, still open

This may allow a finite replacement of the projected-product limit in
[78](78_uniform_transfer.md). Keep the seven rates fixed, bound m above,
and let P=K a*, with K y* bounded. For a hypothetical sequence of
failures with η→0 we need P→∞ and K M=O(P). Prove these from:

* The weighted maximum bound of 375 with the flux estimate of 376.
* (B+C+m)z* ≥ mE+j*, (A+m)a* = Bz*−mh*, Oh*≤j*, and
  m j* ≤ η m E. Thus a* controls mE+j* for bounded m and small η,
  and K y* is bounded by the free output balance.
* For unbounded m, seek a direct dilution argument separately.

Write x=a−a*, Y=y−y*, H=h−h*, U=Y+H, and use the sensor energy S
of 373. At extrema of U, (O+m)U=Δj+O Y. All subsequent estimates
are targets for formalization.

1. If K M≤P/2, then Ka≥P/2. Since Ka Y=K(ay−a*y*)−K y* x,
   the product estimate gives |Y|=o(M). The U extrema then give
   |U|+|H|=o(M). At a maximum of S the identity in 373 forces
   x,Δz,Δt=o(M), whence S=o(M²) everywhere, contradicting M>0.
2. If K M>P/2 then a* and M are comparable and K M→∞.
   Since Y≥−y*, the minimum of U gives U≥−o(M).
   Maximize S+ACF a* U/O. Its derivative is

       response Δj − D₃ − 2mS − ACF a H + ACF a* (Δj−mU)/O.

   Here a H = a U − a Y and |a Y|=O(M/K)=o(M²). Both terms with
   negative U cost at most o(M²). Thus at a maximum, D₃=o(M²)
   and a max(U,0)=o(M²). Consequently a is comparable to M, Y=o(M)
   by the product estimate, and U,H=o(M). This bounds the maximum
   by o(M²). Everywhere S=o(M²) and U=o(M), so x+H=o(M).
   Finally x−Y=x+H−U=o(M). Use

       (P+Ky)Y = K(ay−a*y*)−Ky(x−Y)

   to obtain Y=o(M) uniformly. Again this contradicts M>0.

The proof should use explicit small constants or a sequence of normalized
scalar extrema. No limiting trajectories appear necessary.
