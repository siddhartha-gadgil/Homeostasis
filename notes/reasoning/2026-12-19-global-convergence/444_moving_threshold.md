# Isolation at the threshold with all parameters varying

[near_threshold](lean/NetSlowCoreBoundaryThreshold.lean) proves that
near any positive rates and sensor total with zero growth and regulator
total equal to the set point, every compact invariant set is a
subsingleton, provided that at zero growth it has positive critical
stock throughout. All eleven rates, both totals and nonnegative growth
may vary together. This strengthens the fixed-rate, fixed-sensor-total
isolation theorem used in the threshold argument.

The proof separates two compactness arguments.

* At or below threshold, a maximum of the stock forces the whole
  invariant set to be the [absorbing corner](lean/NetSlowCoreBoundaryCorner.lean)
  if nonempty. For a compact bundle of parameter-state pairs, the
  [states on complete paths](lean/NetSlowCoreBoundaryLive.lean) form
  a compact set whose fibers are themselves invariant. Project away
  the states in a neighbourhood of the corner. The remaining compact
  projection misses the limiting parameters, which [traps](lean/NetSlowCoreBoundaryTrap.lean)
  every nearby invariant set in that neighbourhood.
* Freeze the quadratic form of the critical cone at the limiting
  rates and sensor total. On the unit sphere of differences preserving
  both totals, compactness preserves the [signs of the moving stock](lean/NetSlowCoreBoundaryAxis.lean)
  inside the cone and [strict decrease](lean/NetSlowCoreBoundaryRepel.lean)
  outside it. Maximizing the form over pairs puts all differences
  in the cone. Thus increasing stock [orders](lean/NetSlowCoreBoundaryAlign.lean)
  ADP-bound sensor and free output in opposite directions. The exact
  drift at the two stock extrema then [forces equality](lean/NetSlowCoreBoundaryIsolate.lean).

This supplies the critical case of the parameter exclusion in
[35](35_gap.md), without requiring a quantitative neighbourhood size.
