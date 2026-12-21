# 220. Global stability from finite observations

See [EnvZAssayWindow](../../../LeanTheory/Design/EnvZAssayWindow.lean),
Critical.Assay. Use the positive target rates, nonnegative dilution m,
positive equilibrium and admissible starts of [176](176_competition.md).
Suppose R≥30E and 1/5≤(y*+h*)/R≤3/10. Here y+h is total
phosphorylated regulator, a is ADP-bound sensor, t ATP-bound sensor,
p phosphorylated sensor, z free sensor and h the removal complex.
The new hypotheses replace the kinetic test of 176 by finite readings
and explicit comparisons across conditions.

Take two closed nonnegative model traces, allowing different totals
and kinetics. In the first, with positive rates and no regulator,
let Δ denote final minus initial over a positive interval. In the
second write P=y+h, sensor total E₂ and elapsed time s>0. Only J,O
need be nonnegative in the second trace, so ATP binding can vanish.

* First trace gives an upper bound b if Δa>0 and
  Δp+max(0,Δt)≤bΔa.
* Second gives a lower bound o>0 if P(0)>0, 2P(s)≤P(0) and
  os≤log 2, or if E₂>0 and P(0)−P(s)≥oE₂s.

Assume target α=CF/[B(D+F)] is no larger than the first trace's α,
and target O is no smaller than the second trace's O. Then

    b + 9m/o ≤ 6/5

suffices for global asymptotic stability with compact-uniform attraction
(observed_global). In particular if the first trace starts ADP-free
and reaches at least half its positive sensor total in state a, take b=1.
If the second trace halves P and the doubling time is at least 45s
(45 times the elapsed time), take o=45m for m>0 (two_readings).

## Proof

With no regulator the derivative of p+Ft/(D+F)−αa is αAa≥0,
so αΔa≤Δp+max(0,Δt). If a initially vanishes, nonnegativity
and conservation bound the right side by the sensor total minus
the final a. In the second trace P'=Jc−Oh≥−OE₂ and P'≥−OP.
Thus both readings give the claimed bounds. Apply 176 using
α+9m/(N+O)≤b+9m/o. See sensor_window, endpoints, occupancy,
closed_half, capacity, capture_bound and removal_bound.

The bounds can be arbitrarily tight on ideal traces. If a starts at
zero with z>0 and t initially stationary, then a'=Bz>0 and
p'=αa' initially. Every b>α works on sufficiently short intervals.
If h starts at E₂>0 then c starts at zero and P'=−OE₂ initially,
so every o<O works for sufficiently short intervals. See short_capture,
short_removal, capture_exists and removal_exists. These are conditional
on the specified traces. They make no claim about measurement resolution
or feasibility of preparing those states.

## Interpretation

The result concerns observability of a sufficient stability condition.
It makes no claim that the target kinetic region is larger than 176.
The [Plesniak study](https://pubmed.ncbi.nlm.nih.gov/12437344/) of
fluorescent analogues does not supply the required first observation.
The [Zhu study](https://pmc.ncbi.nlm.nih.gov/articles/PMC16626/) motivates
the second, conditional on the model of phosphate loss and on transfer
to the target. Neither study establishes both comparisons across systems.
