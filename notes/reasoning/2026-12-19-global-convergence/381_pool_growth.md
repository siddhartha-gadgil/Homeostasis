# A growth test allowing arbitrary transfer and removal binding

[pool_global](lean/NetSlowCorePoolGlobal.lean) proves global asymptotic
stability for all positive rates and protein totals and every nonnegative
start whenever

    m > O + (F+O) q,     q = 2C/(D+F+m).

This includes compact-uniform attraction and Lyapunov stability. The
informal convergence test of [171](171_supply.md) already covers
this range. Here the useful feature for [123](123_uniform_slow.md) is a
formal growth ceiling for possible failures using only bounds on C/D, F
and O. No claim is made about physiological growth reaching this range.

Use the diameter M of [157](157_two_rates.md), maximized on a compact
invariant core. The four nodes are 0, X, V, G. By the two conserved totals
on the core they are also 0, −Δp−Δc, −Δp, Δr−Δp. In particular
|X| and |U|=|X−G| are at most M. At a maximizing ordered pair the
derivatives agree by [node_extreme](lean/NetSlowCorePoolDiameter.lean).
Exchange moves the extreme nodes inward. The remaining forcing differences
give mM ≤ F|T|+O|H| there by [drift_bound](lean/NetSlowCorePoolDrift.lean).

Write x=Δ(a+h), H=Δh, T=Δt and use maximum absolute norms on the core.
The complex equation gives ‖H‖ ≤ max(M,‖x‖). At an absolute peak of x,

    (A+B+m)‖x‖ ≤ A‖H‖ + B(M+‖T‖).

Thus ‖x‖ ≤ M+‖T‖, since a larger value contradicts the inequality even
at zero growth. At an absolute peak of T,

    (C+D+F+m)‖T‖ ≤ C(M+‖x‖).

Hence ‖T‖ ≤ qM and ‖H‖ ≤ (1+q)M. Both estimates are uniform in the
ADP and removal rates, even at zero growth. See
[sensor_mid and sensor_peak](lean/NetSlowCoreSensorPeak.lean).
Substitution forces M=0 under the stated test. The nodes and the sensor
bounds then determine all eight coordinates, so the core is a singleton.
