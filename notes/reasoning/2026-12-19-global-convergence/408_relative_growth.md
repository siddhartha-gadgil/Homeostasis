# A stability test using growth relative to removal

Fix the kinetic window W and any l>0. For sufficiently small
KE/(N+O), [relative_growth](lean/NetSlowCoreAxisRelative.lean)
proves global asymptotic stability whenever

    m ≥ l K β E,    β=O/(N+O).

This uses rates and total sensor dosage alone. KβE is the
pseudo-first-order rate scale obtained if all EnvZ were available
for removal, counting the undiluted fraction of productive exits.
The result allows the absolute growth rate to vanish with sensor
dosage. The cutoff depends on l and W.

For the proof take t=min(1/4,l/2). On failure,
[407](407_sensor_below.md) implies y*>(1−t)Y. By the set-point
bounds, low dosage also implies 4(1+ρ+β)E≤Y. For the critical
reading W₀ at equilibrium the [exact balance](lean/NetSlowCoreAxisBalance.lean)
gives

    m(E+R−W₀) = Kβ a*(Y−y*),
    E+R−W₀ ≥ y*−(1+ρ+β)E > Y/2.

Thus y*<Y and m<2t KβE. In particular
[sensor_localize](lean/NetSlowCoreAxisRelative.lean) forces every
remaining sequence of positive-growth failures at vanishing normalized
sensor dosage to satisfy y*/Y→1 from below and m/(KβE)→0.
This leaves the near-set-point and zero-growth problems in 125.
