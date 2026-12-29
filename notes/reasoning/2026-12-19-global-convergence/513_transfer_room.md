# 513. Slow successful binding or excess regulator across all growth rates

[Theorem room_global](lean/NetSlowCoreBoundaryWindowLowInputRoomGlobal.lean).
Use P,T,Q,η as in 512. For positive rates and totals assume

    9Q ≤ B,    OP ≥ 1000,    1000 T η ≤ 1.

Either of the following suffices for global asymptotic stability at
all growth rates where a positive equilibrium exists.

    820 T J b R ≤ I+J,      or      R ≥ 6(Y+4E).

At positive dilution allow all nonnegative starts. At zero dilution
assume R>Y, start at the prescribed totals and exclude the absorbing
corner. Attraction is uniform on compact sets at fixed parameters.

The first alternative has no separate condition on the protein ratio.
It limits the rate bR times the probability J/(I+J) of successful
transfer before dissociation in the closed complex. The second is
relevant to regulator-rich systems, where substrate availability can
control transfer feedback even with very rapid binding. In particular
1000 T J ≤ 1 suffices for the speed test at every binding speed. The
excess condition requires room above the set point as well as above
the sensor total. It does not follow from a high OmpR to EnvZ ratio
alone. The constants are sufficient and have no experimental calibration.

[More generally](lean/NetSlowCoreBoundaryWindowLowInputAllTransfer.lean),
retain the alternative from 512 or use

    820 T J b R ≤ I+J+b max(0,R−Y−4E).

The two simple alternatives follow by splitting the minimum defining η.

## Using the transfer deviation on the invariant core

Here the deviation is a mathematical maximum, with no new observable
needed to apply the theorem. Take L=max J|Δc| on the core with
equilibrium adjoined. The [sensor bound](lean/NetSlowCoreBoundaryWindowLowInputFluxShape.lean)
improves to |ΔZ|≤20TL for the mobile pool Z. For a*≥8PL
this follows from the large-reserve estimate of 511 with dilution.
Otherwise mE+j*≤16L and the negative h deviation is at most h*.
At a positive h peak, a≤a*+PL. If y≤Y then KY≤(N+O)/1000
bounds h there. If y≥Y compare the load of 511 at this peak with
its maximum at z. At z, Z(z)≤17.5TL and y(z)≤Y+3Z(z).
Thus [h≤18TL](lean/NetSlowCoreBoundaryWindowLowInputFluxRead.lean)
at the peak. The remaining signed sensor comparisons give the claim.

At an [absolute transfer peak](lean/NetSlowCoreBoundaryWindowLowInputFluxPeak.lean)
write r for the free regulator concentration there. Then

    (I+J+br)L ≤ Jbr 20TL + Jbp* M,

where M is the maximum used in 512. Since y≤Y+3Z and c+h≤E,
r≥max(0,R−Y−4E). The general test implies 820 T J b R≤I+J+br.
Together with r≤R this gives 800 T R L≤p*M.
Thus [R|ΔZ|≤p*M/40](lean/NetSlowCoreBoundaryWindowLowInputFluxCross.lean),
exactly the comparison required in the two-output proof of 512.
