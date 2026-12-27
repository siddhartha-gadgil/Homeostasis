# Global stability at the seven equal rates

[AreaCenter.center](lean/AreaCenter.lean) proves global stability for
all positive growth rates and totals if $A=B=C=D=F=N=O$. The two
association rates and both exit rates of the transfer complex are
independently arbitrary and positive. Equality is dimensional.
[AreaPhysical](lean/AreaPhysical.lean) rescales the clock in all three
conclusions, including compact uniform attraction and Lyapunov stability.

With $F=1$, [FaceBands](lean/FaceBands.lean) certifies the last two
regions of the output cover. [FaceGlobal.fiftieth](lean/FaceGlobal.lean)
then supplies the case $J+I\ge 1/50$. If this fails then $J<1/50$,
covered by [276](276_six_minima.md). The actual assembly uses the
overlapping $J\le 3/100$ branch of [AreaDose](lean/AreaDose.lean).
Thus the conclusions of [277](277_titration.md) now hold throughout
the positive equal-rate family, even over a titration with unbounded
EnvZ dose. The predicted free output is independent of preparation.

At zero growth, center_global uses the closed theorem above $R=F/l$
with fixed totals and the boundary exclusion in Sensor.admissible.
The positive-growth conclusion allows any nonnegative initial state.
By [278](278_open.md), center_radius gives one perturbation tolerance
for any compact positive subset of the family. The uniform extension
in [151](151_output_cover.md) over unrestricted scales remains a
separate analytical argument.

Run `bash lean/check_chemical.sh --center` from this directory after
building the growth stability blocks. The checker regenerates the large
certificate modules locally and checks the axioms of the assembly.
