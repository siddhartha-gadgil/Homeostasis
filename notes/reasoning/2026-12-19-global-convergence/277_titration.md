# Shape and pairing of EnvZ doses

At all positive rates and positive dilution, fix total OmpR and vary
total EnvZ. The positive equilibrium free OmpR-P concentration
increases strictly to a unique maximum and decreases strictly from
there. [DoseShape](lean/DoseShape.lean) gives the proof.

For a target y write $E=E_0+W/s$ with
$E_0=(U+Vy)f(y)g+my/k_8$ and $W=y+(U+Vy)f(y)$ in the notation
of the paper. The cost in total regulator is $C+A/s+Bs$.
For positive sensor doses, if both endpoint outputs are at least y,
each endpoint can produce y at cost at most the available regulator,
by strict increase of the required regulator at fixed sensor dose.
An intermediate dose corresponds to an intermediate s, so its cost
at y is strictly smaller by strict convexity. Thus the intermediate
output beats y. Applying this with the optimum as one endpoint
proves the two strict monotonicity statements.

At two distinct doses $L<U'$ giving the same target y,
the two ratios have product $A/B$ by subtraction of the costs.
Consequently
\[
 (L-E_0)(U'-E_0)=W^2 B/A.
\]
At fixed free output this product is independent of the regulator
total. A paired-dose experiment varying OmpR can therefore test the
predicted relationship without a direct measurement of the transfer
complex. It requires known or fitted kinetic parameters and equal
growth rates. The identity concerns free output, not total phosphorylation.

[AreaDose](lean/AreaDose.lean) proves the same strict shape and pairing
law for the long-time output of every nonnegative start, whenever
global stability holds across the titration. In particular this works
at the seven unit rates if any one of $J\le3/100$, $J+I\ge1/4$,
$m\ge1/54$ holds, with I here the transfer dissociation rate.
The equilibrium claim itself requires none of these restrictions.
