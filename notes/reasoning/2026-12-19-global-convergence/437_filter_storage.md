# Differential storage for the shifted transfer estimate

In the notation of [436](436_transfer_filter.md), let
$Z_F=Σα_i c_i F(X_i,X_i')/(ρA)+F(z,z')/ρ$ and $δ=η-σ$.
With $φ(x)=x\log x-x+1$, $I(x)=x'^2/x$ and the smooth G of
[435](435_smooth_filter.md), put
\[
 C=A Z_φ+δZ_I/2-δ\{ρzG(w/z)+A[(x-z)\log x-φ(x)+φ(z)]\}.
\]
Then [charge_bound](lean/NetSlowCoreAbundantFisherCharges.lean)
gives the differential upper bound
\[
 C'≤A(x-z)\log x+Aησ(I(x)-I(z))/2-δ\{I(x)+A(x-z)x'/x\}.
\]
At zero amplitude, replace entropy by half the square, information by
the squared speed, and the braced correction in C by $A(x-z)^2/2$.
The [quadratic version](lean/NetSlowCoreAbundantFisherCharges.lean)
gives the corresponding upper bound with log x replaced by x and
$x'/x$ by $x'$.

The next step is to subtract C from the binding storage in
[423](423_finite_entropy.md), replacing the coefficient of $-I(x)/2$
there by $ησ$. The two input balances are $D=A(x-z)$ and
$D'=A(x'-z')$. The same substitution in the quadratic binding
storage applies to the linearized system. The derivative estimates
here cover the transfer network only.
