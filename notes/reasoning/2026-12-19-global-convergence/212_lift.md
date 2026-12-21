# 212. Stability at all EnvZ totals with unrestricted catalytic removal

Keep the notation and positive parameters of [210](210_capture.md).
For every E>0 the unique positive equilibrium attracts every nonnegative
start, uniformly on compact sets, and is Lyapunov stable if

    (2m+6B) k R ≤ m².

More generally it suffices that

    (2m+6B) k R (O+m) < m² (N+O+m).

See [uniform_global and filtered_global](../../../LeanTheory/Design/EnvZLiftedGlobal.lean).
These remove the extra kinetic hypotheses of [211](211_saturation.md)
at the cost of a different bound. The tests are complementary. In this
one the only kinetic inputs required are the effective rate B of ADP
binding to free EnvZ and the association constant k of OmpR-P with
ADP-bound EnvZ. The maximal pseudo-first-order association rate kR
must be below m/2, a restrictive requirement. The mathematical
conclusion does not establish this inequality in growing cells.

## Proof

On a complete trajectory introduce e satisfying s e=O H by integration
from the infinite past, with s=∂+m and H=Δh. Take the closure of
the lifted trajectory. Compactness and extraction of locally uniformly
convergent time translates give complete trajectories through every
point of this closure [in Lean](../../../LeanTheory/Design/EnvZLiftedCore.lean).
This permits differentiation at all absolute maxima. Put G=H+e,
L=max |G|. Then |e|≤OL/(O+m) since e'=OG−(O+m)e.

Add e to each of the five driven coordinates of 210, denoting the
new variables by bars. This cancels the common forcing −OH.
The transfer loss becomes j(e−d̄). Also allow a further shift
u=w̄_a+αβe. Then

    s u = A(w̄_z−u)+α[Aβe+(βO−A)H],
    s w̄_z = B(u−w̄_z)+CD/(D+F)(w̄ₜ−w̄_z)+q(v̄−w̄_z)−qβe.

See the [identities](../../../LeanTheory/Design/EnvZLiftedRows.lean).
If the bracket has absolute value at most Aa₀ and |βe|≤d₀, take
c≥L with mc≥q(a₀+d₀). A positive maximum excess above c
(c+αa₀ for u) contradicts dilution. With β=0 use a₀=2L,
d₀=0 and c=max(L,2qL/m). When 2q≥m, bound αX=w̄_z−w̄_a
directly. Otherwise |Δ(p+c_complex)|=|w̄ₜ−v̄|≤2L, so the
stock estimate of 210 applies. Either way

    m max |X| ≤ (2m+4B)L.

See [compare_rows and stock](../../../LeanTheory/Design/EnvZLiftedBounds.lean).

With β=A/O use a₀=d₀=AL/(O+m). Retaining dilution in the ATP
row and the transfer saturation of 211 gives

    m(max |v̄|−L) ≤ 2 qₘ R/(R+p*) AL/(O+m).

At equilibrium Aa*≤Bz* and qₘz*≤(O+m)(R+p*). Hence

    m a* (max |v̄|−L) ≤ 2 B R L.

See [shifted_transfer and pool](../../../LeanTheory/Design/EnvZLiftedTransfer.lean).
At a signed positive maximum G=L, the signed H is at least mL/(O+m).
The equation sG=ky(X−H)+ka*(v̄−G)−NH now yields

    m² (N+O+m) L ≤ (2m+6B) k R (O+m) L.

Thus L=0. The filter and all five rows vanish, giving the steady
state on each compact core. The existing compactness theorem gives
the asserted global conclusions.
