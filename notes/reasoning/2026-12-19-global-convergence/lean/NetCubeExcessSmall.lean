import NetCubeExcessLow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess
set_option maxHeartbeats 650000 in
theorem low_row (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) {e : ℝ} (cap : k 10/m ≤ 2*e)
    {b : Weights} (h : ∀ r y, 0 ≤ r → 0 ≤ y → r+y ≤ R →
      Profile.valid p b e (delivery p (k 10/m)) (Profile.supply p (k 10/m))
        (adp k m) (atp k m) r y) (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    V z*V v+chargeC k p*(z 5*v 5)+chargeH k p m e*(z 7*v 7)+(m/2)*(V z*V z)+
      priceX b k m*(X z*X v)+priceY b k m*(Y z*Y v)+b.u*(U z*U v) ≤ 0 := by
  intro z v
  have q : Chain k m 0 z v := by simpa using Net.shift k m E R 1 0 x p hp
  have nn : ∀ i, 0 ≤ x i := hx.1
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  obtain ⟨j,f,_,_⟩ := rates hk hm hp
  have w := h _ _ (nn 4) (nn 6) (by linarith only [rx,nn 5,nn 7]) (X z) (Y z) (U z) (z 5) (z 7)
  rw [j,f] at w
  have a := balance hk hm hp cap hx
  dsimp only at a
  rw [q.first,q.middle,q.last]
  have xrow := adp_row hk hm hp (X z) (Y z) (z 7)
  have yrow := atp_row hk hm hp (X z) (Y z) (U z) (z 5)
  unfold Profile.form at w
  rw [← xrow] at w
  unfold Profile.binding at a
  unfold priceX priceY
  rw [div_eq_mul_inv _ (k 0+m)] at w ⊢
  linarith only [a,mul_nonneg hm.le w,congrArg (fun u => b.y*Y z*u) yrow,
    congrArg (fun u => b.u*U z*u*(Y z-U z)) (mul_div_cancel₀ (k 4) hm.ne'),
    congrArg (fun u => b.u*U z*u*z 5) (mul_div_cancel₀ (k 7) hm.ne')]

#print axioms low_row

local notation "Obs" => C(pool E R,ℝ)

theorem low_stable (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {e : ℝ} (cap : k 10/m ≤ 2*e)
    {b : Weights} (h : ∀ r y, 0 ≤ r → 0 ≤ y → r+y ≤ R →
      Profile.valid p b e (delivery p (k 10/m)) (Profile.supply p (k 10/m))
        (adp k m) (atp k m) r y) : Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R p phos
  let f := energy k m E R p phos + chargeC k p • energy k m E R p (pick 5) +
    chargeH k p m e • energy k m E R p (pick 7) + (m/2) • (P*P) +
    priceX b k m • energy k m E R p stock + priceY b k m • energy k m E R p mid +
    b.u • energy k m E R p total
  have r : avg μ f ≤ avg μ 0 := below fun x => low_row hk hm hp cap h x.property
  unfold f at r
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at r
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right r (half_pos hm))


theorem small {b : ℝ} (pp : ∀ j, 0 < p j) (hb : p 3 ≤ b)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • raise p b))
    (t : Profile.test p (amount p) 40 Profile.weights)
    (u : Flat.test p (amount p) 40 Profile.weights) (cap : k 10 ≤ 80*m) :
    Robust.good (k,m,E,R) := by
  have h : s • raise p b = raise (s • p) (s*b) := by
    ext j; fin_cases j <;> simp [raise]
  rw [h] at hp
  have pos (j : Fin 8) : 0 < (s • p) j := mul_pos hs (pp j)
  have bound : (s • p) 3 ≤ s*b := mul_le_mul_of_nonneg_left hb hs.le
  have eq : amount (s • p) = R := by
    have q := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
    simpa [amount,envzCons,raise] using q
  have et : amount (s • p) = s*amount p := by simp [amount]; ring
  have wt := Profile.scale_test hs t
  have wu := Flat.scale_test hs u
  rw [← et] at wt wu
  have co : k 10/m ≤ 2*40 := (div_le_iff₀ hm).mpr (by linarith only [cap])
  apply low_stable hk hm he hr hp co
    (b := trim Profile.weights (extra (s • p) 1 (k 10/m) (s*b)))
  intro r y nr ny le
  obtain ⟨_,_,hl,hd⟩ := rates hk hm hp
  rw [← eq] at le
  exact low_test pos bound (div_pos (hk 10) hm) nr ny le wt wu co hl hd

#print axioms small
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
