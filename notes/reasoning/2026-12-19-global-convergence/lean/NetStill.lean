import NetQuadratic
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

def flux (k : Nine.Rates) (m : ℝ) : Lin := k 7 • pick 5-k 10 • pick 7-m • phos

def flowObs (k : Nine.Rates) (m E R : ℝ) (L : Lin) : C(pool E R,ℝ) :=
  ⟨fun x => L (velocity k m E R x.val),
    L.continuous.comp ((smooth_velocity k m E R).continuous.comp continuous_subtypeVal)⟩

theorem still (st : Stationary k m μ) (hp : Growth.PositiveSteady k m E R p)
    (z : avg μ (dev E R p phos * dev E R p phos) ≤ 0) :
    (∫ x, (speed k m x.val)^2 ∂μ) ≤ 0 := by
  let P := dev E R p phos
  let S := dev E R p (flux k m)
  let W := flowObs k m E R (flux k m)
  have eq (x : pool E R) : S x = speed k m x.val := by
    have e : velocity k m E R p = 0 := funext hp.2
    have ee : V (velocity k m E R p) = 0 := by rw [e]; simp [V]
    rw [pooled] at ee
    change flux k m (x.val-p) = _
    rw [map_sub]
    change speed k m x.val - (net k p-m*V p) = _
    rw [ee,sub_zero]
  have pair : energy k m E R p (phos+flux k m) =
      energy k m E R p phos + energy k m E R p (flux k m) + P*W + S*S := by
    ext x
    have l : phos (velocity k m E R x.val) = S x := (pooled k m E R x.val).trans (eq x).symm
    change (P x+S x)*(phos (velocity k m E R x.val)+W x) =
      P x*phos (velocity k m E R x.val)+S x*W x+P x*W x+S x*S x
    rw [l]; ring
  have v := congrArg (avg μ) pair
  simp only [map_add,energy_zero st,zero_add] at v
  have zz : rms μ P = 0 := Real.sqrt_eq_zero_of_nonpos z
  have u := cs μ P (-W)
  rw [zz,zero_mul,mul_neg,map_neg] at u
  simp_rw [← eq,sq]
  change avg μ (S*S) ≤ 0
  linarith only [u,v]

theorem weak_quadratic (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Gains k m)
    (test : ∀ d e : ℝ, 0 ≤ d → 0 ≤ e →
      a.tc R*(b.donor d e)^2+a.th b R*(b.g*d+b.w/2*e)^2 ≤ a.first m*d^2+a.last m*e^2) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  apply pd.not_ge
  rw [← eq]
  apply still (μ := μ) st hp
  rw [rms_sq]
  apply nonpos_of_mul_nonpos_right _ hm
  linarith only [cost (μ := μ) st hk hm hr hp a b,
    test _ _ (rms_nn μ (dev E R p (pick 5))) (rms_nn μ (dev E R p (pick 7)))]

#print axioms still
#print axioms weak_quadratic
end
end GlobalEnvZ.Crossing.Net
