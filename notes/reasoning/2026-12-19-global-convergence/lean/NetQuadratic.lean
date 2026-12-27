import NetCost
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

def Dominates (a : Prices k p) (b : Gains k m) (R : ℝ) :=
  ∀ d e : ℝ, 0 ≤ d → 0 ≤ e → 0 < d^2+e^2 →
    a.tc R*(b.donor d e)^2+a.th b R*(b.g*d+b.w/2*e)^2 < a.first m*d^2+a.last m*e^2

theorem quadratic (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Gains k m)
    (test : Dominates a b R) : Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  let C := dev E R p (pick 5)
  let H := dev E R p (pick 7)
  let P := dev E R p phos
  have l := cost (μ := μ) st hk hm hr hp a b
  have z : rms μ C ^ 2 + rms μ H ^ 2 ≤ 0 := by
    by_contra! w
    linarith only [l,test _ _ (rms_nn μ C) (rms_nn μ H) w,
      mul_nonneg hm.le (sq_nonneg (rms μ P))]
  have c : rms μ C = 0 := by nlinarith [sq_nonneg (rms μ H)]
  have h : rms μ H = 0 := by nlinarith [sq_nonneg (rms μ C)]
  change m*rms μ P^2+a.first m*rms μ C^2+a.last m*rms μ H^2 ≤
    a.tc R*(b.donor (rms μ C) (rms μ H))^2+a.th b R*(b.g*rms μ C+b.w/2*rms μ H)^2 at l
  simp [c,h,Gains.donor] at l
  have v : rms μ P ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right l hm
  let S : Obs := k 7 • C-k 10 • H-m • P
  have sp (x : pool E R) : speed k m x.val = S x := by
    have e : velocity k m E R p = 0 := funext hp.2
    have ee : V (velocity k m E R p) = 0 := by rw [e]; simp [V]
    rw [pooled] at ee
    change speed k m x.val = k 7*(x.val-p) 5-k 10*(x.val-p) 7-m*V (x.val-p)
    simp [speed,net,V] at ee ⊢
    linarith only [ee]
  simp_rw [sp,sq] at eq
  change avg μ (S*S) = δ at eq
  have upper : avg μ (S*S) ≤ avg μ ((3*(k 7)^2) • (C*C)+(3*(k 10)^2) • (H*H)+
      (3*m^2) • (P*P)) := by
    apply below
    intro x
    simp only [S,mul_apply,sub_apply,add_apply,
      smul_apply,smul_eq_mul]
    linarith only [sq_nonneg (k 7*C x+k 10*H x),sq_nonneg (k 7*C x+m*P x),
      sq_nonneg (k 10*H x-m*P x)]
  rw [eq] at upper
  simp only [map_add,map_smul,smul_eq_mul,rms_sq,c,h] at upper
  linarith only [upper,pd,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) v]

#print axioms quadratic
end
end GlobalEnvZ.Crossing.Net
