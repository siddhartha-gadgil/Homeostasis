import NetMoment
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

abbrev Lin := Species →L[ℝ] ℝ
def pick (i : Fin 8) : Lin := ContinuousLinearMap.proj i
def stock : Lin := pick 0 + pick 7
def mid : Lin := stock + pick 1
def total : Lin := mid + pick 2
def phos : Lin := pick 6 + pick 7

def dev (E R : ℝ) (p : Species) (L : Lin) : C(pool E R,ℝ) :=
  ⟨fun x => L (x.val-p), L.continuous.comp (continuous_subtypeVal.sub continuous_const)⟩

theorem moment (st : Stationary k m μ) (p : Species) (L : Lin) (f : Obs)
    (e : ∀ x : pool E R, f x = L (velocity k m E R x.val)) :
    avg μ (dev E R p L*f) = 0 := by
  let F := fun y : Species => (L (y-p))^2
  have c : ContDiff ℝ 1 F := by unfold F; fun_prop
  have d (x : pool E R) : rate k m E R F x.val = 2*((dev E R p L*f : Obs) x) := by
    have h : HasFDerivAt (fun y => L (y-p)) L x.val := by
      simpa only [map_sub] using (L.hasFDerivAt (x := x.val)).sub_const (L p)
    have df := h.mul h
    unfold rate
    rw [show F = (fun y => L (y-p))*(fun y => L (y-p)) by ext; simp [F,sq],df.fderiv]
    change _ = 2*(L (x.val-p)*f x)
    rw [e]
    simp; ring
  have z := st F c
  simp_rw [d] at z
  rw [integral_const_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem linear_balance (st : Stationary k m μ) (p : Species) (L : Lin) (g : Obs)
    (l : ∀ x : pool E R, g x = L (x.val-p)*L (velocity k m E R x.val)) :
    avg μ g = 0 := by
  let f : Obs := ⟨_,L.continuous.comp ((smooth_velocity k m E R).continuous.comp continuous_subtypeVal)⟩
  rw [show g = dev E R p L*f by ext x; exact l x]
  exact moment st p L f (fun _ => rfl)

#print axioms moment
end
end GlobalEnvZ.Crossing.Net
