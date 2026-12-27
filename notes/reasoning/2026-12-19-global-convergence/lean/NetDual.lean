import NetExact
import VariationSeparate
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory Sensor
def rate (k : Nine.Rates) (m E R : ℝ) (F : Species → ℝ) (x : Species) :=
  fderiv ℝ F x (velocity k m E R x)

theorem rate_cont {F : Species → ℝ} (h : ContDiff ℝ 1 F) :
    Continuous (rate k m E R F) :=
  (h.continuous_fderiv (by norm_num)).clm_apply (smooth_velocity k m E R).continuous

def charges (k : Nine.Rates) (m E R δ : ℝ) : Submodule ℝ C(pool E R,ℝ) where
  carrier := {g | ∃ (F : Species → ℝ) (a : ℝ), ContDiff ℝ 1 F ∧
    ∀ x : pool E R, g x = rate k m E R F x+a*((speed k m x)^2-δ)}
  zero_mem' := by
    refine ⟨fun _ => 0,0,contDiff_const,?_⟩
    intro x; simp [rate]
  add_mem' := by
    rintro f g ⟨F,a,h,u⟩ ⟨G,b,l,v⟩
    refine ⟨fun x => F x+G x,a+b,h.add l,?_⟩
    intro x
    rw [add_apply,u,v]
    unfold rate
    rw [fderiv_fun_add (h.differentiable (by norm_num) _) (l.differentiable (by norm_num) _)]
    simp; ring
  smul_mem' := by
    rintro r f ⟨F,a,h,u⟩
    refine ⟨fun x => r • F x,r*a,by fun_prop,?_⟩
    intro x
    rw [smul_apply,u]
    unfold rate
    rw [fderiv_fun_const_smul (h.differentiable (by norm_num) _)]
    simp; ring

def Bound (k : Nine.Rates) (m E R δ : ℝ) :=
  ∀ F : Species → ℝ, ContDiff ℝ 1 F → ∃ x ∈ pool E R, rate k m E R F x+δ ≤ (speed k m x)^2

theorem zero_charge (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    {δ : ℝ} (pd : 0 ≤ δ) (b : Bound k m E R δ) :
    ∀ g ∈ charges k m E R δ, ∃ x, g x = 0 := by
  have pm : p ∈ pool E R := ⟨fun i => (hp.1 i).le,Critical.equilibrium_totals hm p hp.2⟩
  have pv : velocity k m E R p = 0 := funext hp.2
  have ps : speed k m p = 0 := by rw [speed,← pooled k m E R,pv]; simp [V]
  rintro g ⟨F,a,h,u⟩
  by_cases ha : a = 0
  · exact ⟨⟨p,pm⟩,by rw [u]; simp [rate,ha,pv]⟩
  let G := fun x => (-a⁻¹) • F x
  have hg : ContDiff ℝ 1 G := by unfold G; fun_prop
  obtain ⟨y,hy,dy⟩ := b G hg
  let L := fun x => (speed k m x)^2-(rate k m E R G x+δ)
  have cl : Continuous L := by
    have r : Continuous (rate k m E R G) := rate_cont hg
    unfold L speed net V
    fun_prop
  have lp : L p ≤ 0 := by simp [L,ps,rate,pv,pd]
  obtain ⟨x,hx,l⟩ := (pool_connected E R).intermediate_value pm hy cl.continuousOn
    (show (0:ℝ) ∈ Icc (L p) (L y) from ⟨lp,sub_nonneg.mpr dy⟩)
  refine ⟨⟨x,hx⟩,?_⟩
  rw [u]
  unfold L rate G at l
  rw [fderiv_fun_const_smul (h.differentiable (by norm_num) _)] at l
  change (speed k m x)^2-(-a⁻¹*rate k m E R F x+δ) = 0 at l
  change rate k m E R F x+a*((speed k m x)^2-δ) = 0
  field_simp at l
  linarith only [l]

#print axioms zero_charge
end
end GlobalEnvZ.Crossing.Net
