import VariationSlowRows
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

def massSq (a c : ℝ) (z : Covector Species) := mass a c z ^ 2

theorem mass_cont (a c : ℝ) : Continuous (mass a c) := by unfold mass; fun_prop

theorem mass_form (d : Projection) (a c : ℝ) : d.Form (massSq a c) := by
  refine ⟨(mass_cont a c).pow 2,?_,?_⟩
  · intro z
    unfold massSq mass
    rw [d.cut_apply _ (show envzCons p = 0 by simp [p]),
      d.cut_apply _ (show envzCons l = 0 by simp [l]),
      d.cut_apply _ (show envzCons r = 0 by simp [r]),
      d.cut_apply _ (show envzCons g = 0 by simp [g]),
      d.cut_apply _ (show envzCons (tilt c) = 0 by simp [tilt,j,p])]
  intro b z
  have eq : mass a c (b • z) = |b| * mass a c z := by simp [mass,abs_mul]; ring
  rw [massSq,massSq,eq,mul_pow,sq_abs]

theorem mass_touch (a c : ℝ) (z : Covector Species) : z (normal a c z) = mass a c z := by
  simp [normal,mass,mul_assoc,signed]

theorem mass_below {a c : ℝ} (al : a+c ≤ 1) (z w : Covector Species) : w (normal a c z) ≤ mass a c w := by
  simp only [normal,mass,map_add,map_smul,smul_eq_mul,mul_assoc]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (upper _ _) (by linarith)) (upper _ _))
    (upper _ _)) (upper _ _)) (upper _ _)

theorem slow_increase (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (q : Model k E R (region m E R)) {u : Bundle}
    (hu : u.1 ∈ S) (ne : sensitive u.2)
    (rm : ∀ t, (q.liftFlow t u).2 (H-A) = 0)
    (c : ℝ) (cp : 0 ≤ c) (al : k 0/k 10+c ≤ 1) (margin : k 7*c < k 0+m)
    (bound : (1-(k 0/k 10+c))*k 2 < k 3+k 4+m) :
    0 < mass (k 0/k 10) c u.2 ∧
    massSq (k 0/k 10) c u.2 < massSq (k 0/k 10) c (q.liftFlow 1 u).2 := by
  let a := k 0/k 10
  have ap : 0 < a := div_pos (hk _) (hk _)
  have e : a*k 10 = k 0 := div_mul_cancel₀ _ (hk _).ne'
  let y := fun t s => q.liftFlow s (q.liftFlow t u)
  have eq (t) : y t 0 = q.liftFlow t u := q.lift_zero _
  have d (t) : HasDerivAt (y t) (coupled k m E R (y t 0)) 0 := by
    rw [eq]
    exact q.lift_deriv hm h (q.physical hm h hu t).1
  have zero (v : Species) (hide : ∀ t, (q.liftFlow t u).2 v = 0) (t) :
      action k m E R (q.liftFlow t u) v = 0 := by
    have b := vanishes v (y := y t)
      (fun s => by unfold y; rw [← q.lift_add]; exact hide _) (d t)
    rwa [eq] at b
  have link := zero _ rm
  have dep (t) : (q.liftFlow t u).2 (U-a • p) = 0 := by
    have b := link t
    rw [(basic (rm t)).2.2.2.2.1,sub_eq_zero] at b
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    apply mul_left_cancel₀ (hk 10).ne'
    rw [b,← mul_assoc,mul_comm (k 10),e]
  have dep' := zero _ dep
  have z := total_pos hk (rm 0) (link 0) (by rwa [q.lift_zero]) 0
  have small := (size ap cp al (slow_rows (rm 0) hk a e (link 0) (dep' 0)).1).2.2
  let f := fun t => mass a c (q.liftFlow t u).2
  have z0 : 0 < f 0 := by unfold f; linarith only [z,small]
  have cont : Continuous f := (mass_cont a c).comp
    (q.lift_joint.comp (f := fun t => (t,u)) (continuous_id.prodMk continuous_const)).snd
  have step : f 0 < f 1 := by
    apply grows cont _ z0
    intro t ht
    have pos := positive hk hm he hr h.1 _ (q.physical hm h hu t).1
    have v := slow_balance hk hm (u := q.liftFlow t u) pos (rm t) (link t) a c ap cp al e (dep' t) margin bound ht
    have b := face_rise (mass a c) (normal a c (y t 0).2) (mass_touch _ _ _) (mass_below al _)
      (d t) (by rw [eq]; exact v)
    rw [eq] at b
    filter_upwards [b] with s hs
    unfold f
    rw [add_comm t,q.lift_add]
    exact hs
  have pos : 0 < mass a c u.2 := by simpa [f] using z0
  have lt : mass a c u.2 < mass a c (q.liftFlow 1 u).2 := by simpa [f] using step
  exact ⟨pos,pow_lt_pow_left₀ lt pos.le (by norm_num)⟩

#print axioms slow_increase

end Removal
end Binding
end
end GlobalEnvZ.Variation
