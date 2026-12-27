import VariationColumns
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

def energy (c : ℝ) (z : Covector Species) := (total c z)^2

theorem continuous_total (c : ℝ) : Continuous (total c) := by unfold total; fun_prop

theorem energy_form (d : Projection) (c : ℝ) : d.Form (energy c) := by
  refine ⟨(continuous_total c).pow 2,?_,?_⟩
  · intro z
    unfold energy total
    rw [d.cut_apply _ (show envzCons p = 0 by simp [p]),
      d.cut_apply _ (show envzCons l = 0 by simp [l]),
      d.cut_apply _ (show envzCons r = 0 by simp [r]),
      d.cut_apply _ (show envzCons g = 0 by simp [g]),
      d.cut_apply _ (show envzCons (s c) = 0 by simp [s])]
  intro a z
  have eq : total c (a • z) = |a| * total c z := by simp [total,abs_mul,mul_add]
  rw [energy,energy,eq,mul_pow,sq_abs]

theorem face_rise {y : ℝ → Bundle} (N : Covector Species → ℝ) (v : Species)
    (touch : (y 0).2 v = N (y 0).2) (below : ∀ w : Covector Species, w v ≤ N w)
    (d : HasDerivAt y (coupled k m E R (y 0)) 0)
    (a : action k m E R (y 0) v < m*N (y 0).2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), N (y 0).2 < N (y s).2 := by
  have b := (ContinuousLinearMap.snd ℝ Species (Covector Species)).hasFDerivAt.comp_hasDerivAt 0 d
  have z : HasDerivAt (fun t => (y t).2 v)
      (-(y 0).2 (fderiv ℝ (velocity k m E R) (y 0).1 v)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 b
  have pos : 0 < -(y 0).2 (fderiv ℝ (velocity k m E R) (y 0).1 v) := by
    rw [action,touch] at a
    linarith
  have up := z.tendsto_slope_zero_right.eventually (lt_mem_nhds pos)
  have ps : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [up,ps] with t h ht
  simp only [zero_add,smul_eq_mul] at h
  rw [← touch]
  exact (sub_pos.mp (pos_of_mul_pos_right h (inv_pos.mpr ht).le)).trans_le (below _)

theorem increase (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (q : Model k E R (region m E R)) {u : Bundle}
    (hu : u.1 ∈ S) (ne : sensitive u.2)
    (rm : ∀ t, (q.liftFlow t u).2 (H-A) = 0)
    {c θ : ℝ} (cp : 0 ≤ c) (hc : c ≤ 1) (th : 0 ≤ θ)
    (e : θ*k 10 = k 10 - c*k 0) (fast : k 7*θ < k 0+m) :
    0 < total c u.2 ∧ energy c u.2 < energy c (q.liftFlow 1 u).2 := by
  let y := fun t s => q.liftFlow s (q.liftFlow t u)
  have eq (t) : y t 0 = q.liftFlow t u := q.lift_zero _
  have d (t) : HasDerivAt (y t) (coupled k m E R (y t 0)) 0 := by
    rw [eq]
    exact q.lift_deriv hm h (q.physical hm h hu t).1
  have link (t) : action k m E R (q.liftFlow t u) (H-A) = 0 := by
    have b := vanishes (H-A) (y := y t)
      (fun s => by unfold y; rw [← q.lift_add]; exact rm _) (d t)
    rwa [eq] at b
  have z := total_pos hk (rm 0) (link 0) (by rwa [q.lift_zero]) c
  let f := fun t => total c (q.liftFlow t u).2
  have cont : Continuous f := (continuous_total c).comp
    (q.lift_joint.comp (f := fun t => (t,u)) (continuous_id.prodMk continuous_const)).snd
  have step : f 0 < f 1 := by
    apply grows cont _ z
    intro t ht
    have pos := positive hk hm he hr h.1 _ (q.physical hm h hu t).1
    have v := balance hk hm (u := q.liftFlow t u) pos (rm t) (link t) cp hc th e fast ht
    have b := face_rise (total c) (face c (y t 0).2) (touch _ _) (below _ _) (d t) (by rw [eq]; exact v)
    rw [eq] at b
    filter_upwards [b] with s hs
    unfold f
    rw [add_comm t,q.lift_add]
    exact hs
  have p : 0 < total c u.2 := by simpa using z
  have lt : total c u.2 < total c (q.liftFlow 1 u).2 := by simpa [f] using step
  exact ⟨p,pow_lt_pow_left₀ lt p.le (by norm_num)⟩

#print axioms increase

end Removal
end Binding
end
end GlobalEnvZ.Variation
