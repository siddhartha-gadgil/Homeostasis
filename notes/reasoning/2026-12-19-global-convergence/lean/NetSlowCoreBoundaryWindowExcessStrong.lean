import NetSlowCoreBoundaryWindowExcessOrdinary
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Excess
variable {q M : ℝ}

theorem free_output (h : Hyp k E R q) (hm : 0 ≤ m)
    (c : Core k m E R S) (st : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hu : u ∈ S) (big : q ≤ k 8*E) : u 6 ≤ 27*E/20 := by
  have hk := h.hk
  have z := h.kinetic.choose_spec
  have br := Fast.branch z
  have hs : k 8 * β k * Growth.Y k = k 0 * ratio k := by
    have h1 := hk 1
    have h3 := hk 3
    have h4 := hk 4
    have h8 := hk 8
    have h9 := hk 9
    have h10 := hk 10
    unfold β Growth.Y envzACRValue ratio
    field_simp
  have gain : β k * Growth.Y k ≤ 1/8*(E/5) := by
    apply le_of_mul_le_mul_left _ (hk 8)
    linarith only [hs,z.release,big,mul_le_mul_of_nonneg_left br.1 (hk 0).le]
  have r := Window.reserve hk h.sensor hm c st (by norm_num) (by linarith [br.2])
    (div_nonneg h.sensor.le (by norm_num)) gain hu
  have t : 0 ≤ 1-τ k := by
    rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  have tr : u 4+u 5+u 6+u 7 = R := congrFun (c.totals u hu) 1
  have n := c.nonneg _ hu
  linarith only [tr,r,n 5,n 7,n 3,mul_nonneg t (n 2),mul_le_mul_of_nonneg_right br.1 h.sensor.le]

set_option maxHeartbeats 1000000 in
theorem strong (h : Hyp k E R q) (hm : 0 ≤ m)
    (c : Core k m E R S) (st : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (r : Ref k m E R v) (hu : u ∈ S) (big : q ≤ k 8*E ∨ q ≤ m) :
    Pass k m v u (weights (1989/20)) := by
  have hk := h.hk
  have z := h.kinetic.choose_spec
  have n := c.nonneg _ hu
  intro i
  by_cases e : i = 2
  · subst i
    refine ⟨k 5*v 4,k 5*u 3,k 8*v 0,k 8*u 6,mul_nonneg (hk 5).le (n 3),
      (mul_pos (hk 8) (r.hp.1 0)).le,mul_nonneg (hk 8).le (n 6),
      by constructor <;> ring,?_⟩
    norm_num [cost,weights]
    linarith [z.hydro,z.phos,h.pq]
  by_cases a : i = 3
  · subst i
    obtain ⟨_,_,y,b⟩ := ref_bounds h hm r
    by_cases f : q ≤ m
    · refine ⟨k 5*v 4,k 5*u 3,k 8*u 0,k 8*v 6,mul_nonneg (hk 5).le (n 3),
        mul_nonneg (hk 8).le (n 0),(mul_pos (hk 8) (r.hp.1 6)).le,
        by constructor <;> ring,?_⟩
      norm_num [cost,weights]
      linarith only [mul_nonneg (hk 8).le (n 0),y,z.diss,z.phos,h.pq,f]
    refine ⟨k 5*v 4,k 5*u 3,k 8*v 0,k 8*u 6,mul_nonneg (hk 5).le (n 3),
      (mul_pos (hk 8) (r.hp.1 0)).le,mul_nonneg (hk 8).le (n 6),
      by constructor <;> ring,?_⟩
    have g := big.resolve_right f
    norm_num [cost,weights]
    linarith only [g,mul_le_mul_of_nonneg_left (free_output h hm c st hu g) (hk 8).le,
      mul_le_mul_of_nonneg_left (b (le_of_not_ge f)) (hk 8).le,z.diss,z.phos,h.pq,hm]
  exact ordinary h hm c st r hu (by norm_num : (1989:ℝ)/20 ≤ 110) i e a

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.strong
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
