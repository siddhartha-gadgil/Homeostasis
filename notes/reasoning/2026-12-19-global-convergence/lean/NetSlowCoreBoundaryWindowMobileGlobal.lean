import NetSlowCoreBoundaryWindowMobileSlow
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

theorem binding_free (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 7*E ≤ R ∨ Growth.Y k + 21/20*E + 3*(q+k 6*(q/k 7))/k 5 ≤ R)
    (a : 20*k 0 ≤ k 1) (B : 20*q ≤ k 1)
    (s : 2*k 2 ≤ k 3+k 4) (F : k 4 ≤ q)
    (J : 20*q ≤ k 7) (O : 20*q ≤ k 10) :
    Cut.ClassGlobal k m E R := by
  have h : Fast.Comparisons k q := ⟨hk,a,B,s,F,J,O⟩
  have hy : Growth.Y k < R := by
    have pos := div_pos (mul_pos (by norm_num : (0:ℝ)<3)
      (add_pos h.scale (mul_pos (hk 6) (div_pos h.scale (hk 7))))) (hk 5)
    rcases hr with big|fast <;> linarith
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have data : Data k m E R q S v := by
    refine ⟨foundation (standard h) hm he c st ⟨hp,tv⟩,hr.imp_right Or.inl,fun _ => Or.inr (Or.inl B),?_⟩
    intro z hz
    have n := c.nonneg _ hz
    have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (c.totals _ hz) 0
    have le : z 3 ≤ E := by linarith only [te,n 0,n 1,n 2,n 5,n 7]
    have res := spare (standard h) hm (v := v) (R := R) (E := E) ⟨hp,tv⟩
    have pos := div_pos (mul_pos (by norm_num : (0:ℝ)<3)
      (add_pos h.scale (mul_pos (hk 6) (div_pos h.scale (hk 7))))) (hk 5)
    rcases hr with big|big <;> linarith only [big,he,res,pos,le]
  rcases le_total (39*(q+k 6*(q/k 7))) (20*(k 5*v 4)) with fast|slow
  · exact (quick data hx fast).trans (quick data hu fast).symm
  exact (slow_rigid data hx slow).trans (slow_rigid data hu slow).symm

/-- A scale-free comparison of ADP and ATP exchange and the two catalytic exits. -/
theorem relative (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 7*E ≤ R) (adp : 20*max (k 0) (k 4) ≤ k 1)
    (atp : 2*k 2 ≤ k 3+k 4) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  exact binding_free hk hm he (Or.inl hr) (by linarith [le_max_left (k 0) (k 4)])
    (by linarith [le_max_right (k 0) (k 4)]) atp le_rfl j o

/-- The previous stronger capture assumption is also covered. -/
theorem compact_reserve (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 7*E ≤ R) (adp : 60*max (k 0) (k 4) ≤ k 1)
    (atp : 2*k 2 ≤ k 3+k 4) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    Cut.ClassGlobal k m E R :=
  relative hk hm he hr (by linarith [hk 1]) atp cat

theorem adaptive_reserve (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + min (7*E) (21/20*E+3*k 4*(k 6+k 7)/(k 5*k 7)) ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  apply binding_free hk hm he _ (by linarith [le_max_left (k 0) (k 4)])
    (by linarith [le_max_right (k 0) (k 4)]) atp le_rfl j o
  have id : 3*k 4*(k 6+k 7)/(k 5*k 7) = 3*(k 4+k 6*(k 4/k 7))/k 5 := by
    have a := hk 5
    have b := hk 7
    field_simp
    ring
  rw [id,min_def] at hr
  split at hr
  · exact Or.inl hr
  exact Or.inr (by linarith only [hr])

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.binding_free
#print axioms Rim.Window.Mobile.relative
#print axioms Rim.Window.Mobile.adaptive_reserve
#print axioms Rim.Window.Mobile.compact_reserve
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
