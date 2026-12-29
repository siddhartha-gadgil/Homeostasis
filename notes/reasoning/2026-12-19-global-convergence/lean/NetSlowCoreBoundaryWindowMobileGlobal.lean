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
    (hr : Growth.Y k + 7*E ≤ R)
    (extra : Growth.Y k + 14*E ≤ R ∨ (60*k 0 ≤ k 1 ∧ 60*q ≤ k 1))
    (a : 20*k 0 ≤ k 1) (B : 20*q ≤ k 1)
    (s : 2*k 2 ≤ k 3+k 4) (F : k 4 ≤ q)
    (J : 20*q ≤ k 7) (O : 20*q ≤ k 10) :
    Cut.ClassGlobal k m E R := by
  have h : Fast.Comparisons k q := ⟨hk,a,B,s,F,J,O⟩
  have hy : Growth.Y k < R := by linarith only [hr,he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have data := prepare h hm he hr extra c st (v := v) ⟨hp,tv⟩
  rcases le_total (39*(q+k 6*(q/k 7))) (20*(k 5*v 4)) with fast|slow
  · exact (quick data hx fast).trans (quick data hu fast).symm
  exact (slow_rigid data hx slow).trans (slow_rigid data hu slow).symm

/-- A scale-free comparison of ADP and ATP exchange and the two catalytic exits. -/
theorem relative (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 14*E ≤ R) (adp : 20*max (k 0) (k 4) ≤ k 1)
    (atp : 2*k 2 ≤ k 3+k 4) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  exact binding_free hk hm he (by linarith only [hr,he]) (Or.inl hr) (by linarith [le_max_left (k 0) (k 4)])
    (by linarith [le_max_right (k 0) (k 4)]) atp le_rfl j o

theorem compact_reserve (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 7*E ≤ R) (adp : 60*max (k 0) (k 4) ≤ k 1)
    (atp : 2*k 2 ≤ k 3+k 4) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  have a : 60*k 0 ≤ k 1 := by linarith [le_max_left (k 0) (k 4)]
  have b : 60*k 4 ≤ k 1 := by linarith [le_max_right (k 0) (k 4)]
  exact binding_free hk hm he hr (Or.inr ⟨a,b⟩) (by linarith [hk 0])
    (by linarith [hk 4]) atp le_rfl j o

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.binding_free
#print axioms Rim.Window.Mobile.relative
#print axioms Rim.Window.Mobile.compact_reserve
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
