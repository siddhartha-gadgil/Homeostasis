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
variable {q e M : ℝ} {w : Six}

theorem binding_free (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 63*E ≤ R)
    (a : k 0 ≤ q) (B : 20*q ≤ k 1)
    (C : k 2 ≤ q)
    (s : 2*k 2 ≤ k 3+k 4) (F : k 4 ≤ q)
    (J : 20*q ≤ k 7) (O : 20*q ≤ k 10) :
    Cut.ClassGlobal k m E R := by
  let e := max E (max (20*q/k 5) (20*q/k 8))
  have b1 : 20*q/k 5 ≤ e := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : 20*q/k 8 ≤ e := (le_max_right _ _).trans (le_max_right _ _)
  have h : Fast.Regime k e e q (k 3+k 4) (k 9) (k 6) := ⟨hk,he.trans_le (le_max_left _ _),le_rfl,a,B,C,le_rfl,s,F,
    (div_le_iff₀' (hk 5)).mp b1,le_rfl,J,(div_le_iff₀' (hk 8)).mp b2,le_rfl,O⟩

  have hy : Growth.Y k < R := by linarith only [hr,he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have data := prepare h hm he hr c st (v := v) ⟨hp,tv⟩
  rcases le_total (17*(q+k 6*(q/k 7))) (10*(k 5*v 4)) with fast|slow
  · exact (quick data hx fast).trans (quick data hu fast).symm
  exact (slow_rigid data hx slow).trans (slow_rigid data hu slow).symm

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.binding_free
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
