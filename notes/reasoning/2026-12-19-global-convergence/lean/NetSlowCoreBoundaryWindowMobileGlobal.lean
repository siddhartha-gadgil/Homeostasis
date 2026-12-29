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

theorem capture {A B : ℝ} (a : A ≤ q) (b : 20*q ≤ B) (h : 56*q ≤ B ∨ 5*A ≤ q) :
    56*A ≤ B ∧ 161*A+44*q ≤ 4*B := by
  rcases h with h|h <;> constructor <;> linarith

theorem binding_free (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 63*E ≤ R)
    (a : k 0 ≤ q) (B : 20*q ≤ k 1) (fast : 56*k 0 ≤ k 1 ∧ 161*k 0+44*q ≤ 4*k 1)
    (C : k 2 ≤ q) (d : k 3+k 4 ≤ 3*q)
    (s : 2*k 2 ≤ k 3+k 4) (F : k 4 ≤ q) (I : k 6 ≤ q)
    (J : 20*q ≤ k 7) (N : k 9 ≤ 40*q) (O : 20*q ≤ k 10) :
    Cut.ClassGlobal k m E R := by
  let e := max E (max (20*q/k 5) (20*q/k 8))
  have b1 : 20*q/k 5 ≤ e := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : 20*q/k 8 ≤ e := (le_max_right _ _).trans (le_max_right _ _)
  have h : Fast.Regime k e e q := ⟨hk,he.trans_le (le_max_left _ _),le_rfl,a,B,C,d,s,F,
    (div_le_iff₀' (hk 5)).mp b1,I,J,(div_le_iff₀' (hk 8)).mp b2,N,O⟩

  have hy : Growth.Y k < R := by linarith only [hr,he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have data := prepare h hm he hr fast c st (v := v) ⟨hp,tv⟩
  rcases le_total (3*q) (2*(k 5*v 4)) with fast|slow
  · exact (quick data hx fast).trans (quick data hu fast).symm
  exact (slow_rigid data hx slow).trans (slow_rigid data hu slow).symm

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.binding_free
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
