import NetSlowCoreBoundaryWindowExcessWeak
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

theorem global_excess (h : Hyp k E R q) (hm : 0 ≤ m) : Cut.ClassGlobal k m E R := by
  have hk := h.hk
  have he := h.sensor
  have hy : Growth.Y k < R := by linarith only [h.reserve,he]
  have hr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he hr (fun _ => hy)
  have r : Ref k m E R v := ⟨hp,tv⟩
  rcases le_total q (k 8*E) with fast|slow
  · apply Window.global hk he hr hm (fun _ => hy) tv (funext hp.2)
      (w := weights (1989/20)) (by intro i; fin_cases i <;> norm_num [weights])
    exact fun _ c st _ hu => strong h hm c st r hu (.inl fast)
  apply Cut.class_global hk he hr hm (fun _ => hy)
  intro S c st x hx u hu
  exact (weak_rigid h hm c st r slow hx).trans (weak_rigid h hm c st r slow hu).symm

theorem removal_free (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 6*E ≤ R) (b : 40*q ≤ k 5*(R-Growth.Y k))
    (a : k 0 ≤ q) (B : 20*q ≤ k 1) (C : k 2 ≤ q) (d : k 3+k 4 ≤ 3*q)
    (s : 2*k 2 ≤ k 3+k 4) (F : k 4 ≤ q) (I : k 6 ≤ q)
    (J : 20*q ≤ k 7) (N : k 9 ≤ 40*q) (O : 20*q ≤ k 10) :
    Cut.ClassGlobal k m E R := by
  apply global_excess (q := q) _ hm
  let e := max E (max (20*q/k 5) (20*q/k 8))
  have b1 : 20*q/k 5 ≤ e := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : 20*q/k 8 ≤ e := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨he,hr,b,e,hk,he.trans_le (le_max_left _ _),le_rfl,a,B,C,d,s,F,
    (div_le_iff₀' (hk 5)).mp b1,I,J,(div_le_iff₀' (hk 8)).mp b2,N,O⟩

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.removal_free
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
