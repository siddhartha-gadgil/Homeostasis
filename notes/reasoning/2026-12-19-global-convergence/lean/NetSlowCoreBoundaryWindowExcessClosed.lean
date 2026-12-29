import NetSlowCoreBoundaryWindowExcessForm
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

def Balance (k : Nine.Rates) (m E R : ℝ) (S : Set Species) (v : Species) :=
  ∃ δ a b g n : ℝ, δ ∈ Icc 0 2 ∧ a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ g ∈ Icc 0 1 ∧
    n ∈ Icc 0 (1/20) ∧ δ ≤ 21/20 ∧ b ≤ a ∧ ∀ z ∈ S,
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < A+B+m ∧
      B = δ*k 8*z 0 ∧ (z 3 ≤ v 4 → A ≤ k 4) ∧
      A*(z 4-v 4)-B*(z 6-v 6)+m*coord (z-v) 2 = form δ a b g n (velocity k m E R z)

theorem closed_ratio (hk : ∀ i, 0 < k i) (f : ratio k ≤ 1/40) (he : 0 < E) (c : Core k 0 E R S)
    (st : ∀ z ∈ S, 0 < Critical.W k z) (r : Ref k 0 E R v) :
    Balance k 0 E R S v := by
  obtain ⟨a,t,b,l⟩ := Critical.coeff hk
  have b1 : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have t1 : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  refine ⟨β k,0,0,1-τ k,ratio k,⟨b.le,by linarith⟩,by norm_num,by norm_num,
    ⟨by linarith,by linarith⟩,⟨a.le,by linarith [f]⟩,by linarith,le_rfl,?_⟩
  intro z hz
  have drift (x : Species) :
      form (β k) 0 0 (1-τ k) (ratio k) (velocity k 0 E R x) =
      -(k 8*β k*x 0*(x 6-Growth.Y k)) := by
    have w := Critical.drift (m := 0) (E := E) (R := R) hk x
    simp [form,Critical.W,velocity,envz_field] at w ⊢
    linarith only [w]
  have av := drift v
  rw [show velocity k 0 E R v = 0 from funext r.hp.2] at av
  have out : v 6 = Growth.Y k := by
    have ne := (mul_pos l (r.hp.1 0)).ne'
    simpa [form,ne,(hk 8).ne',b.ne',(r.hp.1 0).ne',sub_eq_zero] using av
  have pos := mul_pos l (Core.adp hk he c z hz (st z hz))
  refine ⟨0,k 8*β k*z 0,le_rfl,pos.le,by simpa using pos,by ring,fun _ => (hk 4).le,?_⟩
  rw [drift,out]
  ring

theorem closed (h : Fast.Comparisons k q) (he : 0 < E) (c : Core k 0 E R S)
    (st : ∀ z ∈ S, 0 < Critical.W k z) (r : Ref k 0 E R v) :
    Balance k 0 E R S v := by
  exact closed_ratio h.pos (Fast.ratio_le h) he c st r

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.closed
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
