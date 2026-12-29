import NetSlowCoreBoundaryWindowMobileTilt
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

def score (v : Species) (a b g n δ M σ l : ℝ) (x : Species) :=
  σ*(form l a b g n v-form l a b g n x)-|l-δ| *(2*M)

theorem select (c : Core k m E R S) (hu : u ∈ S) (v : Species)
    (a b g n δ M σ : ℝ) (ne : σ ≠ 0) :
    ∃ l ∈ ({0,δ,57/50} : Finset ℝ), ∃ z ∈ S,
      form l a b g n (velocity k m E R z) = 0 ∧
      ∀ j ∈ ({0,δ,57/50} : Finset ℝ), ∀ x ∈ S,
        score v a b g n δ M σ j x ≤ score v a b g n δ M σ l z := by
  let F := score v a b g n δ M σ
  choose y hy best using fun l : ℝ => c.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (F l) by unfold F score form; fun_prop).continuousOn
  obtain ⟨l,hl,h⟩ := Finset.exists_max_image ({0,δ,57/50} : Finset ℝ) (fun j => F j (y j))
    (by exact ⟨0,by simp⟩)
  refine ⟨l,hl,y l,hy l,?_,fun j hj _ hx => (best j hx).trans (h j hj)⟩
  obtain ⟨f,hf,mem,df⟩ := c.lift _ (hy l)
  have loc : IsLocalMax (fun t => F l (f t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact best l (mem t)
  have t (i) := hasDerivAt_pi.mp (df 0) i
  have dr : HasDerivAt (fun t => form l a b g n (f t))
      (form l a b g n (velocity k m E R (f 0))) 0 :=
    (((((((t 6).add (t 7)).add (t 3)).add (t 5)).sub ((t 7).const_mul l)).sub
      (((t 3).add (t 5)).const_mul a)).add ((t 5).const_mul b) |>.add ((t 2).const_mul g)).sub
      (((t 0).add (t 7)).const_mul n)
  have eq := loc.hasDerivAt_eq_zero (((dr.const_sub (form l a b g n v)).const_mul σ).sub_const
    (|l-δ| *(2*M)))
  simpa [hf,ne] using eq
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.select
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
