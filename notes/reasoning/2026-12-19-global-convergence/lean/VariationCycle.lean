import VariationBox
import Mathlib.Dynamics.PeriodicPts.Lemmas
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

def advance (n : ℝ) (w : Space) (x : Species) :=
  (q.flow (1+w.1) (n,x+w.2)).2

def join (n : ℝ) (x y : Species) (w v : Space) : Space :=
  (∑ i, velocity k m E R x i * w.2 i, y+v.2-q.advance n w x)

def residual (n : ℝ) (σ : Equiv.Perm ι) (x : ι → Species) (w : ι → Space) : ι → Space :=
  fun i => q.join n (x i) (x (σ i)) (w i) (w (σ i))

private theorem regular_row (F : ℝ × Space → Space) (c : ContDiff ℝ 2 F)
    (v x y : Species) (i j : ι) :
    ContDiff ℝ 2 (fun u : ℝ × (ι → Space) =>
      ((∑ l, v l * (u.2 i).2 l), y+(u.2 j).2 -
        (F (1+(u.2 i).1,u.1,x+(u.2 i).2)).2)) := by
  fun_prop

theorem smooth_residual (σ : Equiv.Perm ι) (x : ι → Species) :
    ContDiff ℝ 2 (fun u : ℝ × (ι → Space) => q.residual u.1 σ x u.2) := by
  apply contDiff_pi.mpr
  intro i
  exact regular_row _ q.regular (velocity k m E R (x i)) (x i) (x (σ i)) i (σ i)

theorem no_root {n : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (stable : Robust.good (k,n,E,R)) (σ : Equiv.Perm ι) (x : ι → Species) (w : ι → Space)
    (i : ι) (start : (n,x i+(w i).2) ∈ initial k m E R)
    (pos : ∀ j, 0 < 1+(w j).1) : q.residual n σ x w ≠ 0 := by
  intro root
  let y := fun j => (n,x j+(w j).2)
  have step (j) : q.flow (1+(w j).1) (y j) = y (σ j) := by
    have e := congrArg Prod.snd (congrFun root j)
    change x (σ j)+(w (σ j)).2-q.advance n (w j) (x j) = 0 at e
    exact Prod.ext (q.growth _ _) (sub_eq_zero.mp e).symm
  have chain (N : ℕ) : ∃ t > 0, q.flow t (y i) = y (σ^[N+1] i) := by
    induction N with
    | zero => exact ⟨_,pos i,step i⟩
    | succ N ih =>
      obtain ⟨t,ht,eq⟩ := ih
      refine ⟨1+(w (σ^[N+1] i)).1+t,add_pos (pos _) ht,?_⟩
      rw [q.flow.map_add,eq,step,Function.iterate_succ_apply' (σ : ι → ι) (N+1)]
  obtain ⟨N,pN,ret⟩ := σ.injective.mem_periodicPts i
  cases N with
  | zero => exact (lt_irrefl _ pN)
  | succ N =>
    obtain ⟨t,ht,e⟩ := chain N
    change (σ : ι → ι)^[N+1] i = i at ret
    rw [ret] at e
    exact q.no_period hk he hr stable start ht e

#print axioms smooth_residual
#print axioms no_root
end Model
end
end GlobalEnvZ.Variation
