import NetSlowCoreBoundaryWindowLooseBalance
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Loose
open Excess
variable {q e M : ℝ} {w : Six}

def Top (k : Nine.Rates) (m E R : ℝ) (v u : Species) (w : Six) (M : ℝ) (i : Fin 6) :=
  |coord (u-v) i| = M*w i ∧ coord (velocity k m E R u) i = 0

def smallW : Six := ![23,21,100,108,28,2]
def largeW : Six := ![11,12,100,108,26,13]

theorem witness (d : Data k m E R q S v) (hx : x ∈ S) (ne : x ≠ v)
    (which : w = smallW ∨ w = largeW) :
    ∃ M, Bounds S v w M ∧ ∃ u ∈ S, ∃ i, Top k m E R v u w M i := by
  have pw : ∀ i, 0 < w i := by
    intro i
    rcases which with rfl|rfl <;> fin_cases i <;> norm_num [smallW,largeW]
  choose z hz s eq sign mag mx using fun i => peak d.core hx v i
  let b (i) := |coord (z i-v) i| / w i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have lim (u) (hu : u ∈ S) (j) : |coord (u-v) j| ≤ b i*w j :=
    (mx j _ hu).trans ((div_le_iff₀ (pw j)).mp (hi j (Finset.mem_univ j)))
  have pos : 0 < b i := by
    by_contra! n
    exact ne (separates (d.core.totals _ hx) d.ref.tv fun j =>
      abs_nonpos_iff.mp ((lim x hx j).trans (mul_nonpos_of_nonpos_of_nonneg n (pw j).le)))
  refine ⟨b i,⟨pos,lim,?_,?_,?_,?_,?_,?_,?_⟩,z i,hz i,i,
    by unfold b; rw [div_mul_cancel₀ _ (pw i).ne'],eq i⟩
  all_goals rcases which with rfl|rfl <;> norm_num [smallW,largeW]

set_option maxHeartbeats 1100000 in
theorem central (d : Data k m E R q S v) (b : Bounds S v w M) (hu : u ∈ S)
    (high : 25 < w 4) {i : Fin 6} (top : Top k m E R v u w M i) :
    i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 := by
  obtain ⟨t,e⟩ := top
  have g := controlled d b hu
  have h := removal d b hu
  refine ⟨?_,?_,?_⟩ <;> intro hi <;> subst i
  · rw [b.third] at t
    linarith only [g,t,b.pos]
  · rw [b.fourth] at t
    have f : coord (u-v) 3 = coord (u-v) 2+(u 7-v 7) := by simp [coord]
    rw [f] at t
    linarith only [t,g,h,abs_add_le (coord (u-v) 2) (u 7-v 7),b.pos]
  have f : (k 0+k 1+m)*coord (u-v) 4 =
      k 1*(coord (u-v) 1-coord (u-v) 5)+k 0*(u 7-v 7) := by
    have a := congrFun (d.core.totals u hu) 0
    have z := congrFun d.ref.tv 0
    have x := d.ref.hp.2 0
    have y := d.ref.hp.2 7
    simp [coord,velocity,envz_field,envzCons] at a z x y e ⊢
    linarith only [e,x,y,congrArg (fun t => k 1*t) a,congrArg (fun t => k 1*t) z]
  have p := d.hk 0
  have q := d.hk 1
  have l := (abs_sub _ _).trans (add_le_add (b.limits u hu 1) (b.limits u hu 5))
  have r := abs_add_le (k 1*(coord (u-v) 1-coord (u-v) 5)) (k 0*(u 7-v 7))
  rw [← f,abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (add_pos p q) d.hm),
    t,abs_mul,abs_of_pos q,abs_mul,abs_of_pos p] at r
  have hi := mul_lt_mul_of_pos_left high b.pos
  linarith only [r,mul_le_mul_of_nonneg_left h p.le,mul_le_mul_of_nonneg_left l q.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b.sum1 b.pos.le) q.le,
    mul_lt_mul_of_pos_left hi q,mul_lt_mul_of_pos_left hi p,
    mul_nonneg d.hm (mul_pos b.pos (show 0 < w 4 by linarith)).le,mul_pos p b.pos]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.central
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
