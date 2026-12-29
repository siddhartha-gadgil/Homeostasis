import NetSlowCoreBoundaryWindowLowInputFloor
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

def shift (l : ℝ) (x : Species) := x 2-l*(x 0+x 7)

theorem ends (d : Assumptions k m E R η S v) (hu : u ∈ S) (l w : ℝ) (nw : w ≠ 0) :
    ∃ z ∈ S, shift l (velocity k m E R z) = 0 ∧ w*shift l u ≤ w*shift l z := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun t => w*shift l t) by unfold shift; fun_prop).continuousOn
  refine ⟨z,hz,?_,mx hu⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => w*shift l (f t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have e := loc.hasDerivAt_eq_zero (((j 2).sub (((j 0).add (j 7)).const_mul l)).const_mul w)
  rw [hf] at e
  exact (mul_eq_zero.mp e).resolve_left nw

theorem shift_id (d : Assumptions k m E R η S v) (hu : u ∈ S) {l : ℝ}
    (id : l*(k 0+k 1+m) = k 2) (z : shift l (velocity k m E R u) = 0) :
    (l*(k 0+m)+k 3+k 4+m)*u 2 = l*(k 0+m)*(E-u 3-u 5)-l*k 0*u 7 := by
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  simp [shift,velocity,envz_field] at z
  linarith only [z,congrArg (fun a => a*u 1) id,congrArg (fun a => l*(k 0+m)*a) te]

theorem excursion (d : Assumptions k m E R η S v) (g : Joint k E R ε)
    (hu : u ∈ S) (hx : x ∈ S) (top : ∀ z ∈ S, z 3+z 5 ≤ L) :
    u 2-x 2 ≤ L+3*ε*E/100 := by
  let l := k 2/(k 0+k 1+m)
  have hk := d.hk
  have a := add_pos_of_pos_of_nonneg (add_pos (hk 0) (hk 1)) d.hm
  have lp : 0 < l := div_pos (hk 2) a
  have id : l*(k 0+k 1+m) = k 2 := div_mul_cancel₀ _ a.ne'
  have cap : 100*l ≤ ε := by
    apply le_of_mul_le_mul_right _ a
    linarith only [id,g.capture,mul_pos g.pos (hk 1),mul_nonneg g.pos.le d.hm]
  obtain ⟨z,hz,ez,high⟩ := ends d hu l 1 one_ne_zero
  obtain ⟨y,hy,ey,low⟩ := ends d hx l (-1) (by norm_num)
  have n := d.core.nonneg z hz
  have ny := d.core.nonneg y hy
  have nx := d.core.nonneg x hx
  have nu := d.core.nonneg u hu
  have p := add_pos_of_pos_of_nonneg (hk 0) d.hm
  have j := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) d.hm
  have le : z 2-y 2 ≤ L+ε*E/100 := by
    apply le_of_mul_le_mul_left _ (add_pos (mul_pos lp p) j)
    have pp := mul_pos lp p
    have nn : 0 ≤ L := (add_nonneg (ny 3) (ny 5)).trans (top y hy)
    linarith only [shift_id d hz id ez,shift_id d hy id ey,
      mul_le_mul_of_nonneg_left (top y hy) pp.le,
      mul_nonneg pp.le (add_nonneg (n 3) (n 5)),mul_nonneg (mul_pos lp (hk 0)).le (n 7),
      mul_le_mul_of_nonneg_left (light d g hy) (mul_pos lp (hk 0)).le,
      mul_nonneg (mul_nonneg lp.le d.hm) (mul_pos g.pos d.he).le,
      mul_nonneg j.le nn,mul_pos j (mul_pos g.pos d.he)]
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  have ty : y 0+y 1+y 2+y 3+y 5+y 7 = E := congrFun (d.core.totals _ hy) 0
  simp only [shift] at high low
  linarith only [high,low,le,mul_nonneg lp.le (add_nonneg (n 0) (n 7)),
    mul_nonneg lp.le (add_nonneg (nx 0) (nx 7)),mul_le_mul_of_nonneg_right cap d.he.le,
    mul_le_mul_of_nonneg_left (show u 0+u 7 ≤ E by linarith [nu 1,nu 2,nu 3,nu 5]) lp.le,
    mul_le_mul_of_nonneg_left (show y 0+y 7 ≤ E by linarith [ny 1,ny 2,ny 3,ny 5]) lp.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.excursion
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
