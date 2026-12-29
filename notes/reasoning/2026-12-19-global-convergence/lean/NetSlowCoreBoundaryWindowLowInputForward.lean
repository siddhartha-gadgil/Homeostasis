import NetSlowCoreBoundaryWindowLowInputDrive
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

variable {σ : ℝ}

def held (k : Nine.Rates) (x : Species) := x 3+(1-share k)*x 5

theorem held_rate (hk : ∀ i, 0 < k i) :
    held k (velocity k m E R x) = k 4*x 2-share k*k 5*x 3*x 4-m*held k x := by
  have b : share k*(k 6+k 7) = k 7 := div_mul_cancel₀ _ (add_pos (hk 6) (hk 7)).ne'
  simp [held,velocity,envz_field]
  linarith only [congrArg (fun t => t*x 5) b]

theorem held_deriv {f : ℝ → Species} {y : Species} (h : HasDerivAt f y 0) :
    HasDerivAt (fun t => held k (f t)) (held k y) 0 :=
  (hasDerivAt_pi.mp h 3).add ((hasDerivAt_pi.mp h 5).const_mul (1-share k))

theorem donor_deriv {f : ℝ → Species} {y : Species} (h : HasDerivAt f y 0) :
    HasDerivAt (fun t => donorStock k (f t)) (donorStock k y) 0 := by
  have j := hasDerivAt_pi.mp h
  exact (((held_deriv h).add ((j 2).const_mul (fraction k))).sub
    (((j 0).add (j 7)).const_mul (drive k/k 0))).add
    (((j 4).sub (j 3)).const_mul (drive k/k 10))

structure Dual (k : Nine.Rates) (m M η σ : ℝ) (S : Set Species) (v : Species) : Prop where
  pos : 0 < M
  sp : 0 < σ
  sm : 4*η ≤ σ
  all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M
  small : ∀ z ∈ S, share k*k 5*z 3 ≤ η*(share k*k 5*v 4+drive k+m)
  c : ∀ z ∈ S, |z 5-v 5| ≤ η*M
  weak : drive k/k 10 ≤ η
  drive_small : drive k/k 0 ≤ η

theorem dual_error (hk : ∀ i, 0 < k i) (q : Dual k m M η σ S v) (hu : u ∈ S) :
    |held k u-held k v-(u 3-v 3)| ≤ η*M ∧
    |donorStock k u-donorStock k v-(held k u-held k v)-fraction k*(u 2-v 2)| ≤ 4*η*M := by
  obtain ⟨gp,_,_,_,j⟩ := drive_bounds hk
  have b := tiny_mul (show 1-share k ∈ Icc (0:ℝ) 1 from
    ⟨by linarith [j.2],by linarith [j.1]⟩) (q.c u hu)
  have t (i) := tiny_mul (show drive k/k 0 ∈ Icc (0:ℝ) η from
    ⟨(div_pos gp (hk 0)).le,q.drive_small⟩) (q.all u hu i)
  have w (i) := tiny_mul (show drive k/k 10 ∈ Icc (0:ℝ) η from
    ⟨(div_pos gp (hk 10)).le,q.weak⟩) (q.all u hu i)
  unfold donorStock held
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp b,abs_le.mp (t 0),abs_le.mp (t 7),abs_le.mp (w 3),abs_le.mp (w 4)]

theorem forward_peak (d : Assumptions k m E R η S v) (q : Dual k m M η σ S v)
    (hu : u ∈ S) (high : σ*M ≤ |u 3-v 3|) :
    ∃ z ∈ S, |u 3-v 3| ≤ |donorStock k z-donorStock k v|+6*η*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F:=held k)
    (by unfold held; fun_prop) (fun _ _ h => held_deriv h) v
  refine ⟨z,hz,?_⟩
  have ev : held k (velocity k m E R v) = 0 := by
    rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
    simp [held]
  rw [held_rate d.hk] at eq ev
  have j := mul_pos (div_pos (d.hk 7) (add_pos (d.hk 6) (d.hk 7))) (d.hk 5)
  change 0 < share k*k 5 at j
  have a := mul_pos j (d.ref.hp.1 4)
  have b := dual_error d.hk q hu
  have c := dual_error d.hk q hz
  have t := tiny_mul (show share k*k 5*z 3 ∈ Icc (0:ℝ) (η*(share k*k 5*v 4+drive k+m))
    from ⟨mul_nonneg j.le (d.core.nonneg _ hz 3),q.small z hz⟩) (q.all z hz 4)
  have g := drive_bounds d.hk
  have one : fraction k ≤ 1 := by linarith only [g.2.2.2.1.2,(Critical.coeff d.hk).2.1]
  have em := mul_pos d.ep q.pos
  have p := (drive_bounds d.hk).2.2.2.1.1
  have hi : 4*η*M ≤ |u 3-v 3| := (mul_le_mul_of_nonneg_right q.sm q.pos.le).trans high
  have near : |u 3-v 3| ≤ |held k z-held k v|+η*M := by
    rw [abs_le]
    constructor <;> linarith only [lim,abs_le.mp b.1,le_abs_self (held k u-held k v),
      neg_le_abs (held k u-held k v)]
  rcases le_total 0 (held k z-held k v) with h|h
  · rw [abs_of_nonneg h] at near
    have f : -(η*M) ≤ z 2-v 2 := by
      apply le_of_mul_le_mul_left _ (d.hk 4)
      linarith only [eq,ev,(abs_le.mp t).1,mul_le_mul_of_nonneg_right g.2.2.1 em.le,
        mul_le_mul_of_nonneg_left (show η*M ≤ held k z-held k v by linarith only [hi,near,em]) d.hm,
        mul_le_mul_of_nonneg_left (show η*M ≤ z 3-v 3 by linarith only [hi,near,abs_le.mp c.1,em]) a.le]
    linarith only [near,abs_le.mp c.2,mul_le_mul_of_nonneg_left f p,
      mul_le_mul_of_nonneg_right one em.le,le_abs_self (donorStock k z-donorStock k v)]
  rw [abs_of_nonpos h] at near
  have f : z 2-v 2 ≤ η*M := by
    apply le_of_mul_le_mul_left _ (d.hk 4)
    linarith only [eq,ev,(abs_le.mp t).2,mul_le_mul_of_nonneg_right g.2.2.1 em.le,
      mul_le_mul_of_nonneg_left (show held k z-held k v ≤ -(η*M) by linarith only [hi,near,em]) d.hm,
      mul_le_mul_of_nonneg_left (show z 3-v 3 ≤ -(η*M) by linarith only [hi,near,abs_le.mp c.1,em]) a.le]
  linarith only [near,abs_le.mp c.2,mul_le_mul_of_nonneg_left f p,
    mul_le_mul_of_nonneg_right one em.le,neg_le_abs (donorStock k z-donorStock k v)]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.forward_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
