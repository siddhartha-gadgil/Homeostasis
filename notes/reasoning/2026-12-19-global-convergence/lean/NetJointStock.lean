import NetAllCaptureBox
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

-- Retain the active sensor WeakCapture.mass in the minimum argument of Cut.acceptor.
theorem active (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (hS : Core k m E R S) (hb : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (x : Species) (hx : x ∈ S) :
    x 6 ≤ Growth.Y k + Cut.factor k * WeakCapture.mass x := by
  obtain ⟨z,hz,hmin⟩ := hS.compact.exists_isMinOn ⟨x,hx⟩ (continuous_W k).continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have der := W_deriv (k := k) g _ 0 (hasDerivAt_pi.mp (dg 0))
  rw [hg,Critical.drift hk] at der
  have hloc : IsLocalMin (fun t => Critical.W k (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmin (hcl t)
  have he := hloc.hasDerivAt_eq_zero der
  obtain ⟨ha,ht,hβ,hd⟩ := Critical.coeff hk
  have hs := Growth.Y_pos hk
  have hn := hS.nonneg z hz
  have hl : R - Growth.Y k ≤ Critical.W k z := by
    by_contra! h
    have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals z hz) 1
    have hy : Growth.Y k < z 6 := by
      linarith only [hr,h,(Critical.lower hk z hn).2,hn 0,hn 1,mul_nonneg ht.le (hn 2)]
    have hd' : 0 < E + R - Critical.W k z := by linarith
    rcases hm.eq_or_lt with e|e
    · subst m
      have hp := Core.adp hk hE hS z hz (hb rfl z hz)
      linarith only [he,mul_pos (mul_pos hd hp) (sub_pos.mpr hy)]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hd.le (hn 0))
      (sub_pos.mpr hy).le) (mul_pos e hd')).ne' he
  have hu : R - Growth.Y k ≤ Critical.W k x := hl.trans (hmin hx)
  have hx' := hS.nonneg x hx
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hτ : Critical.τ k ≤ 1 := by
    rw [Critical.τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  unfold Critical.W at hu
  unfold Cut.factor WeakCapture.mass
  linarith only [hu,hr,hx' 5,hx' 7,mul_nonneg hβ.le (hx' 0),
    mul_nonneg (add_pos ha hβ).le (add_nonneg (add_nonneg (hx' 1) (hx' 2)) (hx' 5)),
    mul_le_mul_of_nonneg_right hτ (hx' 2)]

def joint (b g d f l : ℝ) (x : Species) := WeakCapture.stock b g d f l x+f*x 6

theorem balance (hf : k 10*f=1) (hd : k 0*d=1)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*(l-f)=1) :
    joint b g d f l (velocity k m E R x) =
    (b+g)*m*E+(b+g+l)*k 5*x 3*x 4 - WeakCapture.mass x -
    k 6*(b+g+l)*x 5-m*joint b g d f l x := by
  simp [joint,WeakCapture.stock,WeakCapture.mass,velocity,envz_field]
  linear_combination -x 0*hd -x 1*hg -x 2*hb -x 7*hf -x 5*hl

#print axioms active
#print axioms balance
end JointStock
end
end GlobalEnvZ.Crossing.Net
