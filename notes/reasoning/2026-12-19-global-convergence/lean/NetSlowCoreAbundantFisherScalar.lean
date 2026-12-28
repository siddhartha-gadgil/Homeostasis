import NetSlowCoreAbundantJetExitGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}


namespace Fisher
variable {u v w : ℝ}

def entropy (u : ℝ) := u*Real.log u-u+1
def correct (u : ℝ) := (u-1)^2/(u+2)
def slope (u : ℝ) := (u-1)*(u+5)/(u+2)^2

theorem correct_deriv (hu : 0 < u) : HasDerivAt correct (slope u) u := by
  have d := hasDerivAt_id' u
  convert (((d.sub_const 1).pow 2).div (d.add_const 2) (by dsimp; positivity)) using 1
  all_goals try rfl
  simp only [slope,Pi.pow_apply]
  field_simp
  ring

theorem entropy_lower (hu : 0 < u) : 3*correct u ≤ 2*entropy u := by
  let f := fun t => 2*entropy t-3*correct t
  let g := fun t => 2*Real.log t-3*slope t
  let h := fun (t : ℝ) => 2*(t-1)^2*(t+8)/(t*(t+2)^3)
  have df (t) (p : 0 < t) : HasDerivAt f (g t) t := by
    have d := hasDerivAt_id' t
    convert (((((d.mul (d.log p.ne')).sub d).add_const 1).const_mul 2).sub
      ((correct_deriv p).const_mul 3)) using 1
    all_goals try rfl
    simp only [g]
    field_simp
    ring
  have dg (t) (p : 0 < t) : HasDerivAt g (h t) t := by
    have d := hasDerivAt_id' t
    convert ((d.log p.ne').const_mul 2).sub
      ((((d.sub_const 1).mul (d.add_const 5)).div ((d.add_const 2).pow 2)
        (by dsimp; positivity)).const_mul 3) using 1
    all_goals try rfl
    simp only [h,Pi.pow_apply,Pi.mul_apply]
    field_simp
    ring
  have mono : MonotoneOn g (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
      (fun t p => (dg t p).continuousAt.continuousWithinAt)
      (fun t p => (dg t (interior_subset p)).differentiableAt.differentiableWithinAt)
    intro t p
    have pt : 0 < t := interior_subset p
    rw [(dg t pt).deriv]
    unfold h
    positivity
  have g1 : g 1 = 0 := by norm_num [g,slope]
  have f1 : f 1 = 0 := by norm_num [f,entropy,correct]
  rw [← sub_nonneg]
  change 0 ≤ f u
  rcases lt_trichotomy u 1 with lt|eq|gt
  · have d (t) (m : t ∈ Icc u 1) := df t (hu.trans_le m.1)
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g lt
      (fun t m => (d t m).continuousAt.continuousWithinAt) (fun t m => d t (Ioo_subset_Icc_self m))
    have s : g t ≤ g 1 := mono (hu.trans ht.1) (show (0:ℝ) < 1 by norm_num) ht.2.le
    have k := (eq_div_iff (sub_pos.mpr lt).ne').mp e
    linarith only [k,f1,mul_nonpos_of_nonpos_of_nonneg (s.trans g1.le) (sub_pos.mpr lt).le]
  · exact eq ▸ f1.ge
  have d (t) (m : t ∈ Icc 1 u) := df t (zero_lt_one.trans_le m.1)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g gt
    (fun t m => (d t m).continuousAt.continuousWithinAt) (fun t m => d t (Ioo_subset_Icc_self m))
  have s : g 1 ≤ g t := mono (show (0:ℝ) < 1 by norm_num) (zero_lt_one.trans ht.1) ht.1.le
  have k := (eq_div_iff (sub_pos.mpr gt).ne').mp e
  linarith only [k,f1,mul_nonneg (g1.ge.trans s) (sub_pos.mpr gt).le]

theorem correct_bounds (hu : 0 < u) :
    (u-1)^2 ≤ 2*entropy u + (u-1)*correct u ∧
    u*(slope u)^2 ≤ 2*entropy u := by
  have a := entropy_lower hu
  constructor
  · have e : (u-1)^2 = 3*correct u+(u-1)*correct u := by
      unfold correct
      field_simp
      ring
    exact e.le.trans (add_le_add_left a _)
  apply le_trans _ a
  have s : u*(u+5)^2 ≤ 3*(u+2)^3 := by
    linarith only [show 0 ≤ 2*u^3+8*u^2+11*u+24 by positivity]
  unfold slope correct
  field_simp
  linarith only [mul_le_mul_of_nonneg_left s (sq_nonneg (u-1))]

theorem filter_bound (hu : 0 < u) (ρ r : ℝ) :
    ρ^2*(u-1)^2 ≤ 3*ρ^2*entropy u + r^2/(2*u) +
      ρ*(ρ*(u-1)*correct u+slope u*r) := by
  obtain ⟨a,b⟩ := correct_bounds hu
  have y : -(ρ*slope u*r) ≤ ρ^2*entropy u + r^2/(2*u) := by
    field_simp
    linarith only [sq_nonneg (ρ*u*slope u+r),mul_le_mul_of_nonneg_left b
      (show 0 ≤ ρ^2*u by positivity)]
  linarith only [y,mul_le_mul_of_nonneg_left a (sq_nonneg ρ)]

end Fisher
#print axioms Fisher.filter_bound
#print axioms Fisher.entropy_lower
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
