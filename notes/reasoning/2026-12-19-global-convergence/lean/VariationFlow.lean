import AreaReturn
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
abbrev Space := ℝ × Species

def extended (k : Nine.Rates) (E R : ℝ) (w : Space) : Space :=
  (0,velocity k w.1 E R w.2)

theorem smooth (k : Nine.Rates) (E R : ℝ) : ContDiff ℝ 2 (extended k E R) := by
  unfold extended
  apply contDiff_const.prodMk
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [velocity,envz_field] <;> fun_prop

structure Model (k : Nine.Rates) (E R : ℝ) (K : Set Space) where
  field : Space → Space
  L : NNReal
  lip : LipschitzWith L field
  reg : ContDiff ℝ 2 field
  fixed : ∀ x, (field x).1 = 0
  agrees : ∀ x ∈ K, field =ᶠ[𝓝 x] extended k E R

variable {K : Set Space}

theorem model (k : Nine.Rates) (E R : ℝ) (hc : IsCompact K) :
    Nonempty (Model k E R K) := by
  obtain ⟨f,df,_,one,compact,_⟩ := hc.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  have sm : ContDiff ℝ 2 (f • extended k E R) :=
    (df.of_le (by norm_cast)).smul (smooth k E R)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact.smul_right sm (by norm_num)
  refine ⟨⟨_,L,hL,sm,?_,?_⟩⟩
  · intro x; simp [extended]
  intro x hx
  filter_upwards [one x hx] with z hz
  simp [hz]

namespace Model
variable (q : Model k E R K)

def flow := flowOfLipschitz q.field q.lip

theorem regular : ContDiff ℝ 2 (Function.uncurry q.flow) := by
  convert contDiff_flowOfLipschitz 1 q.field q.lip (by convert q.reg using 1; norm_num) using 1
  norm_num
  rfl

theorem orbit {z : ℝ → Species} (mem : ∀ t, (m,z t) ∈ K)
    (hd : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) (t : ℝ) :
    q.flow t (m,z 0) = (m,z t) := by
  symm
  apply eq_flowOfLipschitz q.lip (γ := fun s => (m,z s)) _ t
  intro s
  rw [(q.agrees _ (mem s)).eq_of_nhds]
  exact (hasDerivAt_const s m).prodMk (hd s)

def tangent (x v : Space) (t : ℝ) := fderiv ℝ (q.flow t) x v

theorem linearized {z : ℝ → Species} (mem : ∀ t, (m,z t) ∈ K)
    (hd : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) (v : Space) (t : ℝ) :
    HasDerivAt (q.tangent (m,z 0) v)
      (fderiv ℝ (extended k E R) (m,z t) (q.tangent (m,z 0) v t)) t := by
  have h := hasDerivAt_fderiv_flowOfLipschitz_apply q.lip
    (q.reg.of_le (by norm_num)) (m,z 0) v t
  change HasDerivAt (q.tangent (m,z 0) v)
    (fderiv ℝ q.field (q.flow t (m,z 0)) (q.tangent (m,z 0) v t)) t at h
  rw [q.orbit mem hd t,(q.agrees _ (mem t)).fderiv_eq] at h
  exact h

theorem growth (w : Space) (t : ℝ) : (q.flow t w).1 = w.1 := by
  have d (s : ℝ) : HasDerivAt (fun t => (q.flow t w).1) 0 s := by
    have a : HasDerivAt (fun t => (q.flow t w).1) (q.field (q.flow s w)).1 s :=
      (hasDerivAt_flowOfLipschitz q.lip w s).fst
    rw [q.fixed] at a
    exact a
  have eq := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0
  simpa using eq

#print axioms linearized
end Model
end
end GlobalEnvZ.Variation
