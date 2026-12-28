import NetSlowCoreBoundaryTiePriority
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
namespace Envelope
variable {ι : Type} [Fintype ι]

variable {W : ι → Pair → ℝ} {F : Pair → ℝ}

def guarded (k : Nine.Rates) (m E R : ℝ) (W : ι → Pair → ℝ) (weak : ι) (u : Pair) :=
  (∀ i, 0 ≤ W i u) ∧ (∃ i, 0 < W i u) ∧ ∀ i, (∀ j, W j u ≤ W i u) →
    fderiv ℝ (W i) u (areaField k m E R u) < 0 ∨
      (i = weak ∧ ∃ j, j ≠ weak ∧ W j u = W i u)

variable [Nonempty ι]

theorem guard_global (weak : ι) (a : ∀ i, AreaTest k m E R (W i))
    (b : ∀ i, Transverse.quadratic (W i)) (d : ∀ i, ContDiff ℝ 1 (W i))
    (test : ∀ {p z S}, Failure k m E R p z → Edge k m E R p S →
      ∀ u ∈ liftSet k m E R S, guarded k m E R W weak u) : safe (k,m,E,R) := by
  by_contra bad
  obtain ⟨p,z,fail⟩ := failure_iff.mp bad
  obtain ⟨S,H,law⟩ := dual fail
  have c := lift_compact (k := k) (m := m) (E := E) (R := R) H.minimal.1.1.compact
  have j := test fail H
  have cv := (smooth_velocity k m E R).continuous
  have cj := (smooth_velocity k m E R).continuous_fderiv (by norm_num)
  have ct : Continuous (areaField k m E R) :=
    (cv.comp continuous_fst).prodMk ((cj.comp continuous_fst).clm_apply continuous_snd)

  obtain ⟨l,pl,g⟩ := priority c W (fun i u => fderiv ℝ (W i) u (areaField k m E R u))
    (fun i => (d i).continuous) (fun i => ((d i).continuous_fderiv one_ne_zero).clm_apply ct)
    (fun u hu => (j u hu).1) (fun u hu => (j u hu).2.1) weak (fun u hu => (j u hu).2.2)
  let V (i : ι) (u : Pair) := l i * W i u
  have dv (i) : ContDiff ℝ 1 (V i) := contDiff_const.mul (d i)
  have av (i) : AreaTest k m E R (V i) :=
    ⟨(dv i).continuous,fun x => by simp [V,(a i).2.1], fun x v t => by simp only [V,(a i).2.2]⟩
  have bv (i) : Transverse.quadratic (V i) := by
    intro x v t
    change l i * W i (x,t • v) = t^2 * (l i * W i (x,v))
    rw [b i x v t]
    ring
  have drop (u) (hu : u ∈ liftSet k m E R S) : drops k m E R V u := by
    refine ⟨fun i => mul_nonneg (pl i).le ((j u hu).1 i),?_⟩
    intro i mx
    obtain ⟨p,neg⟩ := g u hu i mx
    refine ⟨p,?_⟩
    have e := ((d i).differentiable one_ne_zero u).hasFDerivAt.const_mul (l i)
    rw [show fderiv ℝ (V i) u = _ from e.fderiv]
    exact mul_neg_of_pos_of_neg (pl i) neg
  obtain ⟨n,h⟩ := power c V (fun i u => fderiv ℝ (V i) u (areaField k m E R u))
    (fun i => (dv i).continuous) (fun i => ((dv i).continuous_fderiv one_ne_zero).clm_apply ct)
    (fun u hu => (drop u hu).1) (fun u hu => (drop u hu).2)
  have pos (u) (hu : u ∈ liftSet k m E R S) : 0 < energy V n u :=
    positive n (drop u hu).1 (fun i mx => ((drop u hu).2 i mx).1)
  obtain ⟨L,cl,l⟩ := safe_log c (energy V n) (smooth dv n).continuous pos
  obtain ⟨u,hu,e⟩ := law (fun v => L (energy V n v) / (2*((n:ℝ)+1)))
    ((cl.comp (smooth dv n)).div_const _)
  rw [log_energy av bv dv n u (l u hu) (pos u hu)] at e
  have pD : 0 < speed k m E R u := size_pos (H.nonzero _ hu.1)
  exact e.not_gt (mul_neg_of_pos_of_neg (div_pos pD (mul_pos two_pos (pos u hu))) (h u hu))

end Envelope
end Rim
#print axioms Rim.Envelope.guard_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
