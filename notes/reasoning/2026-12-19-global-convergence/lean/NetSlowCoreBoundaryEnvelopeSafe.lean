import NetSlowCoreBoundaryEnvelopeLog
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

variable [Nonempty ι] {W : ι → Pair → ℝ}

def drops (k : Nine.Rates) (m E R : ℝ) (W : ι → Pair → ℝ) (u : Pair) :=
  (∀ i, 0 ≤ W i u) ∧ ∀ i, (∀ j, W j u ≤ W i u) →
    0 < W i u ∧ fderiv ℝ (W i) u (areaField k m E R u) < 0

theorem safe_on_edge (a : ∀ i, AreaTest k m E R (W i))
    (b : ∀ i, Transverse.quadratic (W i)) (d : ∀ i, ContDiff ℝ 1 (W i))
    (test : ∀ {p z S}, Failure k m E R p z → Edge k m E R p S →
      ∀ u ∈ liftSet k m E R S, drops k m E R W u) : safe (k,m,E,R) := by
  by_contra bad
  obtain ⟨p,z,fail⟩ := failure_iff.mp bad
  obtain ⟨S,H,law⟩ := dual fail
  have c := lift_compact (k := k) (m := m) (E := E) (R := R) H.minimal.1.1.compact
  have j := test fail H
  have cv := (smooth_velocity k m E R).continuous
  have cj := (smooth_velocity k m E R).continuous_fderiv (by norm_num)
  have ct : Continuous (areaField k m E R) :=
    (cv.comp continuous_fst).prodMk ((cj.comp continuous_fst).clm_apply continuous_snd)
  obtain ⟨n,h⟩ := power c W (fun i u => fderiv ℝ (W i) u (areaField k m E R u))
    (fun i => (d i).continuous) (fun i => ((d i).continuous_fderiv one_ne_zero).clm_apply ct)
    (fun u hu => (j u hu).1) (fun u hu => (j u hu).2)
  have pos (u) (hu : u ∈ liftSet k m E R S) : 0 < energy W n u :=
    positive n (j u hu).1 (fun i mx => ((j u hu).2 i mx).1)
  obtain ⟨L,cl,l⟩ := safe_log c (energy W n) (smooth d n).continuous pos
  obtain ⟨u,hu,e⟩ := law (fun v => L (energy W n v) / (2*((n:ℝ)+1)))
    ((cl.comp (smooth d n)).div_const _)
  rw [log_energy a b d n u (l u hu) (pos u hu)] at e
  have pD : 0 < speed k m E R u := size_pos (H.nonzero _ hu.1)
  exact e.not_gt (mul_neg_of_pos_of_neg (div_pos pD (mul_pos two_pos (pos u hu))) (h u hu))

theorem moving (a : ∀ i, AreaTest k m E R (W i))
    (b : ∀ i, Transverse.quadratic (W i)) (d : ∀ i, ContDiff ℝ 1 (W i))
    (test : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      drops k m E R W u) : safe (k,m,E,R) := by
  apply safe_on_edge a b d
  intro p z S _ H u hu
  have c := H.minimal.1.1
  exact test _ ⟨⟨c.nonneg _ hu.1,c.totals _ hu.1⟩,hu.2⟩ (H.nonzero _ hu.1)

end Envelope
end Rim
#print axioms Rim.Envelope.safe_on_edge
#print axioms Rim.Envelope.moving
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
