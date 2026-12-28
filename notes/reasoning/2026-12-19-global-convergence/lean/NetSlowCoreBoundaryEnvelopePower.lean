import NetSlowCoreBoundaryEnvelopeRatio
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Envelope
variable {ι : Type} [Fintype ι]

theorem net_negative (i : ι) (f : ι → ℝ) (M : ℝ)
    (cap : ∀ j, f j ≤ M) (hit : f i + (Fintype.card ι : ℝ)*M < 0) (p : 0 ≤ M) :
    ∑ j, f j < 0 := by
  classical
  let t := Finset.univ.erase i
  have a : ∑ j ∈ t, f j ≤ ∑ _j ∈ t, M := Finset.sum_le_sum fun j _ => cap j
  have b : ∑ _j ∈ t, M ≤ ∑ _j : ι, M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => p)
  have e := a.trans b
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i)]
  exact (add_le_add_left e _).trans_lt (by rwa [add_comm])

theorem power [Nonempty ι] {X : Type} [MetricSpace X] {K : Set X}
    (hc : IsCompact K) (w d : ι → X → ℝ) (cw : ∀ i, Continuous (w i))
    (cd : ∀ i, Continuous (d i)) (nw : ∀ x ∈ K, ∀ i, 0 ≤ w i x)
    (hit : ∀ x ∈ K, ∀ i, (∀ j, w j x ≤ w i x) → 0 < w i x ∧ d i x < 0) :
    ∃ n : ℕ, ∀ x ∈ K, ∑ i, w i x ^ n * d i x < 0 := by
  by_contra! h
  choose x mem high using h
  obtain ⟨y,hy,n,s,t⟩ := hc.tendsto_subseq mem
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ (fun j => w j y) Finset.univ_nonempty
  have m (j) : w j y ≤ w i y := mx j (Finset.mem_univ _)
  obtain ⟨pi,di⟩ := hit y hy i m
  let r := (Fintype.card ι : ℝ)
  have pr : 0 < r := by unfold r; positivity
  let ε := -d i y/(2*r)
  have pe : 0 < ε := div_pos (neg_pos.mpr di) (by positivity)
  have e : d i y < -(r*ε) := by
    unfold ε
    field_simp
    linarith
  have a (j) := (cw j).continuousAt.tendsto.comp t
  have b (j) := (cd j).continuousAt.tendsto.comp t
  have g : ∀ᶠ l in atTop, ∀ j,
      w j (x (n l)) ^ n l * d j (x (n l)) ≤ w i (x (n l)) ^ n l * ε := by
    apply eventually_all.mpr
    intro j
    apply fade (fun l => nw _ (mem (n l)) j) (fun l => nw _ (mem (n l)) i)
      s.tendsto_atTop (a j) (a i) (b j) pi _ pe
    exact (m j).lt_or_eq.imp_right fun eq => (hit y hy j (fun k => (m k).trans_eq eq.symm)).2
  obtain ⟨l,gl,hl,pl⟩ := (g.and (((b i).eventually (gt_mem_nhds e)).and
    ((a i).eventually (lt_mem_nhds pi)))).exists
  apply (high (n l)).not_gt
  apply net_negative i _ _ gl
  · have jj : d i (x (n l)) < -(r*ε) := hl
    have pj : 0 < w i (x (n l)) := pl
    unfold r at jj
    linarith only [mul_lt_mul_of_pos_left jj (pow_pos pj (n l))]
  exact mul_nonneg (pow_nonneg (nw _ (mem (n l)) i) _) pe.le

end Envelope
end Rim
#print axioms Rim.Envelope.power
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
