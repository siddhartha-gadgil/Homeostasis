import NetSlowCoreAxisLogPoint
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



set_option maxHeartbeats 2200000 in
theorem log_compare {α : Type*} [TopologicalSpace α] {S : Set α}
    {p : Fin 4 → ℝ} {f g : α → Fin 4 → ℝ} {D d : α → ℝ} {δ : ℝ}
    (pp : 0 < P) (pc : 0 < c) (pl : 0 < L) (pd : 0 < δ)
    (pn : ∀ i, c ≤ p i) (pu : ∀ i, p i ≤ P)
    (hs : IsCompact S) (cf : ∀ i, ContinuousOn (fun x => f x i) S) (cd : ContinuousOn D S)
    (path : ∀ x ∈ S, ∃ y : ℝ → α, y 0 = x ∧ (∀ t, y t ∈ S) ∧
      HasDerivAt (fun t => D (y t)) (d x) 0 ∧
      ∀ i, HasDerivAt (fun t => f (y t) i) (g x i) 0)
    (pf : ∀ x ∈ S, ∀ i, 0 < f x i) (fu : ∀ x ∈ S, ∀ i, f x i ≤ 1)
    (pos : ∀ x ∈ S, 0 < D x) (top : ∀ x ∈ S, ∃ j, D x ≤ f x j)
    (rate : ∀ x ∈ S, d x ≤ L)
    (drift : ∀ x ∈ S, ∀ i j, chainEdge i j → c*(f x i/f x j)-L ≤ ∑ a, p a*(g x a/f x a))
    (x : α) (hx : x ∈ S) (i : Fin 4) (sm : f x i ≤ logCut P c L δ) : D x < δ := by
  have cont : ContinuousOn (fun z => logBarrier P (D z) p (f z)) S := by
    unfold logBarrier
    apply ContinuousOn.sub (continuousOn_const.mul (cd.log (fun z hz => (pos z hz).ne')))
    exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul
      ((cf j).log (fun z hz => (pf z hz j).ne')))
  obtain ⟨z,hz,mx⟩ := hs.exists_isMaxOn ⟨x,hx⟩ cont
  obtain ⟨y,hy,mem,hD,hf⟩ := path z hz
  have loc : IsLocalMax (fun t => logBarrier P (D (y t)) p (f (y t))) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hy]
    exact mx (mem t)
  have b := (hD.log (by simpa only [hy] using (pos z hz).ne')).const_mul (16*P)
  have a (j) := ((hf j).log (by simpa only [hy] using (pf z hz j).ne')).const_mul (p j)
  simp only [logBarrier,Fin.sum_univ_four] at loc
  have e := loc.hasDerivAt_eq_zero (b.sub ((((a 0).add (a 1)).add (a 2)).add (a 3)))
  simp only [hy] at e
  obtain ⟨j,hj⟩ := top z hz
  apply barrier_point pp pc pd pn (pf x hx) (fu x hx) _ i sm
  apply (show logBarrier P (D x) p (f x) ≤ logBarrier P (D z) p (f z) from mx hx).trans
  apply barrier_peak pp (pos z hz) (hj.trans (fu z hz j)) pc pl (fun a => pc.le.trans (pn a))
    pu (pf z hz) (top z hz) (rate z hz) (drift z hz)
  rw [Fin.sum_univ_four]
  exact sub_eq_zero.mp e

#print axioms log_compare

end
end GlobalEnvZ.Crossing.Net.SlowCore
