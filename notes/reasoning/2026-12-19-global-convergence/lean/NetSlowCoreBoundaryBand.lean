import NetSlowCoreBoundaryRegion
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
theorem setpoint_cont (hk : ∀ i, 0 < k i) : ContinuousAt Growth.Y k := by
  have n := (mul_pos (mul_pos (mul_pos (hk 1) (add_pos (hk 3) (hk 4))) (hk 8)) (hk 10)).ne'
  unfold Growth.Y envzACRValue
  fun_prop (disch := assumption)

def width (q : Robust.Params) := max (q.2.1 / q.1 0) (q.2.2.2 / Growth.Y q.1 - 1)

theorem width_cont {q : Robust.Params} (h : legal q) : ContinuousAt width q := by
  have c : ContinuousAt (fun w : Robust.Params => Growth.Y w.1) q :=
    (setpoint_cont h.1).comp (f := Prod.fst) (x := q) continuous_fst.continuousAt
  unfold width
  have a := (h.1 0).ne'
  have b := (Growth.Y_pos h.1).ne'
  fun_prop (disch := assumption)

theorem outside {q : Robust.Params} (h : legal q)
    (out : q ∉ interior {u | safe u}) : 0 < width q := by
  rcases q with ⟨k,m,E,R⟩
  obtain ⟨hk,hm,he,hr⟩ := h
  by_contra! bad
  obtain ⟨a,b⟩ := max_le_iff.mp bad
  have z : m = 0 := le_antisymm (by simpa using (div_le_iff₀ (hk 0)).mp a) hm
  have l : R ≤ Growth.Y k := by
    simpa using (div_le_iff₀ (Growth.Y_pos hk)).mp (sub_nonpos.mp b)
  subst m
  exact out (mem_interior_iff_mem_nhds.mpr (moving_global hk he hr l))

theorem uniform_band {D : Set Robust.Params} (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ δ > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ}, (k,m,E,R) ∈ D →
      m < δ*k 0 → R < (1+δ)*Growth.Y k → (m = 0 → Growth.Y k < R) →
        Cut.ClassGlobal k m E R := by
  let A := D ∩ (interior {u | safe u})ᶜ
  have ca : IsCompact A := hc.inter_right isOpen_interior.isClosed_compl
  obtain ⟨δ,pd,low⟩ : ∃ δ > (0:ℝ), ∀ q ∈ A, δ ≤ width q := by
    by_cases ne : A.Nonempty
    · obtain ⟨q,hq,mq⟩ := ca.exists_isMinOn ne
        (show ContinuousOn width A from fun u hu => (width_cont (hv u hu.1)).continuousWithinAt)
      exact ⟨_,outside (hv q hq.1) hq.2,fun _ hu => mq hu⟩
    exact ⟨1,one_pos,fun q h => (ne ⟨q,h⟩).elim⟩
  refine ⟨δ,pd,?_⟩
  intro k m E R h a b s
  have hk : ∀ i, 0 < k i := (hv _ h).1
  have small : width (k,m,E,R) < δ := by
    apply max_lt ((div_lt_iff₀ (hk 0)).mpr a)
    exact sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact (div_lt_iff₀ (Growth.Y_pos hk)).mpr b)
  have i : ((k,m,E,R) : Robust.Params) ∈ interior {q | safe q} :=
    Classical.byContradiction fun n => small.not_ge (low _ ⟨h,n⟩)
  exact (show safe (k,m,E,R) from interior_subset i) (hv _ h) s

#print axioms outside
#print axioms uniform_band
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
