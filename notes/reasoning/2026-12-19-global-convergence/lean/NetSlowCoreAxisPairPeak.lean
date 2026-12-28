import NetSlowCoreAxisPairScale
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


open Critical.Copy
variable {ν δ : ℝ}

abbrev PairIndex := (Copy.Row × Copy.Row) ⊕ Fin 3

def pairRead (k : Nine.Rates) (ν B : ℝ) (i : PairIndex) (z : Species) :=
  match i with
  | .inl j => Copy.lift k z j.1-Copy.lift k z j.2
  | .inr j => sensorRows ν (1/B) z j

def pairScore (k : Nine.Rates) (p ν B : ℝ) (i : PairIndex) (z : Species) :=
  pairRead k ν B i z ^ 2 - (Copy.D k z/p)^2

theorem pair_read_cont (k : Nine.Rates) (ν B : ℝ) (i : PairIndex) :
    Continuous (pairRead k ν B i) := by
  have c (j : Copy.Row) : Continuous (fun z => Copy.lift k z j) := by
    fin_cases j <;> norm_num [Copy.lift,Copy.H,Copy.A,Copy.Z,Copy.T] <;> fun_prop
  cases i with
  | inl j => exact (c j.1).sub (c j.2)
  | inr j =>
    change Continuous (fun z => sensorRows ν (1/B) z j)
    fin_cases j <;> norm_num [sensorRows] <;> fun_prop

theorem pair_read_neg (k : Nine.Rates) (ν B : ℝ) (i : PairIndex) (u v : Species) :
    pairRead k ν B i (v-u) = -pairRead k ν B i (u-v) := by
  cases i with
  | inl j =>
    change Copy.span k (v-u) j.1 j.2 = -Copy.span k (u-v) j.1 j.2
    rw [Copy.span_sub,Copy.span_sub]
    ring
  | inr j => fin_cases j <;> norm_num [pairRead,sensorRows] <;> ring

theorem pair_score_peak (k : Nine.Rates) (p ν B : ℝ) (hc : IsCompact S) (n : S.Nonempty) :
    ∃ i : PairIndex, ∃ u ∈ S, ∃ v ∈ S, 0 ≤ pairRead k ν B i (u-v) ∧
    ∀ j : PairIndex, ∀ x ∈ S, ∀ y ∈ S,
      pairScore k p ν B j (x-y) ≤ pairScore k p ν B i (u-v) := by
  have cont (i : PairIndex) : Continuous (fun z : Species × Species =>
      pairScore k p ν B i (z.1-z.2)) := by
    have d : Continuous (Copy.D k) := by
      unfold Copy.D Cut.total Copy.H Copy.A Copy.Z Copy.T
      fun_prop
    have b := pair_read_cont k ν B i
    unfold pairScore
    fun_prop
  choose z hz mx using fun i => (hc.prod hc).exists_isMaxOn (n.prod n) (cont i).continuousOn
  obtain ⟨i,top⟩ := Finite.exists_max (fun i => pairScore k p ν B i ((z i).1-(z i).2))
  let u := (z i).1
  let v := (z i).2
  have h (j) (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      pairScore k p ν B j (x-y) ≤ pairScore k p ν B i (u-v) :=
    (mx j (a := (x,y)) ⟨hx,hy⟩).trans (top j)
  rcases le_total 0 (pairRead k ν B i (u-v)) with a|a
  · exact ⟨i,u,(hz i).1,v,(hz i).2,a,h⟩
  have eq : pairScore k p ν B i (u-v) = pairScore k p ν B i (v-u) := by
    unfold pairScore
    rw [pair_read_neg k ν B i u v,Copy.D_sub,Copy.D_sub]
    ring
  exact ⟨i,v,(hz i).2,u,(hz i).1,by rw [pair_read_neg]; exact neg_nonneg.mpr a,
    fun j x hx y hy => (h j x hx y hy).trans_eq eq⟩

#print axioms pair_score_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore
