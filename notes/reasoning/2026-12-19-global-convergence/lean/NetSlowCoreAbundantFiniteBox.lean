import NetSlowCoreAbundantFiniteRange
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

theorem value_bound (u : AbundantPath P) (pb : 0 < B)
    (bound : ∀ z ∈ u.core, u.regulator-z 4 ≤ B*u.sensor)
    (hi : u.rates 8*u.sensor ≤ C) (i : Fin 11) :
    values u i ∈ Icc 0 (P+(1+B)*C) := by
  have pc := (mul_pos (u.positive 8) u.he).trans_le hi
  have pp := zero_lt_one.trans_le u.exchange.unit
  have d : u.rates 8*((1+B)*u.sensor) ≤ P+(1+B)*C := by
    linarith only [pp,hi,mul_le_mul_of_nonneg_left hi pb.le]
  have g (j : Fin 8) :
      u.rates 8*(if j = 4 then u.regulator-u.ref j else u.ref j) ∈ Icc 0 (P+(1+B)*C) := by
    have s := size_bound u bound _ u.included j
    exact ⟨mul_nonneg (u.positive 8).le s.1,(mul_le_mul_of_nonneg_left s.2 (u.positive 8).le).trans d⟩
  fin_cases i
  · exact g 0
  · exact g 1
  · exact g 2
  · exact g 3
  · exact g 4
  · exact g 5
  · exact g 6
  · exact g 7
  · exact ⟨(mul_pos (u.positive 8) u.he).le,
      hi.trans (by linarith only [pp,mul_pos pb pc])⟩
  · exact ⟨(u.positive 9).le,u.drift.2.2.2.2.2.2.1.trans (le_add_of_nonneg_right (by positivity))⟩
  exact ⟨(mul_pos (u.positive 8) u.pos).le,
    (mul_le_mul_of_nonneg_left (scale_bound u bound) (u.positive 8).le).trans d⟩

theorem value_cluster [f.NeBot] (pw : 1 ≤ P)
    (high : ∀ n, (p n).rates 8*(p n).sensor ≤ C) :
    ∃ v : Fin 11 → ℝ, (∀ i, 0 ≤ v i) ∧ 0 < v 8 ∧ ∃ g : Filter ℕ, g.NeBot ∧ g ≤ f ∧
      Tendsto (fun n => values (p n)) g (𝓝 v) := by
  obtain ⟨B,pb,free⟩ := abundant_free pw
  obtain ⟨a,pa,axes⟩ := uniform_axes pw
  let Q := fun n => values (p n)
  have bd (n : ℕ) (i) : Q n i ∈ Icc 0 (P+(1+B)*C) := by
    let u := p n
    have h := (free u.positive u.exchange u.drift.2.2.2.2.2.2.2 u.he u.hr u.hm
      u.threshold u.failure).2 _ u.invariant u.admissible
    exact value_bound u pb h (high n) i
  have k : IsCompact (univ.pi fun _ : Fin 11 => Icc (0:ℝ) (P+(1+B)*C)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨v,hv,c⟩ := k.exists_clusterPt (f := map Q f)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n i _ => bd n i)))
  let g := f ⊓ comap Q (𝓝 v)
  have ng : g.NeBot := by
    rw [ClusterPt,← Filter.push_pull',map_neBot_iff] at c
    unfold g
    rwa [inf_comm]
  have tq : Tendsto Q g (𝓝 v) := tendsto_iff_comap.mpr inf_le_right
  have pp := zero_lt_one.trans_le pw
  refine ⟨v,fun i => (hv i trivial).1,lt_of_lt_of_le (div_pos pa pp) ?_,g,ng,inf_le_left,tq⟩
  apply ge_of_tendsto (tendsto_pi_nhds.mp tq 8)
  apply Eventually.of_forall
  intro n
  let u := p n
  have e := u.exchange
  have low : a*(u.rates 9+u.rates 10) ≤ u.rates 8*min u.sensor u.regulator :=
    le_of_not_gt fun h => u.failure (axes u.positive e u.drift.2.2.2.2.2.2.2 u.he u.hr u.hm u.threshold h)
  change a/P ≤ u.rates 8*u.sensor
  rw [div_le_iff₀ pp]
  have h := low.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (u.positive 8).le)
  linarith only [mul_le_mul_of_nonneg_right h pp.le,mul_le_mul_of_nonneg_left e.oi pa.le,
    mul_pos (mul_pos pa pp) (u.positive 9)]

#print axioms value_bound
#print axioms value_cluster
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
