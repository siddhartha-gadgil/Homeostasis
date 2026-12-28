import NetSlowCoreAbundantParams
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


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

theorem AbundantPath.params_mem (u : AbundantPath P) (pl : 0 < L)
    (pt : 0 < transferTime u.rates u.regulator)
    (tl : 4*transferTime u.rates u.regulator ≤ transferLag u.rates u.regulator)
    (lag : transferLag u.rates u.regulator ≤ L) : u.params ∈ rateBox P L := by
  have w := u.exchange
  obtain ⟨s,a,b,e⟩ := transfer_params u.positive u.hr
  refine ⟨?_,w.a,w.b,w.c,w.cd,w.fi,w.oi,tl,b,e⟩
  obtain ⟨m,d0,d1,d2,d3,d4,_,d10⟩ := u.drift
  have bound (i) (h : u.rates i ≤ P) : u.rates i ∈ Icc (0:ℝ) (P+L) :=
    ⟨(u.positive i).le,h.trans (le_add_of_nonneg_right pl.le)⟩
  have unit := w.unit
  intro i
  fin_cases i
  · exact bound 0 d0
  · exact bound 1 d1
  · exact bound 2 d2
  · exact bound 3 d3
  · exact bound 4 d4
  · exact ⟨by change 0 ≤ transferLag u.rates u.regulator; linarith only [pt,tl],
      lag.trans (le_add_of_nonneg_left (zero_le_one.trans unit))⟩
  · exact ⟨pt.le,by change transferTime u.rates u.regulator ≤ P+L; linarith only [pt,tl,lag,unit]⟩
  · exact ⟨s,by change transferTime u.rates u.regulator*u.rates 7 ≤ P+L; linarith only [a,b,unit,pl]⟩
  · exact ⟨a,by change transferTime u.rates u.regulator*(u.rates 5*u.regulator) ≤ P+L; linarith only [s,b,unit,pl]⟩
  · exact ⟨u.hm,m.trans (le_add_of_nonneg_right pl.le)⟩
  exact bound 10 d10

theorem param_cluster [f.NeBot] (pw : 1 ≤ P)
    (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator) (hf : f ≤ atTop) :
    ∃ L > 0, ∃ q ∈ rateBox P L, ∃ g : Filter ℕ, g.NeBot ∧ g ≤ f ∧
      Tendsto (fun n => (p n).params) g (𝓝 q) := by
  obtain ⟨L,pl,run⟩ := abundant_reduction pw
  obtain ⟨A,_,test⟩ := run 1 zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_ge A
  let Q := fun n => (p n).params
  have ev : ∀ᶠ n in f, Q n ∈ rateBox P L := by
    filter_upwards [(eventually_ge_atTop N).filter_mono hf] with n hn
    let u := p n
    have a : A*u.sensor ≤ u.regulator :=
      (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.mpr hn)) u.he.le).trans (big n)
    obtain ⟨t,l,b,_⟩ := test u.positive u.exchange u.drift.2.2.2.2.2.2.2
      u.he u.hr u.hm u.threshold a u.failure
    exact u.params_mem pl t l b
  obtain ⟨q,hq,c⟩ := (rate_compact P L).exists_clusterPt (f := map Q f)
    (le_principal_iff.mpr (mem_map.mpr ev))
  refine ⟨L,pl,q,hq,f ⊓ comap Q (𝓝 q),?_,inf_le_left,tendsto_iff_comap.mpr inf_le_right⟩
  rw [ClusterPt,← Filter.push_pull',map_neBot_iff] at c
  rwa [inf_comm]

#print axioms AbundantPath.params_mem
#print axioms param_cluster
end
end GlobalEnvZ.Crossing.Net.SlowCore
