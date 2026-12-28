import NetSlowCoreAbundantFiniteReaction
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

theorem product (u : AbundantPath P) :
    (values u 9+u.params 10+u.params 9)*values u 7 = values u 0*values u 6 := by
  have h : velocity u.rates u.growth u.sensor u.regulator u.ref 7 = 0 := u.steady.2 7
  simp [velocity,envz_field,values,AbundantPath.params,pooledRates] at h ⊢
  linarith only [congrArg (fun z => u.rates 8*z) h]

theorem product_limit [f.NeBot]
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v)) :
    (v 9+q 10+q 9)*v 7 = v 0*v 6 := by
  have a := tendsto_pi_nhds.mp tr
  have b := tendsto_pi_nhds.mp tv
  exact tendsto_nhds_unique ((((b 9).add (a 10)).add (a 9)).mul (b 7))
    (((b 0).mul (b 6)).congr' (Eventually.of_forall fun n => (product (p n)).symm))

theorem positive [f.NeBot] (pw : 1 ≤ P)
    (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator) (hf : f ≤ atTop)
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v))
    (nv : ∀ i, 0 ≤ v i) (pe : 0 < v 8) (po : 0 < q 10) (nm : 0 ≤ q 9) :
    0 < v 0 := by
  obtain ⟨L,_,run⟩ := abundant_reduction pw
  obtain ⟨A,_,test⟩ := run (1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge A
  have a := tendsto_pi_nhds.mp tv
  have bound : v 8 ≤ inventoryLimit P L*(v 0+v 7) := by
    apply le_of_tendsto_of_tendsto (a 8) (((a 0).add (a 7)).const_mul _)
    filter_upwards [(eventually_ge_atTop N).filter_mono hf] with n hn
    let u := p n
    have b : A*u.sensor ≤ u.regulator :=
      (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.mpr hn)) u.he.le).trans (big n)
    obtain ⟨_,_,lag,_,r⟩ := test u.positive u.exchange u.drift.2.2.2.2.2.2.2
      u.he u.hr u.hm u.threshold b u.failure
    have res : u.regulator/2 ≤ u.ref 4 := by
      linarith only [(r _ u.invariant u.admissible u.ref u.included).1]
    have a' := steady_inventory u.positive u.hm u.hr u.exchange u.drift u.steady u.totals res lag
    change u.rates 8*u.sensor ≤ inventoryLimit P L*(u.rates 8*u.ref 0+u.rates 8*u.ref 7)
    linarith only [mul_le_mul_of_nonneg_left a' (u.positive 8).le]
  by_contra! h
  have z := le_antisymm h (nv 0)
  have b := product_limit tr tv
  rw [z,zero_mul] at b
  have d := (mul_eq_zero.mp b).resolve_left (by linarith only [nv 9,po,nm])
  rw [z,d,zero_add,mul_zero] at bound
  exact pe.not_ge bound

#print axioms positive
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
