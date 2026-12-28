import NetSlowCoreAbundantFinitePositive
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

theorem physical [f.NeBot]
    (tx : ∀ t i, Tendsto (fun n => (p n).deviation t i) f (𝓝 (x t i)))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v))
    (t : ℝ) (i : Fin 8) (hi : i ≠ 4) : 0 ≤ v (Fin.castLE (by decide : 8 ≤ 11) i) + v 10*x t i := by
  have b := tendsto_pi_nhds.mp tv
  apply ge_of_tendsto ((b (Fin.castLE (by decide : 8 ≤ 11) i)).add ((b 10).mul (tx t i)))
  apply Eventually.of_forall
  intro n
  let u := p n
  have r : values u (Fin.castLE (by decide : 8 ≤ 11) i) = u.rates 8*u.ref i := by
    fin_cases i <;> first | rfl | contradiction
  rw [r]
  change 0 ≤ u.rates 8*u.ref i+u.rates 8*u.scale*((u.path t i-u.ref i)/u.scale)
  rw [mul_assoc, mul_div_cancel₀ _ u.pos.ne']
  linarith only [mul_nonneg (u.positive 8).le (u.invariant.nonneg _ (u.mem t) i)]

structure System (P L : ℝ) (q v : Fin 11 → ℝ) (x : ℝ → Species) : Prop where
  rates : q ∈ rateBox P L
  box : x ∈ pathBox P
  totals : ∀ t, balanced (x t)
  rows : poolEquations q x
  nonneg : ∀ i, 0 ≤ v i
  adp : 0 < v 0
  product : (v 9+q 10+q 9)*v 7 = v 0*v 6
  physical : ∀ t (i : Fin 8), i ≠ 4 → 0 ≤ v (Fin.castLE (by decide : 8 ≤ 11) i) + v 10*x t i
  binding : ∀ t, HasDerivAt (fun s => x s 7) (reaction q v (x t)) t

theorem extract (pw : 1 ≤ P) {D₀ : AbundantTrial P → Prop}
    (esc : ∀ A : ℝ, ∃ u : AbundantTrial P, D₀ u ∧ A*u.sensor ≤ u.regulator ∧
      u.rates 8*u.sensor ≤ C) :
    ∃ (p : ℕ → AbundantPath P) (f : Filter ℕ) (L : ℝ) (q v : Fin 11 → ℝ) (x : ℝ → Species),
    (∀ n : ℕ, D₀ (p n).toAbundantTrial ∧ (n:ℝ)*(p n).sensor ≤ (p n).regulator ∧
      (p n).rates 8*(p n).sensor ≤ C) ∧
    f.NeBot ∧ f ≤ atTop ∧ 0 < L ∧ Tendsto (fun n => (p n).params) f (𝓝 q) ∧
    Tendsto (fun n => values (p n)) f (𝓝 v) ∧
    (∀ t i, Tendsto (fun n => (p n).deviation t i) f (𝓝 (x t i))) ∧ System P L q v x := by
  have step (n : ℕ) : ∃ u : AbundantPath P, D₀ u.toAbundantTrial ∧
      (n:ℝ)*u.sensor ≤ u.regulator ∧ u.rates 8*u.sensor ≤ C := by
    obtain ⟨a,b⟩ := esc n
    obtain ⟨u,rfl⟩ := a.realize
    exact ⟨u,b⟩
  choose p b using step
  have big := fun n => (b n).2.1
  obtain ⟨x,hx,f,nf,hf,tx⟩ := path_cluster (l := atTop) (X := fun n => (p n).deviation)
    (Eventually.of_forall fun n => (p n).box)
  obtain ⟨L,pl,q,hq,r,nr,rf,tr⟩ := param_cluster pw big hf
  obtain ⟨v,nv,pe,g,ng,gr,tv⟩ := value_cluster (f := r) (p := p) pw (fun n => (b n).2.2)
  have hg := gr.trans (rf.trans hf)
  have tend := fun t i => (tx t i).mono_left (gr.trans rf)
  have tq := tr.mono_left gr
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw hq
  exact ⟨p,g,L,q,v,x,b,ng,hg,pl,tq,tv,tend,hq,hx,balanced_limit tend,
    pool_limit pw big hg hx tend tq,nv,positive pw big hg tq tv nv pe po (hq.1 9).1,
    product_limit tq tv,physical tend tv,binding_limit hx tend tq tv⟩

#print axioms extract
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
