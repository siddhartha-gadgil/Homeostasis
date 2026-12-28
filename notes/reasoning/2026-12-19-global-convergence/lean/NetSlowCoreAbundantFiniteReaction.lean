import NetSlowCoreAbundantFiniteBox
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

def reaction (q v : Fin 11 → ℝ) (z : Species) :=
  (v 6+v 10*z 6)*z 0+v 0*z 6-(v 9+q 10+q 9)*z 7

theorem reaction_cont :
    Continuous (fun w : (Fin 11 → ℝ) × (Fin 11 → ℝ) × Species =>
      reaction w.1 w.2.1 w.2.2) := by unfold reaction; fun_prop

theorem binding (u : AbundantPath P) (s : ℝ) :
    HasDerivAt (fun t => u.deviation t 7)
      (reaction u.params (values u) (u.deviation s)) s := by
  have d := (((hasDerivAt_pi.mp (u.deriv s) 7).sub_const (u.ref 7)).div_const u.scale)
  have a := u.steady.2 7
  change velocity u.rates u.growth u.sensor u.regulator u.ref 7 = 0 at a
  convert d using 1
  all_goals try rfl
  clear d
  simp [reaction,values,AbundantPath.deviation,AbundantPath.params,pooledRates,
    velocity,envz_field] at a ⊢
  have h := u.pos
  field_simp
  linarith only [a]

theorem binding_limit [f.NeBot] (hx : x ∈ pathBox P)
    (tx : ∀ s i, Tendsto (fun n => (p n).deviation s i) f (𝓝 (x s i)))
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v)) (t : ℝ) :
    HasDerivAt (fun s => x s 7) (reaction q v (x t)) t := by
  apply pass_derivative (f := f) (a := fun s => x s 7)
    (b := fun s => reaction q v (x s))
    (U := fun n s => (p n).deviation s 7)
    (V := fun n s => reaction (p n).params (values (p n)) ((p n).deviation s))
    (fun n s => binding (p n) s) (fun s => tx s 7)
  · have j := box_joint (X := fun n => (p n).deviation) (fun n => (p n).box) tx t
    have c : Tendsto (fun z : ℕ × ℝ => (p z.1).params) (f ×ˢ 𝓝 t) (𝓝 q) :=
      tr.comp tendsto_fst
    have b : Tendsto (fun z : ℕ × ℝ => values (p z.1)) (f ×ˢ 𝓝 t) (𝓝 v) :=
      tv.comp tendsto_fst
    have g := (reaction_cont.tendsto (q,v,x t)).comp (c.prodMk_nhds (b.prodMk_nhds j))
    simp only [Function.comp_def] at g
    exact g
  exact (reaction_cont.comp (f := fun s => (q,v,x s))
    (continuous_const.prodMk (continuous_const.prodMk (box_continuous hx)))).continuousAt

#print axioms binding_limit
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
