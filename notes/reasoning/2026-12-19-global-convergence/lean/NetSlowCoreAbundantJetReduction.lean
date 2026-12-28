import NetSlowCoreAbundantJetOutput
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

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}

def coefficients (q v : Fin 11 → ℝ) (U V : ℝ) :=
  diagonal (left q v U V) (right q U V)

def positive (q v : Fin 11 → ℝ) (U V : ℝ) :=
  0 < coefficients q v U V 1 ∧ ∀ i, 0 ≤ coefficients q v U V i

theorem product_at {u : Fin 11 → ℝ} (pn : 0 ≤ u 9) (r : FilterRows q U V x X) (h : System P L q v x)
    (pw : 1 ≤ P) (w : Times q U V) (c : Chain x X) (e : ∀ z, X z 0 = lift q U V z)
    (t : ℝ) :
    evaluate (left q u U V) (X (x t))*evaluate (right q U V) (X (x t)) =
    ((u 9+q 10+q 9)*(factor q)^2)*
      ((x t 0+timeScale q u*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t) := by
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  have pk := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos pn po) (h.rates.1 9).1
  obtain ⟨a,y⟩ := smooth h w t
  obtain ⟨_,_,_,_,da,_,dy⟩ := degrees q U V
  have l := (r.sensor h w c).step_at c da (u 9+q 10+q 9) 1
    (a.hasDerivAt.const_mul (factor q))
  have b := ((r.output h pw w c e).der c dy t).unique (y.hasDerivAt.const_mul (factor q))
  rw [left,right,l,b]
  unfold timeScale
  field_simp

theorem product (r : FilterRows q U V x X) (h : System P L q v x)
    (pw : 1 ≤ P) (w : Times q U V) (c : Chain x X) (e : ∀ z, X z 0 = lift q U V z)
    (t : ℝ) :
    evaluate (left q v U V) (X (x t))*evaluate (right q U V) (X (x t)) =
    ((v 9+q 10+q 9)*(factor q)^2)*
      ((x t 0+timeScale q v*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t) :=
  product_at (h.nonneg 9) r h pw w c e t

theorem obstruction_at {u : Fin 11 → ℝ} (pn : 0 ≤ u 9) (sign : firstSign (timeScale q u) x) (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (w : Times q U V) :
    ¬ positive q u U V := by
  rintro ⟨pos,nn⟩
  obtain ⟨X,c,l,e,b⟩ := realize h pw w
  have r := filter_rows h w l b
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  have pk := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos pn po) (h.rates.1 9).1
  have pf := (denom_pos pw h.rates).1
  exact exclude_at sign h pw st c l b (p := left q u U V) (b := right q U V) pos nn
    (mul_pos pk (pow_pos pf 2)) (product_at pn r h pw w l e)

theorem obstruction (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (w : Times q U V) :
    ¬ positive q v U V :=
  obstruction_at (h.nonneg 9) (h.first_sign pw st) h pw st w

end PhaseJet
#print axioms PhaseJet.product
#print axioms PhaseJet.obstruction
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
