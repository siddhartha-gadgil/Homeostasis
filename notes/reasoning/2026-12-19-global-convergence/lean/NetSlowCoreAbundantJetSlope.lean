import NetSlowCoreAbundantJetBiology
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

namespace GrowthTest
variable {A B C D F N O m l k : ℝ}


theorem slope_nonneg {a b d r : ℝ} (h : ∀ n : ℝ, r ≤ n → n*d ≤ b+n*a) : d ≤ a := by
  by_contra! lt
  let n := max r ((b+1)/(d-a))
  have u : b+1 ≤ n*(d-a) := (div_le_iff₀ (sub_pos.mpr lt)).mp (le_max_right _ _)
  linarith only [u,h n (le_max_left _ _)]

def graphRight (q : Fin 11 → ℝ) (U V : ℝ) :=
  shift (lin 1 (Y₁ q U V) (-1) (A₁ q U V))

theorem affine_diag (p y : Vector) (z : p 6 = 0) (r m n : ℝ) (i : Fin 7) :
    diagonal (step (n+r+m) 1 p) (shift y) i =
    diagonal (step (0+r+m) 1 p) (shift y) i +
    n*diagonal p (shift (lin 1 y (-1) p)) i := by
  fin_cases i <;> simp [diagonal,step,lin,shift,z] <;> ring

theorem slope_margin (a : 0 < A) (b : 0 < B) (c : 0 < C) (d : 0 < D)
    (f : 0 < F) (n : 0 ≤ N) (o : 0 < O) (pl : 0 ≤ l) :
    N*(B*(D+F)*(O*(B*(D+F)))) ≤
    table (numerator B C D F N O l k) (denominator A B C D F O l k) 1 0 := by
  simp [table,minor,numerator,denominator,baseZ,baseT]
  rw [← mul_assoc N]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr; linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) o.le

theorem graph_sign (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    (cond : q 0 ≤ 6*q 4 ∨ q 2 ≤ q 4 ∨ q 4 ≤ 2*q 3) :
    let d := diagonal (A₁ q U V) (graphRight q U V)
    0 < d 1 ∧ ∀ i, 0 ≤ d i := by
  intro d
  obtain ⟨a,b,c,r,f,o⟩ := box_positive pw h
  let δ := q 1*(q 3+q 4)*(q 10*(q 1*(q 3+q 4)))
  let base := coefficients q (fun _ => 0) U V
  have bound (n : ℝ) (hn : q 4+q 10 ≤ n) :
      n*δ ≤ base 1+n*d 1 ∧ ∀ i, 0 ≤ base i+n*d i := by
    have nn := (add_pos f o).le.trans hn
    have ck := (check_iff a.le b.le c.le r.le f.le nn o.le (w.hv.trans w.ord) w.hv).mpr
      (dissociation a b.le c.le r.le f.le o.le w.hv w.ord hn cond)
    rw [w.add,w.mul] at ck
    have e := passes_poly ck (h.1 9).1 (slope_margin a b c r f nn o (h.1 5).1)
    rw [← eq q (fun _ => n) w] at e
    have z := (degrees q U V).2.2.2.2.1
    have idn (i) : coefficients q (fun _ => n) U V i = base i+n*d i :=
      affine_diag _ _ z _ _ _ i
    simp only [idn] at e
    exact e
  constructor
  · exact lt_of_lt_of_le (show 0 < δ by unfold δ; positivity)
      (slope_nonneg (fun n hn => (bound n hn).1))
  intro i
  exact slope_nonneg (b := base i) (r := q 4+q 10) (fun n hn => by
    rw [mul_zero]; exact (bound n hn).2 i)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.graph_sign
#print axioms PhaseJet.GrowthTest.affine_diag
#print axioms PhaseJet.GrowthTest.slope_margin
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
