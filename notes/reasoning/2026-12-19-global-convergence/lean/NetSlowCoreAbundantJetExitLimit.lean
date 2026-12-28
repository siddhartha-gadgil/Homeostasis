import NetSlowCoreAbundantJetExitTest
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

variable {K T : ℝ}

def exitRegion (q : Fin 11 → ℝ) (N : ℝ) :=
  q 1+q 2 ≤ N+q 10 ∧ (q 0 ≤ 6*q 4 ∨ q 2 ≤ q 4 ∨ q 4 ≤ 2*q 3)

def shorter (q v : Fin 11 → ℝ) := (v 9+q 0/3+q 10+q 9)⁻¹

theorem shorter_exclude (pw : 1 ≤ P) (h : System P L q v x)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0)
    (reg : exitRegion q (v 9)) (sign : firstSign (shorter q v) x) : False := by
  let u : Fin 11 → ℝ := fun _ => v 9+q 0/3
  have pn : 0 ≤ u 9 := add_nonneg (h.nonneg 9) (div_nonneg (h.rates.1 0).1 (by norm_num))
  have pp := zero_lt_one.trans_le pw
  have test := exit_test pw h.rates (h.nonneg 9) reg.1 reg.2
  exact obstruction_at (u := u) pn sign h pw st (times h.rates)
    (pass_pos (δ := (P⁻¹)^6) (by positivity) test)

def ShorterSign : Prop :=
  ∀ {P L : ℝ} {q v : Fin 11 → ℝ} {x : ℝ → Species},
    1 ≤ P → System P L q v x → (∀ i, poolDrive q (reference v) 0 i = 0) →
    q 1+q 2 ≤ v 9+q 10 → firstSign (shorter q v) x

theorem exit_cutoff (sign : ShorterSign) (pw : 1 ≤ P) (M : ℝ) :
    ∃ A : ℝ, ∀ u : AbundantTrial P, exitRegion u.rates (u.rates 9) →
      A*u.sensor ≤ u.regulator → u.rates 8*u.sensor ≤ M → False := by
  by_contra! bad
  let D₀ := fun u : AbundantTrial P => exitRegion u.rates (u.rates 9)
  have esc : ∀ A : ℝ, ∃ u : AbundantTrial P, D₀ u ∧ A*u.sensor ≤ u.regulator ∧
      u.rates 8*u.sensor ≤ M := by
    intro A
    obtain ⟨u,h,r,k,_⟩ := bad A
    exact ⟨u,h,r,k⟩
  obtain ⟨p,f,L,q,v,x,b,nf,hf,_,tr,tv,_,h⟩ := extract pw esc
  have st := reference_limit pw (fun n => (b n).2.1) (fun n => (b n).2.2) hf tr tv
  have cl : IsClosed {z : (Fin 11 → ℝ) × ℝ | exitRegion z.1 z.2} := by
    simp only [exitRegion,ofPred_and,ofPred_or]
    repeat' first | apply IsClosed.inter | apply IsClosed.union | exact isClosed_le (by fun_prop) (by fun_prop)
  have reg := closed_pair exitRegion cl tr tv (fun n => (b n).1)
  exact shorter_exclude pw h st reg (sign pw h st reg.1)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.shorter_exclude
#print axioms PhaseJet.GrowthTest.exit_cutoff
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
