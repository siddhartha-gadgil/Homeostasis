import NetSlowCoreAbundantJetAlgebra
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

namespace Reading
variable {F : Species → ℝ}

theorem next (h : System P L q v x) (w : Times q U V) (a : Reading q F) :
    ∃ G, Reading q G ∧ ∀ t, HasDerivAt (fun s => F (x s)) (G (x t)) t := by
  induction a with
  | adp =>
    refine ⟨fun z => q 1*z 1-q 0*z 0-q 9*(z 0+z 7)-reaction q v z,
      (((free.scale _).sub (adp.scale _)).sub ((adp.add bound).scale _)).sub (bind q v),?_⟩
    intro t
    convert (h.rows t 0).sub (h.binding t) using 1
    funext s
    simp [poolRead]
    rfl
  | free =>
    exact ⟨_,(((adp.scale (q 0)).sub (free.scale (q 1+q 2+q 9))).add
      (atp.scale (q 3))).add arrival,fun t => (Circuit.read_deriv h w t).2 1⟩
  | atp =>
    exact ⟨_,(free.scale (q 2)).sub (atp.scale (q 3+q 4+q 9)),fun t => h.rows t 1⟩
  | output =>
    refine ⟨fun z => exitFlux q z-q 10*z 7-q 9*(z 6+z 7)-reaction q v z,
      (((arrival.sub (bound.scale _)).sub ((output.add bound).scale _))).sub (bind q v),?_⟩
    intro t
    obtain ⟨_,_,d,_⟩ := stages h w.hv w.ord w.add w.mul t
    convert ((h.rows t 2).sub d).sub (h.binding t) using 1
    · funext s; simp [poolRead,Cut.total]
    simp [poolDrive,Cut.total]
    ring
  | bound => exact ⟨_,bind q v,h.binding⟩
  | donor => exact ⟨_,transfer q,fun t => (stages h w.hv w.ord w.add w.mul t).2.2.1⟩
  | arrival => exact ⟨_,delivery q,fun t => (Circuit.read_deriv h w t).2 4⟩
  | const c => exact ⟨_,const 0,fun t => hasDerivAt_const t c⟩
  | add _ _ l r =>
    obtain ⟨_,a,b⟩ := l
    obtain ⟨_,c,d⟩ := r
    exact ⟨_,a.add c,fun t => (b t).add (d t)⟩
  | sub _ _ l r =>
    obtain ⟨_,a,b⟩ := l
    obtain ⟨_,c,d⟩ := r
    exact ⟨_,a.sub c,fun t => (b t).sub (d t)⟩
  | mul f g l r =>
    obtain ⟨_,a,b⟩ := l
    obtain ⟨_,c,d⟩ := r
    exact ⟨_,(a.mul g).add (f.mul c),fun t => (b t).mul (d t)⟩

theorem chain (h : System P L q v x) (w : Times q U V) (a : Reading q F) :
    ∃ X, Continuous X ∧ Chain x X ∧ ∀ z, X z 0 = F z := by
  obtain ⟨f₁,a₁,d₁⟩ := next h w a
  obtain ⟨f₂,a₂,d₂⟩ := next h w a₁
  obtain ⟨f₃,a₃,d₃⟩ := next h w a₂
  obtain ⟨f₄,a₄,d₄⟩ := next h w a₃
  obtain ⟨f₅,a₅,d₅⟩ := next h w a₄
  obtain ⟨f₆,a₆,d₆⟩ := next h w a₅
  refine ⟨fun z => ![F z,f₁ z,f₂ z,f₃ z,f₄ z,f₅ z,f₆ z],?_,?_,fun _ => rfl⟩
  · apply continuous_pi
    intro i
    fin_cases i
    · exact a.cont
    · exact a₁.cont
    · exact a₂.cont
    · exact a₃.cont
    · exact a₄.cont
    · exact a₅.cont
    exact a₆.cont
  intro t i
  fin_cases i
  · exact d₁ t
  · exact d₂ t
  · exact d₃ t
  · exact d₄ t
  · exact d₅ t
  exact d₆ t

end Reading
end PhaseJet
#print axioms PhaseJet.Reading.chain
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
