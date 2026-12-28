import NetSlowCoreAbundantFisherBudget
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

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

variable {ρ X z w E Q : ℝ}

def entEnd (z w : ℝ) := (w-z)*Real.log z
def infoEnd (z w a b : ℝ) := (2*(b-a)-(w-z)*(a/z))*(a/z)
def corrEnd (ρ z w a b : ℝ) :=
  ρ*(a*correct (w/z)+z*(slope (w/z)*((b*z-w*a)/z^2)))
def crossEnd (X z r a : ℝ) := (X-z)*(r/X)-a*Real.log X+a*Real.log z

theorem last_stage (pz : 0 < z) (pw : 0 < w) (flow : a = ρ*(w-z)) (b : ℝ) :
    info z a ≤ 3*ρ^2*(entropy w-entropy z-entEnd z w) +
      (info w b-info z a-infoEnd z w a b)/2+corrEnd ρ z w a b := by
  have e := filter_estimate pz (div_pos pw pz) ρ ((b*z-w*a)/z^2)
  dsimp only at e
  have t : z*(w/z-1) = w-z := by field_simp
  have j : ρ*z*(w/z-1) = a := by rw [mul_assoc,t,flow]
  have l : a*(w/z)+z*((b*z-w*a)/z^2) = b := by field_simp; ring
  rw [j,l,mul_div_cancel₀ _ pz.ne',t] at e
  exact e

theorem combine (px : 0 < X) (pz : 0 < z) (pw : 0 < w) (pr : 0 < ρ)
    (flow : a = ρ*(w-z)) (r b : ℝ)
    (en : E ≤ entropy X-entropy w)
    (inf : Q ≤ info X r-info w b) :
    Budget ρ ((X-z)*Real.log X) (info X r-info z a) (info X r) ((X-z)*(r/X))
      (E+entEnd z w) (Q+infoEnd z w a b) (corrEnd ρ z w a b) (crossEnd X z r a) := by
  have l := ent_tangent px pz
  have k := ent_tangent pz pw
  have i := info_tangent pz pw a b
  have j := last_stage pz pw flow b
  constructor
  · unfold entEnd
    linarith only [en,l,k]
  · unfold infoEnd
    linarith only [inf,i]
  · linarith only [j,inf,mul_le_mul_of_nonneg_left en (sq_nonneg ρ),
      mul_le_mul_of_nonneg_left l (sq_nonneg ρ)]
  unfold crossEnd entEnd
  rw [flow]
  linarith only [mul_le_mul_of_nonneg_left (en.trans (ent_tangent px pw)) pr.le]

theorem routed_budget (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X R S : Row} (r : Routed g X R) (s : Routed g R S) (p : ∀ i, 0 < X i) :
    let z := drain g X
    let a := drain g R
    let y := pre g X
    let b := pre g R
    Budget (speedOf q) ((X 0-z)*Real.log (X 0)) (info (X 0) (R 0)-info z a)
      (info (X 0) (R 0)) ((X 0-z)*(R 0/X 0))
      (entRate g X R+entEnd z y) (infoRate g X R S+infoEnd z y a b)
      (corrEnd (speedOf q) z y a b) (crossEnd (X 0) z (R 0) a) := by
  obtain ⟨en,inf⟩ := costs g pw h w r s p
  exact combine (p 0) (drain_pos g pw h w p) (pre_pos g pw h w p)
    (speed_pos pw h) (route_filter g pw h r) _ _ en inf

end Fisher
#print axioms Fisher.last_stage
#print axioms Fisher.routed_budget
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
