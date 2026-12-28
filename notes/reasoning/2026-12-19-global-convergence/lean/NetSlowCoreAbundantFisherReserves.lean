import NetSlowCoreAbundantFisherSmooth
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

set_option maxHeartbeats 1500000

def entStore (X : Row) := reserve g (fun i => entropy (X i)) + entropy (drain g X)/speedOf q
def infoStore (X R : Row) :=
  reserve g (fun i => info (X i) (R i)) + info (drain g X) (drain g R)/speedOf q
def quadStore (X : Row) := reserve g (fun i => (X i)^2) + (drain g X)^2/speedOf q

variable {X R S : ℝ → Row}

theorem ent_store (pr : 0 < speedOf q) (d : RowsDeriv X R)
    (p : ∀ i, 0 < X t i) (pz : 0 < drain g (X t))
    (f : drain g (R t) = speedOf q*(pre g (X t)-drain g (X t))) :
    HasDerivAt (fun s => entStore g (X s))
      (entRate g (X t) (R t)+entEnd (drain g (X t)) (pre g (X t))) t := by
  have dz : HasDerivAt (fun s => drain g (X s)) (drain g (R t)) t := mean_deriv (d t) _ _
  have a : HasDerivAt (fun s => reserve g (fun i => entropy (X s i))) (entRate g (X t) (R t)) t :=
    mean_deriv (t := t) (X := fun s i => entropy (X s i))
      (R := fun i => Real.log (X t i)*R t i)
      (fun i => by exact (entropy_deriv (p i)).comp t (d t i)) _ _
  convert a.add (((entropy_deriv pz).comp t dz).div_const (speedOf q)) using 1
  all_goals try rfl
  unfold entEnd
  rw [f]
  field_simp

theorem info_store (_pr : 0 < speedOf q) (d : RowsDeriv X R) (e : RowsDeriv R S)
    (p : ∀ i, 0 < X t i) (pz : 0 < drain g (X t))
    (f : drain g (R t) = speedOf q*(pre g (X t)-drain g (X t)))
    (l : drain g (S t) = speedOf q*(pre g (R t)-drain g (R t))) :
    HasDerivAt (fun s => infoStore g (X s) (R s))
      (infoRate g (X t) (R t) (S t)+infoEnd (drain g (X t)) (pre g (X t))
        (drain g (R t)) (pre g (R t))) t := by
  have dz : HasDerivAt (fun s => drain g (X s)) (drain g (R t)) t := mean_deriv (d t) _ _
  have da : HasDerivAt (fun s => drain g (R s)) (drain g (S t)) t := mean_deriv (e t) _ _
  have a : HasDerivAt (fun s => reserve g (fun i => info (X s i) (R s i)))
      (infoRate g (X t) (R t) (S t)) t := by
    apply mean_deriv (X := fun s i => info (X s i) (R s i))
    intro i
    convert info_deriv (p i) (d t i) (e t i) using 1
    ring
  convert a.add ((info_deriv (z := fun s => drain g (X s)) (r := fun s => drain g (R s)) (t := t) pz dz da).div_const (speedOf q)) using 1
  all_goals try rfl
  unfold infoEnd
  rw [l,f]
  field_simp

theorem quad_store (pr : 0 < speedOf q) (d : RowsDeriv X R)
    (f : drain g (R t) = speedOf q*(pre g (X t)-drain g (X t))) :
    HasDerivAt (fun s => quadStore g (X s))
      (quadRate g (X t) (R t)+2*(pre g (X t)-drain g (X t))*drain g (X t)) t := by
  have dz : HasDerivAt (fun s => drain g (X s)) (drain g (R t)) t := mean_deriv (d t) _ _
  have a : HasDerivAt (fun s => reserve g (fun i => (X s i)^2)) (quadRate g (X t) (R t)) t := by
    apply mean_deriv (X := fun s i => (X s i)^2)
    intro i
    convert (d t i).pow 2 using 1
    norm_num
  convert a.add ((dz.pow 2).div_const (speedOf q)) using 1
  all_goals try rfl
  rw [f]
  norm_num
  field_simp

end Fisher
#print axioms Fisher.ent_store
#print axioms Fisher.info_store
#print axioms Fisher.quad_store
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
