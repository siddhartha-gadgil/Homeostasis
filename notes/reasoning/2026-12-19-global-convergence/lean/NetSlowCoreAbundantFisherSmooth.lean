import NetSlowCoreAbundantFisherQuadratic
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

open PhaseJet

def RowsDeriv (X R : ℝ → Row) := ∀ t i, HasDerivAt (fun s => X s i) (R t i) t

theorem Routed.next {X R S : ℝ → Row}
    (e : ∀ t, Routed g (X t) (R t)) (d : RowsDeriv X R) (a : RowsDeriv R S) (t : ℝ) :
    Routed g (R t) (S t) := by
  intro i hi
  have b : HasDerivAt (fun s => outgoing (Circuit.weights g) (X s) i)
      (outgoing (Circuit.weights g) (R t) i) t :=
    HasDerivAt.fun_sum fun j _ => ((d t i).sub (d t j)).const_mul _
  rw [show (fun s => outgoing (Circuit.weights g) (X s) i) =
      (fun s => -Circuit.capacity g i*R s i) from funext fun s => e s i hi] at b
  exact b.unique ((a t i).const_mul _)

open PhaseJet.Reading in
theorem signal_read (b c : ℝ) (i : Fin 5) :
    Reading q (fun z => Circuit.signal g b c z i) := by
  have e : Reading q (enterFlux q U V) := by
    by_cases h : q 5 = 0
    · unfold enterFlux
      simpa only [h,ite_true] using (atp (q := q)).scale (q 4)
    have j := arrival (q := q)
    unfold exitFlux at j
    unfold enterFlux
    simp only [ite_eq_right h] at j ⊢
    exact (donor.sub (j.scale V)).divide U
  fin_cases i
  · exact (const b).add (adp.scale c)
  · exact (const b).add ((free.divide g.z).scale c)
  · exact (const b).add ((atp.divide g.t).scale c)
  · exact (const b).add ((e.divide g.i).scale c)
  exact (const b).add ((arrival.divide g.j).scale c)

theorem routed_chain (h : System P L q v x) (w : Times q U V) (b c : ℝ) :
    let X := fun t => Circuit.signal g b c (x t)
    let R := fun t => Circuit.rate g v c (x t)
    ∃ S T : ℝ → Row, RowsDeriv X R ∧ RowsDeriv R S ∧ RowsDeriv S T ∧
      ∀ t, Routed g (X t) (R t) ∧ Routed g (R t) (S t) ∧ Routed g (S t) (T t) := by
  intro X R
  have d : RowsDeriv X R := signal_deriv g h w b c
  have f (t) : Routed g (X t) (R t) := routed g (Circuit.flow g h w b c t)
  choose Y y a using fun i => PhaseJet.Reading.next h w (signal_read g b c i)
  choose Z z l using fun i => PhaseJet.Reading.next h w (y i)
  choose W _ m using fun i => PhaseJet.Reading.next h w (z i)
  let S := fun t i => Z i (x t)
  let T := fun t i => W i (x t)
  have ds : RowsDeriv R S := by
    intro t i
    rw [show (fun s => R s i) = (fun s => Y i (x s)) from
      funext fun s => (d s i).unique (a i s)]
    exact l i t
  have dt : RowsDeriv S T := fun t i => m i t
  have r := Routed.next g f d ds
  exact ⟨S,T,d,ds,dt,fun t => ⟨f t,r t,Routed.next g r ds dt t⟩⟩

end Fisher
#print axioms Fisher.signal_read
#print axioms Fisher.routed_chain
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
