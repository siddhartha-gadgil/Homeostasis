import NetSlowCoreAbundantFiniteCriterion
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

variable {y : ℝ → Species} {w : Species}

namespace Circuit
variable {U V : ℝ}

theorem hull_eq {a b : Species → ℝ} (ca : Continuous a) (cb : Continuous b)
    (eq : ∀ t, a (x t) = b (x t)) (hw : w ∈ hull x) : a w = b w := by
  apply closure_minimal _ (isClosed_eq ca cb) hw
  rintro _ ⟨t,rfl⟩
  exact eq t

theorem rows_on_hull (h : System P L q v x) (l : Times q U V) (hw : w ∈ hull x) :
    Rows q U V (read q U V w) (speed q v U V w) (input q w) ∧
    donorPool w = U*enterFlux q U V w+V*exitFlux q w := by
  obtain ⟨c,d⟩ := reading_cont q v U V
  have a (t) := (read_deriv h l t).1
  have b : Continuous (input q) := by unfold input; simp [poolDrive]; fun_prop
  constructor
  · constructor
    · exact hull_eq (a := fun z => input q z)
        (b := fun z => q 0*read q U V z 0-(q 1+q 9)*read q U V z 1-q 9*read q U V z 2-q 9*U*read q U V z 3-q 9*V*read q U V z 4)
        (by fun_prop) (by fun_prop) (fun t => (a t).port) hw
    · exact hull_eq (a := fun z => speed q v U V z 1)
        (b := fun z => q 0*read q U V z 0-(q 1+q 2+q 9)*read q U V z 1+q 3*read q U V z 2+read q U V z 4)
        (by fun_prop) (by fun_prop) (fun t => (a t).free) hw
    · exact hull_eq (a := fun z => speed q v U V z 2)
        (b := fun z => q 2*read q U V z 1-(q 3+q 4+q 9)*read q U V z 2)
        (by fun_prop) (by fun_prop) (fun t => (a t).atp) hw
    · exact hull_eq (a := fun z => U*speed q v U V z 3)
        (b := fun z => q 4*read q U V z 2-(1+q 9*U)*read q U V z 3)
        (by fun_prop) (by fun_prop) (fun t => (a t).first) hw
    · exact hull_eq (a := fun z => V*speed q v U V z 4)
        (b := fun z => read q U V z 3-(1+q 9*V)*read q U V z 4)
        (by fun_prop) (by fun_prop) (fun t => (a t).last) hw
  have ci : Continuous (enterFlux q U V) := (continuous_apply 3).comp c
  have cj : Continuous (exitFlux q) := (continuous_apply 4).comp c
  exact hull_eq (a := donorPool) (b := fun z => U*enterFlux q U V z+V*exitFlux q z)
    (by unfold donorPool; fun_prop) (by fun_prop)
    (fun t => (stages h l.hv l.ord l.add l.mul t).2.2.2.1) hw

theorem constant_read (h : System P L q v x) (pw : 1 ≤ P) (l : Times q U V)
    (tr : Translate x y) (fixed : ∀ s, exitFlux q (y s) = exitFlux q (y 0)) :
    ∀ i s, read q U V (y s) i = read q U V (y 0) i := by
  obtain ⟨pa,_,pc,_,pf,_⟩ := box_positive pw h.rates
  let R := fun s => read q U V (y s)
  let S := fun s => speed q v U V (y s)
  have eq (s) : Rows q U V (R s) (S s) (input q (y s)) := (rows_on_hull h l (tr.mem s)).1
  obtain ⟨c,d⟩ := reading_cont q v U V
  have z (i) (e : ∀ s, R s i = R 0 i) (s) : S s i = 0 := by
    have a := tr.rows (fun z => read q U V z i) (fun z => speed q v U V z i)
      ((continuous_apply i).comp c) ((continuous_apply i).comp d) (fun t => (read_deriv h l t).2 i) s
    change HasDerivAt (fun t => R t i) (S s i) s at a
    rw [show (fun t => R t i) = (fun _ : ℝ => R 0 i) from funext e] at a
    exact a.unique (hasDerivAt_const _ _)
  have j : ∀ s, R s 4 = R 0 4 := fixed
  have i (s) : R s 3 = R 0 3 := by
    have a := (eq s).last
    have b := (eq 0).last
    rw [z 4 j s,j s] at a
    rw [z 4 j 0] at b
    linarith only [a,b]
  have t (s) : R s 2 = R 0 2 := by
    have a := (eq s).first
    have b := (eq 0).first
    rw [z 3 i s,i s] at a
    rw [z 3 i 0] at b
    exact mul_left_cancel₀ pf.ne' (by linarith only [a,b])
  have f (s) : R s 1 = R 0 1 := by
    have a := (eq s).atp
    rw [z 2 t s,t s] at a
    exact mul_left_cancel₀ pc.ne' (by linarith only [a,(eq 0).atp,z 2 t 0])
  have r (s) : R s 0 = R 0 0 := by
    have a := (eq s).free
    rw [z 1 f s,f s,t s,j s] at a
    exact mul_left_cancel₀ pa.ne' (by linarith only [a,(eq 0).free,z 1 f 0])
  intro k
  fin_cases k
  · exact r
  · exact f
  · exact t
  · exact i
  exact j

end Circuit
#print axioms Circuit.constant_read
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
