import NetSlowCoreAbundantJetDerivative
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

def diss (p b u : Vector) := evaluate (diagonal p b) (fun i => (u i)^2)

theorem diss_bounds {p b : Vector} (pos : 0 < diagonal p b 1)
    (nn : ∀ i, 0 ≤ diagonal p b i) (u : Vector) :
    0 ≤ diss p b u ∧ (diss p b u = 0 → u 1 = 0) := by
  have n (i) := mul_nonneg (nn i) (sq_nonneg (u i))
  have a : diagonal p b 1*(u 1)^2 ≤ diss p b u := by
    unfold diss evaluate
    linarith only [n 0,n 2,n 3,n 4,n 5,n 6]
  refine ⟨(n 1).trans a,fun e => ?_⟩
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm (a.trans e.le) (n 1))).resolve_left pos.ne')

theorem fixed_flux (c : Continuous X) (chain : Chain x X)
    (link : ∀ t, exitFlux q (x t) = m*X (x t) 0+X (x t) 1)
    {y : ℝ → Species} (tr : Translate x y) (z : ∀ t, X (y t) 1 = 0) :
    ∀ s, exitFlux q (y s) = exitFlux q (y 0) := by
  have cj : Continuous (exitFlux q) := (continuous_apply 4).comp (reading_cont q q 0 0).1
  have e (t) : exitFlux q (y t) = m*X (y t) 0+X (y t) 1 :=
    hull_eq cj (b := fun u => m*X u 0+X u 1) (by fun_prop) link (tr.mem t)
  let f := fun s => X (y s) 0
  have d (s) : HasDerivAt f 0 s := by
    rw [← z s]
    exact tr.rows (fun u => X u 0) (fun u => X u 1) (by fun_prop) (by fun_prop)
      (fun t => chain t 0) s
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have eq (a b : ℝ) (lt : a < b) : f b = f a := by
    obtain ⟨s,_,k⟩ := exists_hasDerivAt_eq_slope _ _ lt cf.continuousOn (fun t _ => d t)
    exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr lt).ne').mp k).symm)
  intro s
  have l : X (y s) 0 = X (y 0) 0 := by
    rcases lt_trichotomy s 0 with neg|zs|pos
    · exact (eq s 0 neg).symm
    · rw [zs]
    exact eq 0 s pos
  rw [e,e,z,z,l]

theorem exclude_at {η : ℝ} (sign : firstSign η x) (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0)
    (c : Continuous X) (chain : Chain x X)
    (link : ∀ t, exitFlux q (x t) = m*X (x t) 0+X (x t) 1)
    {p b : Vector} (pos : 0 < diagonal p b 1) (nn : ∀ i, 0 ≤ diagonal p b i)
    {K : ℝ} (pk : 0 < K)
    (prod : ∀ t, evaluate p (X (x t))*evaluate b (X (x t)) =
      K*((x t 0+η*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t)) :
    False := by
  have cv := (value_cont p b c).div_const K
  have cd : Continuous (fun z => diss p b (X z)/K) := by
    unfold diss evaluate; fun_prop
  apply h.exclude pw sign cv.continuousOn cd.continuousOn
    (fun z _ => div_nonneg (diss_bounds pos nn _).1 pk.le)
  · intro t
    refine ⟨_,(derivative p b chain t).div_const K,?_⟩
    apply le_of_eq
    rw [← add_div,div_eq_iff pk.ne',mul_comm _ K,← prod t,identity]
    rfl
  intro y tr z
  apply fixed_path h pw st tr
  exact fixed_flux c chain link tr fun t => (diss_bounds pos nn _).2
    ((div_eq_zero_iff.mp (z t)).resolve_right pk.ne')

theorem exclude (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0)
    (c : Continuous X) (chain : Chain x X)
    (link : ∀ t, exitFlux q (x t) = m*X (x t) 0+X (x t) 1)
    {p b : Vector} (pos : 0 < diagonal p b 1) (nn : ∀ i, 0 ≤ diagonal p b i)
    {K : ℝ} (pk : 0 < K)
    (prod : ∀ t, evaluate p (X (x t))*evaluate b (X (x t)) =
      K*((x t 0+timeScale q v*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t)) :
    False :=
  exclude_at (h.first_sign pw st) h pw st c chain link pos nn pk prod

end PhaseJet
#print axioms PhaseJet.exclude
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
