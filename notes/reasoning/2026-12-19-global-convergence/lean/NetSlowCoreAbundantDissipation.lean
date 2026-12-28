import NetSlowCoreAbundantPrimitive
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


namespace Instant
variable {A B O g f r o m Z T a d : ℝ}
variable {φ : ℝ → ℝ}

def energy (A B g f r o : ℝ) (φ : ℝ → ℝ) (d Z T : ℝ) :=
  A*store g f r o Z T+2*g*B*primitive φ d

def diss (A B O g f r o m : ℝ) (φ : ℝ → ℝ) (d Z T : ℝ) :=
  2*g*B*(A*loss g f r o (φ d) Z T+O*(φ d)^2+m*φ d*d)+2*m*A*store g f r o Z T

structure Good (A B O g f r o m : ℝ) : Prop where
  pa : 0 < A
  pb : 0 < B
  po : 0 < O
  pg : 0 < g
  pf : 0 < f
  pr : 0 < r
  pos : 0 < o
  hm : 0 ≤ m
  fg : f ≤ g

theorem signs (w : Good A B O g f r o m) (h : φ ∈ splitFamily) (d Z T : ℝ) :
    0 ≤ energy A B g f r o φ d Z T ∧ 0 ≤ diss A B O g f r o m φ d Z T ∧
    (diss A B O g f r o m φ d Z T = 0 →
      φ d = 0 ∧ Z = 0 ∧ T = 0 ∧ energy A B g f r o φ d Z T = 0) := by
  obtain ⟨pa,pb,po',pg,pf,pr,op',hm,fg⟩ := w
  have b := store_nonneg pg pf pr op' fg Z T
  have v := prim_bounds h d
  have n := v.1.trans v.2
  have l : 0 < 1+r*g+2*g-f := by linarith only [mul_pos pr pg,pg,fg]
  have low : o*(Z^2+r*T^2) ≤ loss g f r o (φ d) Z T := by
    unfold loss
    exact le_add_of_nonneg_left (by positivity)
  have ln : 0 ≤ loss g f r o (φ d) Z T := le_trans (by positivity) low
  have mn : 0 ≤ m*φ d*d := by rw [mul_assoc]; exact mul_nonneg hm n
  refine ⟨by unfold energy; have := v.1; positivity,?_,?_⟩
  · unfold diss
    positivity
  intro eq
  unfold diss at eq
  have z := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp eq
  have k := (mul_eq_zero.mp z.1).resolve_left (by positivity)
  have j := (add_eq_zero_iff_of_nonneg (by positivity) mn).mp k
  have i := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp j.1
  have e := (mul_eq_zero.mp i.1).resolve_left pa.ne'
  have a := sq_eq_zero_iff.mp ((mul_eq_zero.mp i.2).resolve_left po'.ne')
  have et : Z^2+r*T^2 ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; exact low.trans_eq e) op'
  have tz := (add_eq_zero_iff_of_nonneg (sq_nonneg Z) (by positivity)).mp
    (le_antisymm et (by positivity))
  have z0 := sq_eq_zero_iff.mp tz.1
  have t0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp tz.2).resolve_left pr.ne')
  have vp : primitive φ d = 0 := by linarith only [v,congrArg (fun x => x*d) a]
  exact ⟨a,z0,t0,by simp [energy,store,z0,t0,vp]⟩

#print axioms signs
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
