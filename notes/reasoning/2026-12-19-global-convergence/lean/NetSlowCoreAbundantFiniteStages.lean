import NetSlowCoreAbundantFinitePropagate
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

namespace Circuit
variable {U V : ℝ}

theorem durations (h : q ∈ rateBox P L) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ V ≤ U ∧ U+V = q 5 ∧ U*V = q 5*q 6 := by
  have a := (h.1 5).1
  have b := (h.1 6).1
  have k : 4*q 6 ≤ q 5 := h.2.2.2.2.2.2.2.1
  let r := Real.sqrt (q 5*(q 5-4*q 6))
  have p : 0 ≤ r := Real.sqrt_nonneg _
  have e : r^2 = q 5*(q 5-4*q 6) := Real.sq_sqrt (mul_nonneg a (sub_nonneg.mpr k))
  have le : r ≤ q 5 := by nlinarith [mul_nonneg a b]
  refine ⟨(q 5+r)/2,(q 5-r)/2,?_,?_,?_,?_,?_⟩ <;> linarith only [a,p,le,e]

def exitFlux (q : Fin 11 → ℝ) (z : Species) :=
  if q 5 = 0 then q 4*z 2 else Delay.flux q z

def enterFlux (q : Fin 11 → ℝ) (U V : ℝ) (z : Species) :=
  if q 5 = 0 then q 4*z 2 else (donorPool z-V*Delay.flux q z)/U

def exitSpeed (q : Fin 11 → ℝ) (z : Species) :=
  if q 5 = 0 then q 4*Delay.atpRate q z else Delay.fluxRate q z

def enterSpeed (q : Fin 11 → ℝ) (U V : ℝ) (z : Species) :=
  if q 5 = 0 then q 4*Delay.atpRate q z else (Delay.donorRate q z-V*Delay.fluxRate q z)/U

theorem pooled_stages (rates : q ∈ rateBox P L) (rows : poolEquations q x) (hv : 0 ≤ V) (ord : V ≤ U)
    (add : U+V = q 5) (mul : U*V = q 5*q 6) (t : ℝ) :
    let i := enterFlux q U V
    let j := exitFlux q
    let r := enterSpeed q U V
    let s := exitSpeed q
    HasDerivAt (fun a => i (x a)) (r (x t)) t ∧
    HasDerivAt (fun a => j (x a)) (s (x t)) t ∧
    HasDerivAt (fun a => donorPool (x a)) (q 4*x t 2-q 9*donorPool (x t)-j (x t)) t ∧
    donorPool (x t) = U*i (x t)+V*j (x t) ∧
    U*r (x t) = q 4*x t 2-(1+q 9*U)*i (x t) ∧
    V*s (x t) = i (x t)-(1+q 9*V)*j (x t) := by
  dsimp only [enterFlux,exitFlux,enterSpeed,exitSpeed]
  rcases (rates.1 5).1.eq_or_lt with e|pl
  · have u : U = 0 := by linarith
    have v₀ : V = 0 := by linarith
    have z (s) : donorPool (x s) = 0 := by
      have a := rows s 3
      simp [poolRead,poolDrive,← e] at a
      simpa using a.unique (hasDerivAt_const _ _)
    have b : HasDerivAt (fun s => x s 2) (Delay.atpRate q (x t)) t := rows t 1
    simp only [← e,ite_true,u,v₀,z,mul_zero,zero_mul,add_zero,sub_zero,one_mul,sub_self]
    exact ⟨b.const_mul _,b.const_mul _,hasDerivAt_const _ _,by simp,by simp,by simp⟩
  have pu : 0 < U := by linarith
  simp only [ite_eq_right pl.ne']
  obtain ⟨d,b,g⟩ := Delay.filter_balances rates rows pl t
  refine ⟨(d.sub (b.const_mul V)).div_const U,b,d,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ pu.ne']; ring
  · rw [mul_div_cancel₀ _ pu.ne']
    unfold Delay.donorRate
    unfold Delay.lagWeight at g
    rw [← mul,← add] at g
    field_simp
    linarith only [g]
  unfold Delay.lagWeight at g
  rw [← mul,← add] at g
  field_simp
  linarith only [g]

theorem stages (h : System P L q v x) (hv : 0 ≤ V) (ord : V ≤ U)
    (add : U+V = q 5) (mul : U*V = q 5*q 6) (t : ℝ) :
    let i := enterFlux q U V
    let j := exitFlux q
    let r := enterSpeed q U V
    let s := exitSpeed q
    HasDerivAt (fun a => i (x a)) (r (x t)) t ∧
    HasDerivAt (fun a => j (x a)) (s (x t)) t ∧
    HasDerivAt (fun a => donorPool (x a)) (q 4*x t 2-q 9*donorPool (x t)-j (x t)) t ∧
    donorPool (x t) = U*i (x t)+V*j (x t) ∧
    U*r (x t) = q 4*x t 2-(1+q 9*U)*i (x t) ∧
    V*s (x t) = i (x t)-(1+q 9*V)*j (x t) :=
  pooled_stages h.rates h.rows hv ord add mul t

end Circuit
#print axioms Circuit.stages
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
