import NetDoseOrder
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

def delta (p x : Species) (j : Fin 8) := x j/p j-1

theorem recover (hp : ∀ j, 0 < p j) (x : Species) (j : Fin 8) :
    p j*(1+delta p x j) = x j := by
  unfold delta
  have z := hp j
  field_simp
  ring

theorem weighted {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : c = a+b) (g : c*(1+C) = a*(1+A)+b*(1+B)) : Span C A B := by
  subst c
  rcases le_total A B with h|h
  · left
    constructor <;> apply le_of_mul_le_mul_left _ hc <;>
      linarith only [g,mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left h hb]
  right
  constructor <;> apply le_of_mul_le_mul_left _ hc <;>
    linarith only [g,mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left h hb]

structure Balances (k : Nine.Rates) (m : ℝ) (p : Species) : Prop where
  adp : k 1*p 1 = (k 0+m)*p 0 + m*p 7
  atp : k 2*p 1 = (k 3+k 4+m)*p 2
  input : k 4*p 2 = (k 7+m)*p 5+m*p 3
  output : k 7*p 5 = m*p 6+(k 10+m)*p 7
  kinase : (k 6+k 7+m)*p 5 = k 5*p 3*p 4
  phosphatase : (k 9+k 10+m)*p 7 = k 8*p 0*p 6

theorem balances (hp : Growth.PositiveSteady k m E R p) : Balances k m p := by
  have a := hp.2 0
  have t := hp.2 2
  have b := hp.2 3
  have c := hp.2 5
  have y := hp.2 6
  have h := hp.2 7
  norm_num [envz_field] at a t b c y h
  constructor <;> linarith only [a,t,b,c,y,h]

theorem pair {a b : ℝ} {i j l : Fin 8} (hp : ∀ j, 0 < p j) (ha : 0 < a)
    (h : a*p l = b*p i*p j) (g : a*x l = b*x i*x j) :
    delta p x l = delta p x i+delta p x j+1*delta p x i*delta p x j := by
  have eq : a*p l*(1+delta p x l) = a*p l*((1+delta p x i)*(1+delta p x j)) := by
    rw [mul_assoc, recover hp, g, h]
    linear_combination -b*x j*(recover hp x i) - b*p i*(1+delta p x i)*(recover hp x j)
  have u := mul_left_cancel₀ (mul_pos ha (hp l)).ne' eq
  linarith

#print axioms balances
end Dose
end
end GlobalEnvZ.Crossing.Net
