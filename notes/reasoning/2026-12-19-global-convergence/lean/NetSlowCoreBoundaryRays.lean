import NetSlowCoreBoundaryInteriorTrial
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

local notation "F₀" => velocity trialK 0 trialE trialR
local notation "J₀" => fderiv ℝ F₀
local notation "K₀" => trialK
local notation "E₀" => trialE
local notation "R₀" => trialR
local notation "p₀" => trialP

structure Ray where
  d : Species
  f : Species
  v : Species
  mass : envzCons d = 0
  tangent : envzCons v = 0
  nv : v ≠ 0
  nf : f ≠ 0
  orth : ∑ i, f i * v i = 0
  exact_field : ∀ t : ℝ, F₀ (p₀ + t • d) = t • f

def lowRay : Ray where
  d := ![-1,1,0,0,0,0,0,0]
  f := ![3,-3,1,0,0,0,1,-1]
  v := ![-1,-1,0,1,-1,1,0,0]
  mass := by ext i; fin_cases i <;> norm_num [envzCons]
  tangent := by ext i; fin_cases i <;> norm_num [envzCons]
  nv := by intro e; have j := congrFun e 0; norm_num at j
  nf := by intro e; have j := congrFun e 0; norm_num at j
  orth := by norm_num [Fin.sum_univ_succ]
  exact_field := by
    intro t
    ext i
    fin_cases i <;> norm_num [velocity,envz_field,trialK,trialP] <;> ring

def highRay : Ray where
  d := ![0,-1,-1,0,-2,0,0,2]
  f := ![3,1,1,-49/50,101/50,-1/50,2,-4]
  v := ![0,-1,1,0,0,0,0,0]
  mass := by ext i; fin_cases i <;> norm_num [envzCons]
  tangent := by ext i; fin_cases i <;> norm_num [envzCons]
  nv := by intro e; have j := congrFun e 1; norm_num at j
  nf := by intro e; have j := congrFun e 0; norm_num at j
  orth := by norm_num [Fin.sum_univ_succ]
  exact_field := by
    intro t
    ext i
    fin_cases i <;> norm_num [velocity,envz_field,trialK,trialP] <;> ring


theorem rays (t : ℝ) :
    F₀ (p₀ + t • lowRay.d) = t • lowRay.f ∧ F₀ (p₀ + t • highRay.d) = t • highRay.f :=
  ⟨lowRay.exact_field t,highRay.exact_field t⟩

end Rim
#print axioms Rim.rays
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
