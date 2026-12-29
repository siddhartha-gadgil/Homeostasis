import NetSlowCoreBoundaryWindowLowInputMidpointPeak
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c T P : ℝ}

structure Residence (k : Nine.Rates) (P T : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  pp : 0 < P
  pt : 0 < T
  adp : k 0*P = k 1*(1/input k)
  atp : k 2*(1/input k) = 1+k 3*(1/k 4)
  total : T = P+1/input k+1/k 4
  delay : T = transit k

theorem residence_read (hk : ∀ i, 0 < k i) :
    Residence k (holdTime k) (transit k) := by
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have p : 0 < input k := div_pos (mul_pos c f) (add_pos d f)
  obtain ⟨_,z,t⟩ := delay_pos hk
  refine ⟨hk,div_pos (div_pos b a) p,add_pos t z,?_,?_,?_,rfl⟩
  · unfold holdTime
    field_simp
  · unfold input
    field_simp
    ring
  unfold transit holdTime delayT delayZ delayA input
  field_simp
  ring

theorem Residence.le (w : Residence k P T) : P ≤ T := by
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  linarith only [w.total,one_div_pos.mpr ip,one_div_pos.mpr (w.pos 4)]

structure Excursion (k : Nine.Rates) (m E R P T L : ℝ) (S : Set Species) (v : Species) : Prop
    extends Residence k P T where
  core : Core k m E R S
  hp : Growth.PositiveSteady k m E R v
  hv : v ∈ S
  hm : 0 ≤ m
  ln : 0 ≤ L
  flux : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L
  cap : v 6 ≤ Growth.Y k

structure Midpoint (k : Nine.Rates) (m E R P T L : ℝ) (S : Set Species) (v : Species) : Prop
    extends Excursion k m E R P T L S v where
  small : 16*magnify k*k 8*(v 0+P*L) ≤ k 9+k 10 ∨
    (4*(P+1/k 10)*L ≤ v 0 ∧ 10*v 7 ≤ v 0 ∧ 10*(k 8*v 6) ≤ k 9+k 10)

theorem excursion_span (w : Excursion k m E R P T L S v) (side : c = 1 ∨ c = -1) :
    ∃ z ∈ S, (k 9+k 10+m)*(c*(z 7-v 7)) = c*(k 8*(z 0*z 6-v 0*v 6)) ∧
      0 ≤ c*(z 7-v 7) ∧
      (∀ u ∈ S, c*(u 0-v 0)+c*(u 7-v 7) ≤ c*(z 7-v 7)+P*L) ∧
      ∀ u ∈ S, ∀ i : Fin 6, i ≤ 3 → c*six (u-v) i ≤ c*(z 7-v 7)+T*L := by
  have h (z) (hz : z ∈ S) : c*(k 7*(z-v) 5) ≤ L := by
    rcases side with rfl|rfl <;> linarith only [abs_le.mp (w.flux z hz)]
  obtain ⟨q,b,⟨z,hz,eq,e⟩,l,g,t⟩ := signed_pools w.pos w.core w.hp w.hv
    (show c ≠ 0 by rcases side with rfl|rfl <;> norm_num) h
  have mn (i) : 0 ≤ m*q i := mul_nonneg w.hm (by
    have h := b v w.hv i
    fin_cases i <;> simpa [six,mobile] using h)
  have ft : k 4*(1/k 4) = 1 := mul_one_div_cancel (w.pos 4).ne'
  have a : q 3-q 2 ≤ (1/k 4)*L := by
    apply le_of_mul_le_mul_left _ (w.pos 4)
    linarith only [t,mn 3,congrArg (fun x => x*L) ft]
  have d : q 2-q 1 ≤ (1/input k)*L := by
    apply le_of_mul_le_mul_left _ (w.pos 2)
    linarith only [g,mn 2,mul_le_mul_of_nonneg_left a (w.pos 3).le,congrArg (fun x => x*L) w.atp]
  have f : q 1-q 0 ≤ P*L := by
    apply le_of_mul_le_mul_left _ (w.pos 0)
    linarith only [l,mn 1,mul_le_mul_of_nonneg_left d (w.pos 1).le,congrArg (fun x => x*L) w.adp]
  refine ⟨z,hz,eq ▸ e,?_,?_,?_⟩
  · rw [← eq]
    simpa [six] using b v w.hv 0
  · intro u hu
    have x := b u hu 1
    simp [six] at x
    linarith only [eq,f,x]
  intro u hu i hi
  apply (b u hu i).trans
  have cases : ∀ j : Fin 6, j ≤ 3 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases i hi with rfl|rfl|rfl|rfl <;> linarith only [eq,a,d,f,congrArg (fun x => x*L) w.total,
    mul_nonneg (one_div_pos.mpr (w.pos 4)).le w.ln,mul_le_mul_of_nonneg_right w.toResidence.le w.ln,
    mul_nonneg w.pt.le w.ln]

theorem midpoint_span (w : Midpoint k m E R P T L S v) (side : c = 1 ∨ c = -1) :
    ∃ z ∈ S, (k 9+k 10+m)*(c*(z 7-v 7)) = c*(k 8*(z 0*z 6-v 0*v 6)) ∧
      0 ≤ c*(z 7-v 7) ∧
      (∀ u ∈ S, c*(u 0-v 0)+c*(u 7-v 7) ≤ c*(z 7-v 7)+P*L) ∧
      ∀ u ∈ S, ∀ i : Fin 6, i ≤ 3 → c*six (u-v) i ≤ c*(z 7-v 7)+T*L := by
  exact excursion_span w.toExcursion side
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_span
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
