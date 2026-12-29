import NetSlowCoreBoundaryWindowExcessHold
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Excess
variable {q M : ℝ}

def form (δ a b g n : ℝ) (x : Species) :=
  x 6+x 7+x 3+x 5 - δ*x 7 - a*(x 3+x 5) + b*x 5 + g*x 2 - n*(x 0+x 7)

theorem form_peak (c : Core k m E R S) (hu : u ∈ S) (v : Species) (δ a b g n : ℝ) :
    ∃ z ∈ S, form δ a b g n (velocity k m E R z) = 0 ∧
      |form δ a b g n u-form δ a b g n v| ≤ |form δ a b g n z-form δ a b g n v| := by
  apply at_extreme c hu (by unfold form; fun_prop)
  intro f w df
  have t (i) := hasDerivAt_pi.mp df i
  exact (((((((t 6).add (t 7)).add (t 3)).add (t 5)).sub ((t 7).const_mul δ)).sub
    (((t 3).add (t 5)).const_mul a)).add ((t 5).const_mul b) |>.add ((t 2).const_mul g)).sub
    (((t 0).add (t 7)).const_mul n)

theorem scaled {x a b d : ℝ} (p : 0 ≤ a) (l : a ≤ b) (h : |x| ≤ d) :
    |a*x| ≤ b*d := by
  rw [abs_mul,abs_of_nonneg p]
  exact mul_le_mul l h (abs_nonneg _) (p.trans l)

set_option maxHeartbeats 800000 in
theorem discrepancy (box : Box S v M) (hu : u ∈ S)
    (tv : envzCons v = ![E,R]) (tu : envzCons u = ![E,R])
    (hh : |u 7-v 7| ≤ 8*M)
    {δ a b g n : ℝ} (d : δ ∈ Icc 0 2) (p : a ∈ Icc 0 1) (q : b ∈ Icc 0 1)
    (t : g ∈ Icc 0 1) (s : n ∈ Icc 0 (1/20)) :
    |form δ a b g n u-form δ a b g n v+coord (u-v) 2| ≤ 39*M := by
  have h := output tv tu
  have eq : form δ a b g n u-form δ a b g n v+coord (u-v) 2 =
      -δ*(u 7-v 7)+a*coord (u-v) 1+b*(coord (u-v) 0-coord (u-v) 1)+
      g*coord (u-v) 5-n*coord (u-v) 4 := by
    simp [coord,form] at h ⊢
    linarith only [h]
  have j (i) := box u hu i
  have bc := (abs_sub _ _).trans (add_le_add (j 0) (j 1))
  have l := abs_le.mp (scaled d.1 d.2 hh)
  have f := abs_le.mp (scaled p.1 p.2 (j 1))
  have r := abs_le.mp (scaled q.1 q.2 bc)
  have y := abs_le.mp (scaled t.1 t.2 (j 5))
  have x := abs_le.mp (scaled s.1 s.2 (j 4))
  norm_num [weights] at f r y x
  rw [eq,abs_le]
  constructor <;> linarith only [l,f,r,y,x]

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.discrepancy
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
