import NetSlowCoreBoundaryWindowDonor
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

abbrev Six := Fin 6 → ℝ
def coord (x : Species) : Six :=
  ![-x 3,-x 3-x 5,x 4-x 3,x 4-x 3+x 7,x 0+x 7,x 2]

theorem separates (tu : envzCons u = ![E,R]) (tv : envzCons v = ![E,R])
    (h : ∀ i, coord (u-v) i = 0) : u = v := by
  have a := congrFun tu 0
  have b := congrFun tu 1
  have c := congrFun tv 0
  have d := congrFun tv 1
  have e := h 0
  have f := h 1
  have g := h 2
  have j := h 3
  have l := h 4
  have q := h 5
  simp [envzCons,coord] at a b c d e f g j l q
  ext i
  fin_cases i <;> simp <;> linarith

theorem peak (c : Core k m E R S) (hx : x ∈ S) (v : Species) (i : Fin 6) :
    ∃ z ∈ S, ∃ s : ℝ, coord (velocity k m E R z) i = 0 ∧
      s*coord (z-v) i = |coord (z-v) i| ∧
      (∀ t : ℝ, |s*t| = |t|) ∧ ∀ w ∈ S, |coord (w-v) i| ≤ |coord (z-v) i| := by
  have cont : Continuous (fun w : Species => |coord (w-v) i|) := by
    fin_cases i <;> simp [coord] <;> fun_prop
  obtain ⟨z,hz,bd⟩ := c.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  let s : ℝ := if 0 ≤ coord (z-v) i then 1 else -1
  have nz : s ≠ 0 := by unfold s; split <;> norm_num
  have eq : s*coord (z-v) i = |coord (z-v) i| := by
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  have a (t : ℝ) : |s*t| = |t| := by unfold s; split <;> simp
  refine ⟨z,hz,s,?_,eq,a,fun _ hw => bd hw⟩
  obtain ⟨g,hg,mem,dg⟩ := c.lift z hz
  have loc : IsLocalMax (fun t => s*coord (g t-v) i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg,eq]
    exact (le_abs_self _).trans ((a _).le.trans (bd (mem t)))
  have b (l : Fin 8) := hasDerivAt_pi.mp ((dg 0).sub_const v) l
  have der (l : Fin 6) : HasDerivAt (fun t => coord (g t-v) l)
      (coord (velocity k m E R (g 0)) l) 0 := by
    fin_cases l
    · exact (b 3).neg
    · exact (b 3).neg.sub (b 5)
    · exact (b 4).sub (b 3)
    · exact ((b 4).sub (b 3)).add (b 7)
    · exact (b 0).add (b 7)
    · exact b 2
  have e := loc.hasDerivAt_eq_zero ((der i).const_mul s)
  rw [hg] at e
  exact (mul_eq_zero.mp e).resolve_left nz

end Window
end Rim
#print axioms Rim.Window.peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
