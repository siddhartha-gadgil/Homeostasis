import FaceMerge
import FaceExit
import FaceNear
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

open Equal (rates)
open LeanTheory.CRN.Design
variable {m E R b I l : ℝ}

theorem near (hl : L ∈ Icc (7/8:ℝ) 1)
    (hj : J ∈ Icc (1/4:ℝ) 1) (hg : G ∈ Icc (0:ℝ) (1/4:ℝ)) :
    Nonempty (Core L J G) := by
  obtain ⟨l0,l1⟩ := hl
  obtain ⟨j0,j1⟩ := hj
  obtain ⟨g0,g1⟩ := hg
  have hb := full Near.frame (8*(1-L)) (by change 637 ≤ 666; norm_num)
    (by change 0 < 637; norm_num) Near.axes Near.same
  refine ⟨box 800 (.inr rfl) Near.frame 200 800 0 200 700 hb ?_ ?_ ?_ ?_
    (Near.complete 0 (by norm_num))
    (Near.complete 1 (by norm_num))
    (Near.complete 2 (by norm_num))
    (Near.complete 3 (by norm_num))
    (Near.complete 4 (by norm_num))
    (Near.complete 5 (by norm_num))
    (Near.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring
  · constructor <;> push_cast <;> linarith
  · constructor <;> push_cast <;> linarith

theorem quarter : Cover 4 := combine (fun _ hl _ hj _ hg => near hl hj hg)

theorem quarter_totals (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : max 0 (1-4*J) * (1/4-max 0 (b*(R-E-1/l))) ≤ I) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x :=
  totals (by norm_num : (1:ℝ) ≤ 4) quarter hb hi hj hl hm he hr hy test

theorem quarter_exit (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : 1/4 ≤ max (J+I) (b*(R-E-1/l))) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x :=
  one_rate (by norm_num : (1:ℝ) ≤ 4) quarter hb hi hj hl hm he hr hy test

#print axioms quarter_exit
#print axioms quarter
#print axioms quarter_totals
end
end GlobalEnvZ.Priced.Face
