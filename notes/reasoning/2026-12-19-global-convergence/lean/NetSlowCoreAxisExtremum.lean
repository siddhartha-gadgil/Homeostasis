import NetSlowCoreAxisNecessary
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}
variable {ι : ℝ}

theorem interior_extremum (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hθ : 0 < θ) (hθ' : θ < 1)
    (y : Species) (hy : Growth.PositiveSteady k m E R y) (htot : envzCons y = ![E,R])
    (ho : y 6 = θ * Growth.Y k) (hS : Core k m E R S) (z : Species) (hz : z ∈ S)
    (ne : z ≠ y) :
    ∃ c M, InteriorData k m E R θ c M y S ∧ ∃ x ∈ S, ∃ i,
      Center.deficit k θ c y x i = 0 ∧ Center.speed k θ c m E R x i = 0 := by
  have aux (i : Copy.Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩
    (f := fun x => |row k θ (x-y) i|) (show Continuous (fun x => |row k θ (x-y) i|) by
      fin_cases i <;> norm_num [row,Copy.D,Copy.lift,Copy.H,Copy.A,Copy.Z,Copy.T,Cut.total] <;> fun_prop).continuousOn
  choose w hw hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => |row k θ (w j-y) j| / Center.weight θ j)
  let x := w i
  let U := |row k θ (x-y) i| / Center.weight θ i
  have hu (u) (hu : u ∈ S) (j : Copy.Row) : |row k θ (u-y) j| ≤ Center.weight θ j * U := by
    apply le_trans (show |row k θ (u-y) j| ≤ |row k θ (w j-y) j| from hmax j hu)
    rw [mul_comm,← div_le_iff₀ (Center.weight_pos hθ j)]
    exact hi j
  have ht' (u) (hu : u ∈ S) : envzCons (u-y) = 0 := by
    rw [map_sub,hS.totals u hu,htot,sub_self]
  rcases le_or_gt U 0 with hU|hU
  · exfalso
    apply ne
    apply sub_eq_zero.mp
    apply Center.injective hk hθ' _ (ht' z hz)
    intro j
    exact abs_nonpos_iff.mp ((hu z hz j).trans
      (mul_nonpos_of_nonneg_of_nonpos (Center.weight_pos hθ _).le hU))
  have heq : |row k θ (x-y) i| = Center.weight θ i * U :=
    (mul_div_cancel₀ _ (Center.weight_pos hθ i).ne').symm
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x (hw i)
  have hloc : IsLocalMax (fun l => row k θ (g l-y) i ^ 2) 0 := by
    apply Eventually.of_forall
    intro l
    dsimp only
    rw [hg]
    exact sq_le_sq.mpr (hmax i (hcl l))
  have hd := hloc.hasDerivAt_eq_zero ((Center.deriv k θ i ((dg 0).sub_const y)).pow 2)
  rw [hg] at hd
  have hnz : row k θ (x-y) i ≠ 0 := abs_pos.mp (heq.symm ▸ mul_pos (Center.weight_pos hθ i) hU)
  norm_num [hnz] at hd
  let c := Center.weight θ i / row k θ (x-y) i
  have hc : |c| * U = 1 := by
    unfold c
    rw [abs_div,abs_of_pos (Center.weight_pos hθ i),div_mul_eq_mul_div,← heq]
    exact div_self (abs_ne_zero.mpr hnz)
  refine ⟨c,U,⟨hk,hm,hS,hy,htot,ho,hθ,hθ',hU,hc,hu⟩,x,hw i,i,?_,?_⟩
  · rw [Center.deficit,show c = _ from rfl,div_mul_cancel₀ _ hnz,sub_self]
  rw [Center.speed,hd,mul_zero,neg_zero]

#print axioms interior_extremum
end
end GlobalEnvZ.Crossing.Net.SlowCore
