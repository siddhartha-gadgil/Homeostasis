import NetSlowCoreAxisCenterOutput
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

set_option maxHeartbeats 2400000 in
theorem center_core (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hS : Core k m E R S)
    (c : Center.Test k m B θ t) (hb : ∀ x ∈ S, x 0 ≤ Q)
    (cost : Q*Critical.β k*centerCost k m ≤ B*(1+θ))
    (y : Species) (hy : Growth.PositiveSteady k m E R y) (ht : envzCons y = ![E,R])
    (ho : y 6 = θ*Growth.Y k) (z : Species) (hz : z ∈ S) : z = y := by
  have aux (i : Copy.Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩
    (f := fun x => |row k θ (x-y) i|) (show Continuous (fun x => |row k θ (x-y) i|) by
      fin_cases i <;> norm_num [row,Copy.D,Copy.lift,Copy.H,Copy.A,Copy.Z,Copy.T,Cut.total] <;> fun_prop).continuousOn
  choose w hw hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => |row k θ (w j-y) j| / Center.weight t j)
  let x := w i
  let U := |row k θ (x-y) i| / Center.weight t i
  have hu (u) (hu : u ∈ S) (j : Copy.Row) : |row k θ (u-y) j| ≤ Center.weight t j * U := by
    apply le_trans (show |row k θ (u-y) j| ≤ |row k θ (w j-y) j| from hmax j hu)
    rw [mul_comm,← div_le_iff₀ (Center.weight_pos c.pos j)]
    exact hi j
  have ht' (u) (hu : u ∈ S) : envzCons (u-y) = 0 := by
    rw [map_sub,hS.totals u hu,ht,sub_self]
  rcases le_or_gt U 0 with hU|hU
  · apply sub_eq_zero.mp
    apply Center.injective hk c.below _ (ht' z hz)
    intro j
    exact abs_nonpos_iff.mp ((hu z hz j).trans
      (mul_nonpos_of_nonneg_of_nonpos (Center.weight_pos c.pos _).le hU))
  have heq : |row k θ (x-y) i| = Center.weight t i * U :=
    (mul_div_cancel₀ _ (Center.weight_pos c.pos i).ne').symm
  have hn := hS.nonneg x (hw i)
  have ha := hb x (hw i)
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x (hw i)
  have hloc : IsLocalMax (fun l => row k θ (g l-y) i ^ 2) 0 := by
    apply Eventually.of_forall
    intro l
    dsimp only
    rw [hg]
    exact sq_le_sq.mpr (hmax i (hcl l))
  have hd := hloc.hasDerivAt_eq_zero ((Center.deriv k θ i ((dg 0).sub_const y)).pow 2)
  rw [hg] at hd
  have hnz : row k θ (x-y) i ≠ 0 := abs_pos.mp (heq.symm ▸ mul_pos (Center.weight_pos c.pos i) hU)
  norm_num [hnz] at hd
  have hh := Center.evolution (m := m) (E := E) (R := R) hk x y (ht' x (hw i)) ho i
  dsimp only at hh
  rw [show velocity k m E R y = 0 from funext hy.2,sub_zero,hd] at hh
  apply (Center.no_peak hk c (mul_nonneg (hk 5).le (hn 4)) (mul_pos (hk 5) (hy.1 3)).le
    hU _ (hu x (hw i)) i heq _ hh.symm).elim
  have p := (Critical.coeff hk).2.2.1
  have e := center_output hk hm hS hy ht (hw i) c.le c.below hU.le hu
  rw [abs_mul,abs_mul (Critical.β k),abs_of_nonneg (mul_nonneg (hk 8).le (hn 0)),abs_of_pos p]
  have np := (hn 0).trans ha
  have g := mul_le_mul_of_nonneg_left ha (hk 8).le
  have a := mul_le_mul_of_nonneg_right g
    (mul_nonneg (sub_pos.mpr c.below).le (mul_nonneg p.le (abs_nonneg ((x-y) 6))))
  linarith only [a,mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg (hk 8).le np) p.le),
    mul_le_mul_of_nonneg_right cost (mul_pos (hk 8) hU).le]

#print axioms center_core

end
end GlobalEnvZ.Crossing.Net.SlowCore
