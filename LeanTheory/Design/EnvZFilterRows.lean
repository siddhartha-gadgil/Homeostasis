/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFilterPair
public import LeanTheory.Design.EnvZCopyAllGrowth

/-! # Seven pool and complex displacements for the EnvZ system -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Copy.Center Set Filter

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

abbrev Index := Fin 7

/-- The two donor pools, free intermediate species, phosphorylated
regulator pool and the two complexes. -/
def read (d : State) : Index → ℝ :=
  ![d 0 + d 7, d 1, d 2, d 3 + d 5, d 6 + d 7, d 5, d 7]

def obs (y : State) (i : Index) (x : State) := read (x-y) i

def speed (k : Fin 11 → ℝ) (m E R : ℝ) (i : Index) (x : State) :=
  read (velocity k m E R x) i

theorem cont (y : State) (i : Index) : Continuous (obs y i) := by
  change Continuous (fun x => obs y i x)
  fin_cases i <;> norm_num [obs,read] <;> fun_prop

theorem derivative (y : State) (i : Index) {g : ℝ → State} {v : State}
    (h : HasDerivAt g v 0) : HasDerivAt (fun t => obs y i (g t)) (read v i) 0 := by
  have hp := hasDerivAt_pi.mp (h.sub_const y)
  fin_cases i
  · exact (hp 0).add (hp 7)
  · exact hp 1
  · exact hp 2
  · exact (hp 3).add (hp 5)
  · exact (hp 6).add (hp 7)
  · exact hp 5
  · exact hp 7

theorem paired (hS : Core k m E R S) (y : State) (i j : Index) (a : ℝ) :
    Pair S (obs y i) (fun x => a * obs y j x) (speed k m E R i)
      (fun x => a * speed k m E R j x) := by
  refine ⟨hS.compact,(cont y i).continuousOn,(continuous_const.mul (cont y j)).continuousOn,?_⟩
  intro x hx
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h := hd 0
  rw [hg] at h
  exact ⟨g,hg,hc,derivative y i h,(derivative y j h).const_mul _⟩

theorem peaks (hS : Core k m E R S) (hne : S.Nonempty) (y : State) :
    ∃ M : Index → ℝ, ∀ i, Peak S (obs y i) (M i) := by
  choose M h using fun i => peak hS.compact hne (cont y i).continuousOn
  exact ⟨M,h⟩

theorem scaled {f : State → ℝ} {U : ℝ} (h : Peak S f U) (a : ℝ) :
    Peak S (fun x => a * f x) (|a| * U) := by
  obtain ⟨z,hz,he⟩ := h.attained
  refine ⟨?_,z,hz,by rw [abs_mul,he]⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bound x hx) (abs_nonneg _)

theorem at_peak (hS : Core k m E R S) {i : Index} {U : ℝ} (h : Peak S (obs y i) U) :
    ∃ x ∈ S, |obs y i x| = U ∧ speed k m E R i x = 0 := by
  obtain ⟨x,hx,he⟩ := h.attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h₁ := hd 0
  rw [hg] at h₁
  exact ⟨x,hx,he,stationary (du := speed k m E R i) hx
    (fun z hz => (h.bound z hz).trans he.ge) g hg hc (derivative y i h₁)⟩

/-- The right hand sides include dilution but no source terms. -/
def rhs (k : Fin 11 → ℝ) (m : ℝ) (y x : State) (u : Index → ℝ) : Index → ℝ :=
  ![k 1 * u 1 + k 0 * u 6 - (k 0 + m) * u 0,
    k 0 * (u 0 - u 6) + k 3 * u 2 + k 7 * u 5 - (k 1 + k 2 + m) * u 1,
    k 2 * u 1 - (k 3 + k 4 + m) * u 2,
    k 4 * u 2 - k 7 * u 5 - m * u 3,
    k 7 * u 5 - k 10 * u 6 - m * u 4,
    k 5 * x 4 * (u 3 - u 5) + k 5 * y 3 * (-u 4 - u 5) - (k 6 + k 7 + m) * u 5,
    k 8 * x 6 * (u 0 - u 6) + k 8 * y 0 * (u 4 - u 6) - (k 9 + k 10 + m) * u 6]

theorem equation (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (x) (hx : x ∈ S) (i : Index) :
    speed k m E R i x = rhs k m y x (fun j => obs y j x) i := by
  have ht := equilibrium_totals hm y hy.2
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have he : speed k m E R i x = read (velocity k m E R x - velocity k m E R y) i := by
    rw [show velocity k m E R y = 0 from funext hy.2,sub_zero]
    rfl
  rw [he]
  fin_cases i <;> norm_num [read,velocity,envz_field,rhs,obs] <;>
    first | ring1 | linear_combination k 5 * y 3 * (hr - hr')

theorem identify (hS : Core k m E R S) (ht : envzCons y = ![E, R]) (x) (hx : x ∈ S)
    (h : ∀ i, i ≠ 3 → obs y i x = 0) : x = y := by
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have he' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hh (i) (hi : i ≠ 3) := h i hi
  have h₀ := hh 0 (by norm_num)
  have h₁ := hh 1 (by norm_num)
  have h₂ := hh 2 (by norm_num)
  have h₄ := hh 4 (by norm_num)
  have h₅ := hh 5 (by norm_num)
  have h₆ := hh 6 (by norm_num)
  norm_num [obs,read] at h₀ h₁ h₂ h₄ h₅ h₆
  funext i
  fin_cases i <;> simp <;> linarith only [hr,hr',he,he',h₀,h₁,h₂,h₄,h₅,h₆]


variable {M : Index → ℝ}

/-- At a peak, one may orient all displacements so that the active one
is positive, preserving the homogeneous row equation. -/
theorem oriented (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) (i : Index) :
    ∃ x ∈ S, ∃ u : Index → ℝ, (∀ j, -M j ≤ u j ∧ u j ≤ M j) ∧ u i = M i ∧
      rhs k m y x u i = 0 := by
  obtain ⟨x,hx,he,hd⟩ := at_peak hS (h i)
  rw [equation hm hy hS x hx] at hd
  rcases le_total 0 (obs y i x) with hp|hp
  · exact ⟨x,hx,fun j => obs y j x,fun j => abs_le.mp ((h j).bound x hx),
      (abs_of_nonneg hp).symm.trans he,hd⟩
  refine ⟨x,hx,fun j => -obs y j x,fun j => abs_le.mp ?_,
    (abs_of_nonpos hp).symm.trans he,?_⟩
  · rw [abs_neg]
    exact (h j).bound x hx
  fin_cases i <;> norm_num [rhs] at hd ⊢ <;> linarith only [hd]

theorem slow (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) :
    (k 0 + m) * M 0 ≤ k 1 * M 1 + k 0 * M 6 ∧
    (k 1 + k 2 + m) * M 1 ≤ k 0 * (M 0 + M 6) + k 3 * M 2 + k 7 * M 5 ∧
    (k 3 + k 4 + m) * M 2 ≤ k 2 * M 1 ∧
    m * M 3 ≤ k 4 * M 2 + k 7 * M 5 ∧
    m * M 4 ≤ k 7 * M 5 + k 10 * M 6 := by
  have ho := oriented hm hy hS h
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,u,hu,hi,he⟩ := ho 0
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hu 1).2 (hk 1).le,
      mul_le_mul_of_nonneg_left (hu 6).2 (hk 0).le]
  · obtain ⟨_,_,u,hu,hi,he⟩ := ho 1
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hu 0).2 (hk 0).le,
      mul_le_mul_of_nonneg_left (hu 6).1 (hk 0).le,
      mul_le_mul_of_nonneg_left (hu 2).2 (hk 3).le,mul_le_mul_of_nonneg_left (hu 5).2 (hk 7).le]
  · obtain ⟨_,_,u,hu,hi,he⟩ := ho 2
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hu 1).2 (hk 2).le]
  · obtain ⟨_,_,u,hu,hi,he⟩ := ho 3
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hu 2).2 (hk 4).le,
      mul_le_mul_of_nonneg_left (hu 5).1 (hk 7).le]
  · obtain ⟨_,_,u,hu,hi,he⟩ := ho 4
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hu 5).2 (hk 7).le,
      mul_le_mul_of_nonneg_left (hu 6).1 (hk 10).le]

/-- The complex rows can never realize a strictly positive largest peak. -/
theorem fast (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) :
    M 5 ≤ max (M 3) (M 4) ∧ M 6 ≤ max (M 0) (M 4) := by
  constructor
  · obtain ⟨x,hx,u,hu,hi,he⟩ := oriented hm hy hS h 5
    norm_num [rhs,hi] at he
    by_contra! hh
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hh
    have hp := (h 3).pos.trans_lt ha
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (hS.nonneg x hx 4))
      (sub_nonpos.mpr ((hu 3).2.trans ha.le)),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 5) (hy.1 3)).le
        (show -u 4 - M 5 ≤ 0 by linarith [(hu 4).1]),
      mul_pos (add_pos (add_pos (hk 6) (hk 7)) hm) hp]
  obtain ⟨x,hx,u,hu,hi,he⟩ := oriented hm hy hS h 6
  norm_num [rhs,hi] at he
  by_contra! hh
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hh
  have hp := (h 0).pos.trans_lt ha
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 8).le (hS.nonneg x hx 6))
    (sub_nonpos.mpr ((hu 0).2.trans ha.le)),
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 8) (hy.1 0)).le
      (sub_nonpos.mpr ((hu 4).2.trans hb.le)),
    mul_pos (add_pos (add_pos (hk 9) (hk 10)) hm) hp]


/-- Growth cutoff independent of both binding rates and both totals. -/
def cutoff (k : Fin 11 → ℝ) :=
  max (max (k 1) (2 * k 0 + k 3 + k 7 - k 1 - k 2))
    (max (k 2 - k 3 - k 4) (max (k 4 + k 7) (k 7 + k 10)))

theorem rapid (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (hb : cutoff k < m) : Global k m E R := by
  simp only [cutoff,max_lt_iff] at hb
  obtain ⟨⟨ha,hz⟩,ht,hp,hu⟩ := hb
  have hm := (hk 1).trans ha
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ x hx
  obtain ⟨M,h⟩ := peaks hS ⟨x,hx⟩ y
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := slow hk hm hy hS h
  obtain ⟨h₅,h₆⟩ := fast hk hm hy hS h
  let U := max (max (M 0) (M 1)) (max (M 2) (max (M 3) (M 4)))
  have hU : U ≤ U := le_rfl
  conv_lhs at hU => unfold U
  simp only [max_le_iff] at hU
  obtain ⟨⟨a,b⟩,c,d,e⟩ := hU
  have f := h₅.trans (max_le d e)
  have g := h₆.trans (max_le a e)
  have hzero : U ≤ 0 := by
    by_contra! hh
    have hlt : U < U := by
      change max _ _ < U
      simp only [max_lt_iff]
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
      · apply lt_of_mul_lt_mul_left _ (add_pos (hk 0) hm).le
        linarith only [h₀,mul_le_mul_of_nonneg_left b (hk 1).le,
          mul_le_mul_of_nonneg_left g (hk 0).le,mul_lt_mul_of_pos_right ha hh]
      · apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (hk 1) (hk 2)) hm).le
        linarith only [h₁,mul_le_mul_of_nonneg_left (add_le_add a g) (hk 0).le,
          mul_le_mul_of_nonneg_left c (hk 3).le,mul_le_mul_of_nonneg_left f (hk 7).le,
          mul_lt_mul_of_pos_right hz hh]
      · apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm).le
        linarith only [h₂,mul_le_mul_of_nonneg_left b (hk 2).le,mul_lt_mul_of_pos_right ht hh]
      · apply lt_of_mul_lt_mul_left _ hm.le
        linarith only [h₃,mul_le_mul_of_nonneg_left c (hk 4).le,
          mul_le_mul_of_nonneg_left f (hk 7).le,mul_lt_mul_of_pos_right hp hh]
      · apply lt_of_mul_lt_mul_left _ hm.le
        linarith only [h₄,mul_le_mul_of_nonneg_left f (hk 7).le,
          mul_le_mul_of_nonneg_left g (hk 10).le,mul_lt_mul_of_pos_right hu hh]
    exact (lt_irrefl U) hlt
  apply identify hS (equilibrium_totals hm y hy.2) x hx
  intro i _
  apply abs_nonpos_iff.mp
  apply ((h i).bound _ hx).trans
  apply le_trans _ hzero
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue] <;> assumption

end LeanTheory.CRN.Design.Critical.Filters
