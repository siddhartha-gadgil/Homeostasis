/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyLift

/-! # Scalar projection in the lifted coordinates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R q U B : ℝ} {S : Set State}

def span (k : Fin 11 → ℝ) (d : State) (i j : Row) := lift k d i - lift k d j

def gap (k : Fin 11 → ℝ) (q : ℝ) (i j : Row) (d : State) :=
  (q ^ 8 * (span k d i j / width q i j)) ^ 2 - D k d ^ 2

def margin (k : Fin 11 → ℝ) (E B q : ℝ) :=
  (2 * q ^ 8 + 1) * cost k E B < q ^ 8 * (k 6 * q ^ 8)

theorem gap_deriv (k : Fin 11 → ℝ) (q : ℝ) (i j : Row)
    {u : ℝ → State} {v : State} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s => gap k q i j (u s))
      (2 * (q ^ 8 * (span k (u t) i j / width q i j)) *
        (q ^ 8 * (span k v i j / width q i j)) - 2 * D k (u t) * D k v) t := by
  obtain ⟨hd,hl⟩ := derivatives k h
  have hx : HasDerivAt (fun s => span k (u s) i j) (span k v i j) t := (hl i).sub (hl j)
  simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat] using!
    ((((hx.div_const (width q i j)).const_mul (q ^ 8)).pow 2).sub (hd.pow 2))

private theorem impossible {w z a G L p r : ℝ}
    (hm : 0 ≤ m) (hw : 0 < w) (hw' : w ≤ 1) (hu : 0 < U) (hp : 0 < p)
    (hgap : r ^ 2 < (p * U) ^ 2)
    (ha : a ≤ 2 * |z| - G * U) (hz : |z| ≤ L * U)
    (hstat : 2 * (p * U) * (p * ((a - m * (U * w)) / w)) - 2 * r * (z - m * r) = 0)
    (htest : (2 * p + 1) * L < p * G) : False := by
  have hr : |r| ≤ p * U :=
    (sq_le_sq.mp hgap.le).trans (abs_of_pos (mul_pos hp hu)).le
  have h₁ : p * a < -|z| := by
    linarith only [mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * p + 1 by positivity),
      mul_lt_mul_of_pos_right htest hu]
  have h₂ : p * (a / w) < -|z| := by
    rw [← mul_div_assoc,div_lt_iff₀ hw]
    linarith only [h₁,mul_le_mul_of_nonneg_left hw' (abs_nonneg z)]
  have h₃ : -(p * U * |z|) ≤ r * z := by
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  rw [sub_div,← mul_assoc m U w,mul_div_cancel_right₀ _ hw.ne'] at hstat
  linarith only [hstat,h₃,mul_lt_mul_of_pos_left h₂ (mul_pos hp hu),
    mul_le_mul_of_nonneg_left hgap.le hm]

theorem span_sub (k : Fin 11 → ℝ) (x y : State) (i j : Row) :
    span k (x-y) i j = span k x i j - span k y i j := by
  have h (a : Row) : lift k (x-y) a = lift k x a - lift k y a := by
    fin_cases a <;> norm_num [lift,H,A,Z,T] <;> ring
  rw [span,h,h,span,span]
  ring

theorem D_sub (k : Fin 11 → ℝ) (x y : State) :
    D k (x-y) = D k x - D k y := by
  simp [D,Cut.total,H,A,Z,T]
  ring


private theorem maximum (k : Fin 11 → ℝ) (q : ℝ) (hc : IsCompact S) (hne : S.Nonempty) :
    ∃ i j : Row, ∃ x ∈ S, ∃ y ∈ S, 0 ≤ span k (x-y) i j ∧
      ∀ a b : Row, ∀ u ∈ S, ∀ v ∈ S, gap k q a b (u-v) ≤ gap k q i j (x-y) := by
  have aux (p : Row × Row) := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (f := fun z : State × State => gap k q p.1 p.2 (z.1 - z.2))
    (show Continuous (fun z : State × State => gap k q p.1 p.2 (z.1 - z.2)) by
      have hl (i) : Continuous (fun x => lift k x i) := by
        fin_cases i <;> norm_num [lift,H,A,Z,T] <;> fun_prop
      have hd : Continuous (D k) := by unfold D Cut.total H A Z T; fun_prop
      unfold gap span
      fun_prop).continuousOn
  choose z hz hmax using aux
  obtain ⟨⟨i,j⟩,hs⟩ := Finite.exists_max (fun p => gap k q p.1 p.2 ((z p).1 - (z p).2))
  let x := (z (i,j)).1
  let y := (z (i,j)).2
  have hh (a b : Row) (u) (hu : u ∈ S) (v) (hv : v ∈ S) :
      gap k q a b (u-v) ≤ gap k q i j (x-y) :=
    le_trans (hmax (a,b) (a := (u,v)) ⟨hu,hv⟩) (hs (a,b))
  rcases le_total 0 (span k (x-y) i j) with h|h
  · exact ⟨i,j,x,(hz _).1,y,(hz _).2,h,hh⟩
  have he : gap k q i j (x-y) = gap k q j i (x-y) := by
    rw [gap,gap,symmetric q i]
    unfold span
    ring
  exact ⟨j,i,x,(hz _).1,y,(hz _).2,sub_nonneg.mpr (sub_nonpos.mp h),
    fun a b u hu v hv => (hh a b u hu v hv).trans_eq he⟩

theorem projection (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (b : Budget k q)
    (hS : Core k m E R S) (hy : ∀ x ∈ S, |x 6 - Growth.Y k| ≤ B) (hc : margin k E B q)
    (u v : State) (hu : u ∈ S) (hv : v ∈ S) (a l : Row) :
    |span k u a l - span k v a l| ≤ (1 / q ^ 8) * |D k u - D k v| := by
  obtain ⟨i,j,x,hx,y,hz,hp,hmax⟩ := maximum k q hS.compact ⟨u,hu⟩
  let d := x-y
  let U := span k d i j / width q i j
  have hq := pow_pos b.pos 8
  have hw := widths b.pos b.small
  have h : gap k q i j d ≤ 0 := by
    by_contra! h
    have hgap : D k d ^ 2 < (q ^ 8 * U) ^ 2 := sub_pos.mp h
    have hU : 0 < U := by
      refine lt_of_le_of_ne (div_nonneg hp (hw i j).1.le) ?_
      intro he
      rw [← he,mul_zero] at hgap
      linarith only [hgap,sq_nonneg (D k d)]
    have hn : i ≠ j := by
      rintro rfl
      simp [U,span] at hU
    have hf : Face q U (lift k d) i j := by
      refine ⟨hU,(mul_div_cancel₀ _ (hw i j).1.ne').symm,?_⟩
      intro r s
      have he := hmax r s x hx y hz
      unfold gap at he
      rw [sub_le_sub_iff_right] at he
      have hh := le_trans (le_abs_self _) ((sq_le_sq.mp he).trans
        (abs_of_pos (mul_pos hq hU)).le)
      have hl := le_of_mul_le_mul_left hh hq
      rw [div_le_iff₀ (hw r s).1,mul_comm U] at hl
      exact hl
    have hd : |D k d| ≤ q ^ 8 * U :=
      (sq_le_sq.mp hgap.le).trans (abs_of_pos (mul_pos hq hU)).le
    have hy' := hS.nonneg y hz
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun (hS.totals y hz) 0
    have hb := error_bound hk b x y (hy' 0) (by linarith [hy' 1,hy' 2,hy' 3,hy' 5,hy' 7])
      (hy x hx) hf hd
    have ht : envzCons (x-y) = 0 := by rw [map_sub,hS.totals x hx,hS.totals y hz,sub_self]
    obtain ⟨hD,hL⟩ := lift_eq (m := m) (E := E) (R := R) hk x y ht
    obtain ⟨g,hg,hg',dg⟩ := hS.lift x hx
    obtain ⟨r,hr,hr',dr⟩ := hS.lift y hz
    have hloc : IsLocalMax (fun t => gap k q i j (g t - r t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg,hr]
      exact hmax i j _ (hg' t) _ (hr' t)
    have hs := hloc.hasDerivAt_eq_zero (gap_deriv k q i j ((dg 0).sub (dr 0)))
    rw [hg,hr,hD] at hs
    have ha := contract hk b hf hn (mul_nonneg (hk 5).le (hS.nonneg x hx 4))
      (mul_nonneg (hk 5).le (hy' 3)) hd (feedback k x y)
    rw [← mul_assoc (k 6)] at ha
    apply impossible hm (hw i j).1 (hw i j).2 hU hq hgap ha hb _ hc
    have hl : span k (velocity k m E R x - velocity k m E R y) i j =
        flow k (k 5 * x 4) (k 5 * y 3) (D k d) (feedback k x y) (lift k d) i -
        flow k (k 5 * x 4) (k 5 * y 3) (D k d) (feedback k x y) (lift k d) j -
        m * (U * width q i j) := by
      rw [span,hL,hL,mul_comm U,← hf.eq]
      unfold d
      ring
    rw [hl] at hs
    exact hs
  have hh := sq_le_sq.mp (sub_nonpos.mp ((hmax a l u hu v hv).trans h))
  rw [abs_mul,abs_of_pos hq,abs_div,abs_of_pos (hw a l).1,span_sub,D_sub] at hh
  rw [← mul_div_assoc,div_le_iff₀ (hw a l).1] at hh
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hq,mul_comm]
  exact hh.trans (mul_le_of_le_one_right (abs_nonneg _) (hw a l).2)


theorem collapse (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (b : Budget k q) (hS : Core k m E R S) (hy : ∀ x ∈ S, |x 6 - Growth.Y k| ≤ B)
    (hc : margin k E B q) (hb : m = 0 → ∀ z ∈ S, 0 < W k z) : S.Subsingleton := by
  intro x hx y hz
  have hsteady (u) (hu : u ∈ S) (he : IsMinOn (D k) S u ∨ IsMaxOn (D k) S u) :
      Growth.PositiveSteady k m E R u := by
    apply interior hk hE hR hm u (hS.totals u hu) (hS.nonneg u hu) (fun h => hb h u hu)
    obtain ⟨g,hg,hcl,dg⟩ := hS.lift u hu
    have hd := dg 0
    rw [hg] at hd
    obtain ⟨hD,hL⟩ := derivatives k hd
    have hs : D k (velocity k m E R u) = 0 := by
      rcases he with h|h
      · have hh : IsLocalMin (fun t => D k (g t)) 0 := by
          apply Eventually.of_forall
          intro t
          dsimp only
          rw [hg]
          exact h (hcl t)
        exact hh.hasDerivAt_eq_zero hD
      have hh : IsLocalMax (fun t => D k (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (hcl t)
      exact hh.hasDerivAt_eq_zero hD
    apply zero hk _ (velocity_totals k m E R u (hS.totals _ hu)) _ hs
    intro i j
    apply sub_eq_zero.mp
    have hl : HasDerivAt (fun t => span k (g t) i j) (span k (velocity k m E R u) i j) 0 :=
      (hL i).sub (hL j)
    exact Cut.flat hl hD (fun t => projection hk hm b hS hy hc _ _ (hcl t) (hcl 0) i j) hs
  have cont : Continuous (D k) := by unfold D Cut.total H A Z T; fun_prop
  obtain ⟨u,hu,hmin⟩ := hS.compact.exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨v,hv,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  have hu' := hsteady u hu (Or.inl hmin)
  have hv' := hsteady v hv (Or.inr hmax)
  have huv : u = v := by
    rcases hm.eq_or_lt with he|he
    · subst m
      exact closed_unique k E R hk u v hu' hv' (hS.totals _ hu) (hS.totals _ hv)
    exact (Growth.unique_equilibrium hk he hE hR).unique hu' hv'
  subst v
  have ht : D k x = D k y := le_antisymm ((hmax hx).trans (hmin hz))
    ((hmax hz).trans (hmin hx))
  apply sub_eq_zero.mp
  apply zero hk _ (by rw [map_sub,hS.totals _ hx,hS.totals _ hz,sub_self]) _
    (by rw [D_sub,ht,sub_self])
  intro i j
  have h := projection hk hm b hS hy hc x y hx hz i j
  rw [ht,sub_self,abs_zero,mul_zero,← span_sub] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end LeanTheory.CRN.Design.Critical.Copy
