import NetSlowCoreContinuity
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut

set_option maxHeartbeats 1800000 in
theorem continuous_cutoff (hk : ∀ i, 0 < k i) (pl : 0 < L) :
    ContinuousAt (fun j => cutoff j L) k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have c (i : Fin 11) : ContinuousAt (fun j : Nine.Rates => j i) k :=
    (continuous_apply i).continuousAt
  have one : ContinuousAt (fun _ : Nine.Rates => (1:ℝ)) k := continuousAt_const
  have two : ContinuousAt (fun _ : Nine.Rates => (2:ℝ)) k := continuousAt_const
  have cr := SlowCore.continuous_radius hk pl
  have loss : ContinuousAt JointStock.loss k := by
    have u := (c 10).div (two.mul (c 9)) (show 2*k 9 ≠ 0 by positivity)
    exact ((one.add u).div u (show k 10/(2*k 9) ≠ 0 by positivity)).add ((two.div (c 10) h10.ne').mul (one.add u))
  have lp : 0 < JointStock.loss k := by unfold JointStock.loss; dsimp only; positivity
  have q : ContinuousAt (fun j => lower j L) k :=
    one.min (((c 1).mul cr).div ((((c 1).add (c 2)).add one).mul
      (((c 0).add one).add loss)) (by positivity))
  have d := two.div (c 0) h0.ne'
  have g := (one.add ((c 1).mul d)).div (c 2) h2.ne'
  have b := (one.add ((c 3).mul g)).div (c 4) h4.ne'
  have v := b.add g
  have w := v.add d
  have f := ((one.add (((two.mul (c 9)).add (c 10)).mul w)).add (c 9)).div (c 10) h10.ne'
  have z := (w.add f).add one
  exact cr.min ((q.div ((one.add ((c 9).div (c 10) h10.ne')).mul ((two.mul f).add one))
    (by simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply]; positivity)).min ((q.mul (b.min f)).div (z.mul (v.add z)) (by unfold top; positivity)))

theorem box_min {lo hi : ℝ} (plo : 0 < lo) (ord : lo ≤ hi)
    (f : Nine.Rates → ℝ) (contf : ∀ j, (∀ i, 0 < j i) → ContinuousAt f j) :
    ∃ j, (∀ i, 0 < j i) ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i < 5 ∨ 8 < i → lo ≤ k i ∧ k i ≤ hi) → f j ≤ f (seven k) := by
  let a : Nine.Rates := fun _ => min lo 1
  let b : Nine.Rates := fun _ => max hi 1
  have ab : a ≤ b := fun _ => (min_le_left _ _).trans (ord.trans (le_max_left _ _))
  have pos (j : Nine.Rates) (hj : j ∈ Icc a b) (i : Fin 11) : 0 < j i :=
    (lt_min plo zero_lt_one).trans_le (hj.1 i)
  have cont : ContinuousOn f (Icc a b) :=
    fun j hj => (contf j (pos j hj)).continuousWithinAt
  obtain ⟨j,hj,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) cont
  refine ⟨j,pos j hj,?_⟩
  intro k _ bounds
  have mem : seven k ∈ Icc a b := by
    have both (i : Fin 11) : a i ≤ seven k i ∧ seven k i ≤ b i := by
      have ok (u : Fin 11) (h : u < 5 ∨ 8 < u) : min lo 1 ≤ k u ∧ k u ≤ max hi 1 :=
        ⟨(min_le_left _ _).trans (bounds u h).1,(bounds u h).2.trans (le_max_left _ _)⟩
      fin_cases i <;> simp only [a,b,seven] <;> first | exact ⟨min_le_right _ _,le_max_right _ _⟩ | exact ok _ (by norm_num)
    exact ⟨fun i => (both i).1,fun i => (both i).2⟩
  exact mn mem

theorem box {lo hi : ℝ} (plo : 0 < lo) (ord : lo ≤ hi) (pl : 0 < L) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i < 5 ∨ 8 < i → lo ≤ k i ∧ k i ≤ hi) → L ≤ k 6+k 7 →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
        speed k E R < σ → k 8*capacity k E R < σ → ClassGlobal k m E R := by
  obtain ⟨j,hj,mn⟩ := box_min plo ord (fun j => cutoff j L)
    (fun _ hk => continuous_cutoff hk pl)
  refine ⟨cutoff j L,positive hj pl,?_⟩
  intro k hk bounds ex E R m he hr hm hy slow small
  have cmp := (mn k hk bounds).trans_eq (cutoff_eq hk)
  exact global hk he hr hm hy pl ex (slow.trans_le cmp) (small.trans_le cmp)

#print axioms continuous_cutoff
#print axioms box
end SlowCore
end
end GlobalEnvZ.Crossing.Net
