import NetSlowCoreEffective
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

theorem row_min (hs : Core k m E R S) (hu : u ∈ S) (i : Fin 8) :
    ∃ y ∈ S, y i ≤ u i ∧ velocity k m E R y i = 0 := by
  obtain ⟨y,hy,l⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩ (continuous_apply i).continuousOn
  obtain ⟨z,hz,mem,dz⟩ := hs.lift y hy
  have h : IsLocalMin (fun t => z t i) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hz]; exact l (mem t)
  have e := h.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dz 0) i)
  rw [hz] at e
  exact ⟨y,hy,l hu,e⟩

theorem pair_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hu : u ∈ S) (hv : v ∈ S) (bound : ∀ x ∈ S, ∀ y ∈ S, mag5 (x-y) ≤ M) :
    |(u-v) 5| ≤ M := by
  obtain ⟨⟨a,p⟩,⟨ha,hp⟩,mx⟩ := (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(u,v),hu,hv⟩ (show Continuous (fun z : Species × Species => |(z.1-z.2) 5|) by fun_prop).continuousOn
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) : |(i-j) 5| ≤ |(a-p) 5| :=
    mx (a := (i,j)) ⟨hi,hj⟩
  obtain ⟨z,hz,mem,dz⟩ := hs.lift a ha
  obtain ⟨r,hr,mr,dr⟩ := hs.lift p hp
  have loc : IsLocalMax (fun t => sg ((a-p) 5)*((z t-r t) 5)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hz,hr,AllCapture.hit]
    exact (AllCapture.under _ _).trans (h _ (mem t) _ (mr t))
  have e := loc.hasDerivAt_eq_zero
    ((hasDerivAt_pi.mp ((dz 0).sub (dr 0)) 5).const_mul (sg ((a-p) 5)))
  rw [hz,hr] at e
  have row := c_row hk hs ha hp
  dsimp only [vel] at row
  rw [e,zero_add] at row
  have p5 := mul_nonneg (hk 5).le (add_nonneg (hs.nonneg a ha 4) (hs.nonneg p hp 3))
  have mm : max (size (a-p)) |Cut.total (a-p)| ≤ M := by
    apply le_trans _ (bound a ha p hp)
    unfold mag5 Cut.total
    apply max_le (le_add_of_nonneg_right (abs_nonneg _))
    apply (abs_add_le _ _).trans
    unfold size
    linarith only [abs_nonneg ((a-p) 0),abs_nonneg ((a-p) 1),abs_nonneg ((a-p) 2)]
  apply (h u hu v hv).trans
  have pl := add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg pl p5)
  exact row.trans (mul_le_mul (le_add_of_nonneg_left pl.le) mm
    ((size_pos _).trans (le_max_left _ _)) (add_nonneg pl.le p5))

#print axioms row_min
#print axioms pair_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore
