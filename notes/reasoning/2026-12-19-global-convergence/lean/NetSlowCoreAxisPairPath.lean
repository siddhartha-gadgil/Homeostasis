import NetSlowCoreAxisPairLast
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


open Critical.Copy
variable {ν δ : ℝ}

set_option maxHeartbeats 2000000 in
theorem PairFrame.path (fr : PairFrame k p ν B M S) (h : PairTest k m E p ν B d S)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ X V : ℝ → Copy.Rows,
      (∀ t, ∀ i j, X t i-X t j ≤ 1) ∧
      (∀ i j, X 0 i-X 0 j = (Copy.lift k (u-v) i-Copy.lift k (u-v) j)/normScale k M p (u-v)) ∧
      ∀ T ε : ℝ, p ≤ ε → d ≤ ε → TimeCopy k T ε X V := by
  obtain ⟨x,hx,mx,dx⟩ := hs.lift u hu
  obtain ⟨y,hy,my,dy⟩ := hs.lift v hv
  let z := fun t => x t-y t
  let r := fun t => normScale k M p (z t)
  have dz (t) : HasDerivAt z (velocity k m E R (x t)-velocity k m E R (y t)) t :=
    (dx t).sub (dy t)
  have dr (t) : HasDerivAt r (pairRate k m E R M p (x t) (y t)) t :=
    scale_path fr.pos p (dz t)
  have b (t) := fr.bound _ (mx t) _ (my t)
  have pr (t) : 0 < r t := (b t).pos
  let f := fun t => k 7*z t 5/r t
  have cf : Continuous f := by
    have cz : Continuous z := continuous_iff_continuousAt.mpr (fun t => (dz t).continuousAt)
    have cr : Continuous r := continuous_iff_continuousAt.mpr (fun t => (dr t).continuousAt)
    exact (continuous_const.mul ((continuous_apply 5).comp cz)).div cr (fun t => (pr t).ne')
  let a := fun t => ∫ s in (0:ℝ)..t, f s
  have da (t) : HasDerivAt a (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  let X := fun t => translated (Copy.lift k (z t)) (r t) (a t)
  let V := fun t => pairVelocity k m E R M p (x t) (y t)
  have der (t) (i) : HasDerivAt (fun s => X s i) (V t i) t := by
    have tot : envzCons (x t-y t) = 0 := by
      rw [map_sub,hs.totals _ (mx t),hs.totals _ (my t),sub_self]
    unfold V
    rw [← pair_translate hk fr.pos tot]
    exact ((((Copy.derivatives k (dz t)).2 i).div (dr t) (pr t).ne').add (da t))
  have eq (t) (i j) : X t i-X t j = (Copy.lift k (z t) i-Copy.lift k (z t) j)/r t := by
    unfold X translated
    ring
  refine ⟨X,V,?_,?_,?_⟩
  · intro t i j
    rw [eq,div_le_iff₀ (pr t),one_mul]
    exact (b t).diam i j
  · intro i j
    rw [eq]
    simp only [r,z,hx,hy]
  intro T ε sp sd
  refine ⟨fun i => continuous_iff_continuousAt.mpr (fun t => (der t i).continuousAt),
    fun t _ => der t,?_,?_⟩
  · intro t _ i hi
    have g := fr.error h hk hm hs (mx t) (my t) (a t) i
    dsimp only at g
    rw [pair_first _ _ _ _ _ i hi] at g
    exact g.trans sd
  intro t _ s
  refine pair_last (s := s) hk (mul_nonneg (hk 5).le (hs.nonneg _ (mx t) 4))
    (mul_nonneg (hk 5).le (hs.nonneg _ (my t) 3)) _ ?_
    ((fr.error h hk hm hs (mx t) (my t) (a t) 5).trans sd)
  rw [abs_div,abs_of_pos (b t).pos,div_le_iff₀ (b t).pos]
  exact (b t).scalar.trans (mul_le_mul_of_nonneg_right sp (b t).pos.le)

#print axioms PairFrame.path
end
end GlobalEnvZ.Crossing.Net.SlowCore
