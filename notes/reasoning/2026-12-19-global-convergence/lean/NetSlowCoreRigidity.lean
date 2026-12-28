import NetSlowCoreStationary
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem cross_bound {a b c C D : ℝ} (l : a-b ≤ C*|c|) (u : b-a ≤ C*|-c|)
    (p : 0 ≤ c) (e : C ≤ D) : |a-b| ≤ D*c := by
  rw [abs_neg] at u
  rw [abs_of_nonneg p] at l u
  exact (abs_le.mpr ⟨by linarith only [u],l⟩).trans (mul_le_mul_of_nonneg_right e p)

set_option maxHeartbeats 1200000 in
theorem rigid (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    {L : ℝ} (pl : 0 < L) (plane : PlaneBound S L)
    (sgn : Signs k m E R b g d β S) (emb : Topology.IsEmbedding (fun y : S => chart k b g d β y))
    (mem : ∀ t, x t ∈ S) (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    (inj : Function.Injective x) : False := by
  let z := imagePt k b g d β
  let γ := fun t => z (x t)
  have cg : ContDiff ℝ 1 γ := image_c1 dx
  have cz : Continuous z := by unfold z imagePt corrected lag Cut.total read; fun_prop
  have cv : Continuous (fun y => velocity k m E R y 5) :=
    (continuous_apply 5).comp (Sensor.smooth_velocity k m E R).continuous
  have cf : Continuous (vdot k m E R b g d β) := v_cont
  have iz : InjOn z S := by
    intro i hi j hj e
    have r := congrArg Complex.re e
    have s := congrArg Complex.im e
    simp only [z,image_re,image_im] at r s
    exact congrArg Subtype.val (emb.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (Prod.ext r s))
  let C := max 1 (max (k 5*(R+E)+k 7/2) (crossU k m E R b g β))
  have pc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K,pk,bd⟩ := energy_bound (A := k 7/4) (B := -(k 7/2))
    hs.compact ⟨x 0,mem 0⟩ cz cf cv (by
      intro y hy w hw eq l
      simp only [z,image_im,image_re] at eq l ⊢
      have p := (sgn w hw y hy).2.1 (sub_nonneg.mpr l)
      rw [eq,sub_self,abs_zero,mul_zero,add_zero] at p
      exact p) (by
      intro y hy w hw eq l
      simp only [z,image_im,image_re] at eq l ⊢
      have p := (sgn w hw y hy).2.2 (sub_nonneg.mpr l)
      rw [eq,sub_self,abs_zero,mul_zero,add_zero] at p
      exact p) (by
      intro y hy w hw eq l
      simp only [z,image_im,image_re] at eq l ⊢
      have p := (sgn w hw y hy).2.2 (sub_nonneg.mpr eq.le)
      have q := (sgn y hy w hw).2.2 (sub_nonneg.mpr eq.ge)
      rw [eq,sub_self,mul_zero,zero_add] at p q
      rw [← neg_sub (corrected k b g d β w)] at q
      exact cross_bound p q (sub_nonneg.mpr l) ((le_max_left _ _).trans (le_max_right _ _))) (by
      intro y hy w hw eq l
      simp only [z,image_im,image_re] at eq l ⊢
      have p := (sgn w hw y hy).2.1 (sub_nonneg.mpr eq.le)
      have q := (sgn y hy w hw).2.1 (sub_nonneg.mpr eq.ge)
      rw [eq,sub_self,mul_zero,zero_add] at p q
      rw [← neg_sub (w 5)] at q
      exact cross_bound p q (sub_nonneg.mpr l) ((le_max_right _ _).trans (le_max_right _ _)))
    (by linarith only [hk 7]) pc
  have cx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have der := fun t => (image_deriv (b := b) (g := g) (d := d) (β := β) dx t).deriv
  have f (t : ℝ) : (deriv γ t).re = vdot k m E R b g d β (x t) := by
    unfold γ z
    rw [der]
    simp
  have g' (t : ℝ) : (deriv γ t).im = velocity k m E R (x t) 5 := by
    unfold γ z
    rw [der]
    simp
  exact no_injective hs.compact cz iz mem (γ := γ) rfl cg
    (fun i j e => inj (iz (mem i) (mem j) e)) pk (bd x cx mem γ rfl cg f g') cf cv f g'
    (fun _ hu _ hv a c a' c' => stationary_unique hk he hr hm hs hw hu hv
      (projected_zero hs pl plane sgn hu a c) (projected_zero hs pl plane sgn hv a' c'))

#print axioms rigid
end
end GlobalEnvZ.Crossing.Net.SlowCore
