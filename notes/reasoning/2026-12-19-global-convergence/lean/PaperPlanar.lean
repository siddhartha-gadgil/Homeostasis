import NetSlowCoreThinUniform
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

/-- The chart and velocity components need only be continuous on the core. -/
theorem planar_core_criterion (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    {z : S → ℂ} {f g : S → ℝ} {A B C : ℝ}
    (hz : Continuous z) (hf : Continuous f) (hg : Continuous g) (emb : Function.Injective z)
    (proj : ∀ x : ℝ → S, (∀ t, HasDerivAt (fun r => (x r).val)
      (velocity k m E R (x t)) t) → ∀ t, HasDerivAt (z ∘ x)
        ((f (x t) : ℂ) + (g (x t) : ℂ)*Complex.I) t)
    (rest : ∀ w : S, f w = 0 → g w = 0 → velocity k m E R w = 0)
    (xo : ∀ x y, (z x).im = (z y).im → (z x).re ≤ (z y).re →
      f y-f x ≤ A*((z y).re-(z x).re))
    (yo : ∀ x y, (z x).re = (z y).re → (z x).im ≤ (z y).im →
      g y-g x ≤ B*((z y).im-(z x).im))
    (xv : ∀ x y, (z x).im = (z y).im → (z x).re ≤ (z y).re →
      |g y-g x| ≤ C*((z y).re-(z x).re))
    (yv : ∀ x y, (z x).re = (z y).re → (z x).im ≤ (z y).im →
      |f y-f x| ≤ C*((z y).im-(z x).im))
    (neg : A+B < 0) (pc : 0 < C) : S.Subsingleton := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs.compact
  have steady (w : Species) (hw' : w ∈ S) : velocity k m E R w = 0 := by
    obtain ⟨y,hy,mem,dy⟩ := hs.lift w hw'
    by_contra ne
    let x : ℝ → S := fun t => ⟨y t,mem t⟩
    have cx : Continuous x := (continuous_iff_continuousAt.mpr
      (fun t => (dy t).continuousAt)).subtype_mk mem
    let γ := z ∘ x
    have d := proj x dy
    have cg : ContDiff ℝ 1 γ := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (d t).differentiableAt,?_⟩
      unfold γ
      rw [funext fun t => (d t).deriv]
      fun_prop
    have df (t) : (deriv γ t).re = f (x t) := by unfold γ; rw [(d t).deriv]; simp
    have dg (t) : (deriv γ t).im = g (x t) := by unfold γ; rw [(d t).deriv]; simp
    have eq (i j) (h : γ i = γ j) : y i = y j := congrArg Subtype.val (emb h)
    have norep (a r) (e : γ a = γ r) (l : a < r) : False := by
      have na : velocity k m E R (y a) ≠ 0 := by
        intro zero
        have same : y = fun _ => y 0 := funext (path_fixed hs mem dy zero)
        apply ne
        rw [← hy]
        exact (dy 0).unique (by rw [same]; exact hasDerivAt_const _ _)
      obtain ⟨t,lt,ret,mn⟩ := first_hit dy na l (eq a r e)
      apply no_jordan isCompact_univ hz hf hg (fun i _ j _ => xo i j) (fun i _ j _ => yo i j)
        neg lt cg.contDiffOn.absolutelyContinuousOnInterval
        (fun s _ => ⟨x s,mem_univ _,rfl,df s,dg s⟩) (congrArg z (Subtype.ext ret : x a = x t))
      have step (i j) (hi : i ∈ Ico a t) (hj : j ∈ Ico a t) (h : γ i = γ j) (ij : i < j) :
          False := mn (a+(j-i)) (by linarith) (by linarith only [hi.1,hj.2])
            (return_shift hs mem dy (eq i j h) a)
      intro i hi j hj h
      exact le_antisymm (le_of_not_gt (step j i hj hi h.symm)) (le_of_not_gt (step i j hi hj h))
    have inj : Function.Injective γ := fun a r e =>
      le_antisymm (le_of_not_gt (norep r a e.symm)) (le_of_not_gt (norep a r e))
    obtain ⟨K,pk,bd⟩ := energy_bound isCompact_univ ⟨x 0,mem_univ _⟩ hz hf hg
      (fun i _ j _ => xo i j) (fun i _ j _ => yo i j)
      (fun i _ j _ => xv i j) (fun i _ j _ => yv i j) neg pc
    exact no_injective isCompact_univ hz emb.injOn (fun _ => mem_univ _)
      (x := x) rfl cg inj pk (bd x cx (fun _ => mem_univ _) γ rfl cg df dg) hf hg df dg
      (fun i _ j _ a b c d => Subtype.ext (stationary_unique hk he hr hm hs hw i.property j.property
        (rest i a b) (rest j c d)))
  exact fun i hi j hj => stationary_unique hk he hr hm hs hw hi hj (steady _ hi) (steady _ hj)

#print axioms planar_core_criterion
end
end GlobalEnvZ.Crossing.Net.SlowCore
