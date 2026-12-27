import NetSlowCoreJordan
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

variable {d : ℂ} {F : ℂ → ℝ}

theorem Down.clip (hf : Down d F) {M ε : ℝ} (pm : 0 < M) (pe : 0 < ε) (e : ε ≤ 1) :
    ∃ G, Down d G ∧ (∀ z, |G z| ≤ M+1) ∧ ∀ z, |F z| ≤ M → |G z-F z| ≤ ε := by
  have l : Down d (fun _ => -M) := ⟨contDiff_const,fun _ _ _ => le_rfl⟩
  have u : Down (-d) (fun _ => -M) := ⟨contDiff_const,fun _ _ _ => le_rfl⟩
  have a := ((hf.merge l pe).flip.merge u pe).flip
  rw [neg_neg] at a
  refine ⟨_,a,?_,?_⟩
  · intro z
    obtain ⟨x,y⟩ := soft_bounds pe (F z) (-M)
    obtain ⟨p,q⟩ := soft_bounds pe (-smoothMax ε (F z) (-M)) (-M)
    rw [max_le_iff] at x p
    have r : max (-smoothMax ε (F z) (-M)) (-M) ≤ M := max_le (by linarith) (by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro z hz
  obtain ⟨r,s⟩ := abs_le.mp hz
  obtain ⟨x,y⟩ := soft_bounds pe (F z) (-M)
  rw [max_eq_left r] at x y
  obtain ⟨p,q⟩ := soft_bounds pe (-smoothMax ε (F z) (-M)) (-M)
  rw [max_le_iff] at p
  have h : max (-smoothMax ε (F z) (-M)) (-M) ≤ -F z := max_le (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bounded_slope {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → ℂ} {f : X → ℝ} {a : ℝ}
    (hs : IsCompact S) (ns : S.Nonempty) (hz : Continuous z) (hf : Continuous f)
    {r s : ℂ → ℝ} (hr : ContDiff ℝ 1 r) (ht : ContDiff ℝ 1 s)
    (ar : ∀ z : ℂ, ∀ t : ℝ, r (z+t • d) = r z+t)
    (at' : ∀ z : ℂ, ∀ t : ℝ, s (z+t • d) = s z)
    (ord : ∀ x ∈ S, ∀ y ∈ S, s (z x) = s (z y) → r (z x) ≤ r (z y) →
      f y-f x ≤ a*(r (z y)-r (z x))) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε →
      ∃ F : ℂ → ℝ, ContDiff ℝ 1 F ∧ (∀ u, fderiv ℝ F u d ≤ a) ∧
        (∀ x ∈ S, |F (z x)-f x| ≤ ε) ∧ ∀ u, |F u| ≤ M+|a*r u| := by
  have h : Continuous (fun x => f x-a*r (z x)) :=
    hf.sub (continuous_const.mul (hr.continuous.comp hz))
  obtain ⟨w,_,mx⟩ := hs.exists_isMaxOn ns h.abs.continuousOn
  let N := |f w-a*r (z w)|+1
  have pn : 0 < N := by unfold N; positivity
  refine ⟨N+1,by positivity,?_⟩
  intro ε pe
  let e := min 1 (ε/2)
  have p : 0 < e := lt_min zero_lt_one (half_pos pe)
  obtain ⟨G,hG,fit⟩ := down_approx hs ns hz h (down_pair hr ht ar at' (by
    intro x hx y hy l v
    linarith only [ord x hx y hy l v])) p
  obtain ⟨U,hU,bd,approx⟩ := hG.clip pn p (min_le_left _ _)
  have reg : ContDiff ℝ 1 (fun x => U x+a*r x) := hU.1.add (contDiff_const.mul hr)
  refine ⟨_,reg,dir_le reg ?_,?_,fun u => (abs_add_le _ _).trans (add_le_add (bd u) le_rfl)⟩
  · intro u t ht
    rw [ar]
    linarith only [hU.2 u t ht]
  intro x hx
  have v := fit x hx
  have l : |f x-a*r (z x)| ≤ |f w-a*r (z w)| := mx hx
  have t : |G (z x)| ≤ N := by
    unfold N
    linarith only [v,l,abs_sub_abs_le_abs_sub (G (z x)) (f x-a*r (z x)),show e ≤ 1 from min_le_left _ _]
  have q := abs_le.mp (approx _ t)
  have z' := abs_lt.mp v
  apply abs_le.mpr
  constructor <;> linarith only [q.1,q.2,z'.1,z'.2,show e ≤ ε/2 from min_le_right _ _]

#print axioms bounded_slope
end
end GlobalEnvZ.Crossing.Net.SlowCore
