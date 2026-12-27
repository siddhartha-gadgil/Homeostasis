import AreaScore
import AreaInward
namespace GlobalEnvZ.Area
open Nine Set Filter Topology
noncomputable section

/-- For a displacement δ w, use reference speed 1+δ q. Here u is velocity,
c its time derivative, and B is the scaled velocity difference. -/
def denom (δ : ℝ) (u c w : X) := u ⬝ᵥ u - δ*(c ⬝ᵥ w)
def adjust (a δ : ℝ) (u c w B : X) :=
  (a*(u ⬝ᵥ w) + c ⬝ᵥ w + u ⬝ᵥ B) / denom δ u c w

def remainder (δ q : ℝ) (u c w B A : X) : Space :=
  (δ*q) • wedge c w + wedge u (B-A)

variable {u c w B A : X} {a δ q t : ℝ}

theorem phase_adjust (hd : denom δ u c w ≠ 0) (hq : q = adjust a δ u c w B) :
    ((1+δ*q) • c) ⬝ᵥ w + u ⬝ᵥ (B - q • u) = -a*(u ⬝ᵥ w) := by
  have e := (eq_div_iff hd).mp hq
  unfold denom at e
  rw [smul_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  linear_combination -e

theorem pair_deriv {x y : ℝ → X} {v z : X} (hx : HasDerivAt x v t) (hy : HasDerivAt y z t) :
    HasDerivAt (fun s => x s ⬝ᵥ y s) (v ⬝ᵥ y t + x t ⬝ᵥ z) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy i)

theorem adjusted_deriv {x y : ℝ → X} {m : ℝ} {F : X → X}
    (hx : HasDerivAt x ((1+δ*q) • c) t) (hy : HasDerivAt y (B-q • x t) t)
    (hc : c = F (x t) - m • x t) :
    HasDerivAt (fun s => wedge (x s) (y s))
      (changes F (x t) (y t) - (2*m) • wedge (x t) (y t) +
        remainder δ q (x t) c (y t) B (F (y t) - m • y t)) t := by
  rw [hasDerivAt_pi] at hx hy ⊢
  intro i
  convert ((hx (left i)).mul (hy (right i))).sub ((hx (right i)).mul (hy (left i))) using 1
  · rfl
  simp [changes,remainder,wedge,hc]
  ring

theorem adjusted_step {x y : ℝ → X} {m : ℝ} {F : X → X}
    (hm : 0 < m) (hs : Controls Cert.data.ball F)
    (hx : HasDerivAt x ((1+δ*q) • c) t) (hy : HasDerivAt y (B-q • x t) t)
    (hc : c = F (x t) - m • x t)
    (hd : denom δ (x t) c (y t) ≠ 0)
    (hq : q = adjust (2*m) δ (x t) c (y t) B)
    (hp : 0 < score (x t) (y t))
    (he : gauge Cert.data.ball
      (remainder δ q (x t) c (y t) B (F (y t) - m • y t)) < 2*m*score (x t) (y t)) :
    ∀ᶠ s in 𝓝[>] t, score (x s) (y s) < score (x t) (y t) := by
  obtain ⟨g,hg,hh,hg'⟩ := hs
  have dp := pair_deriv hx hy
  rw [phase_adjust hd hq] at dp
  have dw := adjusted_deriv hx hy hc
  rw [← hg'] at dw
  exact tube_step (f := fun s => wedge (x s) (y s)) (p := fun s => x s ⬝ᵥ y s)
    body hg hh (by positivity : 0 < 2*m) hp he rfl dw dp

#print axioms adjusted_step

def Ready (m δ : ℝ) (u c w B A : X) : Prop :=
  denom δ u c w ≠ 0 ∧ gauge Cert.data.ball
    (remainder δ (adjust (2*m) δ u c w B) u c w B A) < 2*m*score u w

set_option maxHeartbeats 700000 in
theorem ready_near {ι : Type} {L : Filter ι} {m : ℝ} (hm : 0 < m)
    {d : ι → ℝ} {U C W P T : ι → X}
    (hu : u ≠ 0) (hw : w ≠ 0)
    (hd : Tendsto d L (𝓝 0)) (hv : Tendsto U L (𝓝 u))
    (hc : Tendsto C L (𝓝 c)) (hy : Tendsto W L (𝓝 w))
    (hb : Tendsto P L (𝓝 A)) (ha : Tendsto T L (𝓝 A)) :
    ∀ᶠ i in L, Ready m (d i) (U i) (C i) (W i) (P i) (T i) := by
  have dot {f g : ι → X} {x y : X} (hf : Tendsto f L (𝓝 x)) (hg : Tendsto g L (𝓝 y)) :
      Tendsto (fun i => f i ⬝ᵥ g i) L (𝓝 (x ⬝ᵥ y)) := by
    have h : Continuous (fun p : X × X => p.1 ⬝ᵥ p.2) := by unfold dotProduct; fun_prop
    simpa only [Function.comp_def] using h.continuousAt.tendsto.comp (hf.prodMk_nhds hg)
  have hn : denom 0 u c w ≠ 0 := by simp [denom,dotProduct_self_eq_zero,hu]
  have hden : Tendsto (fun i => denom (d i) (U i) (C i) (W i)) L (𝓝 (denom 0 u c w)) := by
    exact (dot hv hv).sub (hd.mul (dot hc hy))
  have hq : Tendsto (fun i => adjust (2*m) (d i) (U i) (C i) (W i) (P i)) L
      (𝓝 (adjust (2*m) 0 u c w A)) := by
    unfold adjust
    apply Tendsto.div _ hden hn
    exact (((dot hv hy).const_mul (2*m)).add (dot hc hy)).add (dot hv hb)
  have hrem : Tendsto (fun i => remainder (d i) (adjust (2*m) (d i) (U i) (C i) (W i) (P i))
      (U i) (C i) (W i) (P i) (T i)) L (𝓝 (0 : Space)) := by
    have cw : Continuous (Function.uncurry wedge) := by unfold Function.uncurry wedge; fun_prop
    have hr := ((hd.mul hq).smul (cw.continuousAt.tendsto.comp (hc.prodMk_nhds hy))).add
      (cw.continuousAt.tendsto.comp (hv.prodMk_nhds (hb.sub ha)))
    have zero : wedge u 0 = 0 := by ext; simp [wedge]
    simpa only [Function.comp_def,Function.uncurry,zero_mul,zero_smul,zero_add,sub_self,zero,
      remainder] using hr
  have hg := (continuous_gauge body.cv body.neighborhood).continuousAt.tendsto.comp hrem
  have hs := (score_cont.continuousAt.tendsto.comp (hv.prodMk_nhds hy)).const_mul (2*m)
  have hlt := hg.eventually_lt hs (by
    rw [gauge_zero]
    exact mul_pos (by positivity) (score_pos hu hw))
  exact (hden.eventually (isOpen_ne.mem_nhds hn)).and hlt

end
end GlobalEnvZ.Area
