import AreaGlobal
namespace GlobalEnvZ.Robust
open Nine LeanTheory.CRN LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Set Filter Topology Matrix
open Growth.Jacobian (full)
noncomputable section

abbrev Params := Nine.Rates × ℝ × ℝ × ℝ
abbrev Form := Matrix (Fin 8) (Fin 8) ℝ

def field (p : Params) := velocity p.1 p.2.1 p.2.2.1 p.2.2.2
def core (p : Params) := Critical.Core p.1 p.2.1 p.2.2.1 p.2.2.2
def valid (p : Params) := (∀ i, 0 < p.1 i) ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2
def good (p : Params) := ∃ x, Growth.PositiveSteady p.1 p.2.1 p.2.2.1 p.2.2.2 x ∧
    Chemical.Stable p.1 p.2.1 p.2.2.1 p.2.2.2 x

theorem field_cont : Continuous (Function.uncurry field) := by
  unfold Function.uncurry field
  apply continuous_pi
  intro i
  fin_cases i <;> simp [velocity,envz_field] <;> fun_prop

def linear (p : Params) (x y : Species) := full p.1 p.2.1 ((1/2:ℝ) • (x+y))

set_option maxHeartbeats 900000 in
theorem chord (p : Params) (x y : Species) :
    field p x - field p y = linear p x y *ᵥ (x-y) := by
  unfold linear full field
  rw [envz_jacobian,scalar_apply,← smul_one_eq_diagonal,sub_mulVec,smul_mulVec,one_mulVec]
  ext i
  fin_cases i <;> simp [velocity,envz_field,dotProduct,Fin.sum_univ_succ] <;> ring

theorem linear_cont : Continuous (fun t : Params × Species × Species => linear t.1 t.2.1 t.2.2) := by
  simp only [linear,full,envz_jacobian,scalar_apply,← smul_one_eq_diagonal]
  fun_prop

def rate (P A : Form) (v : Species) := (A *ᵥ v) ⬝ᵥ (P *ᵥ v) + v ⬝ᵥ (P *ᵥ (A *ᵥ v))

theorem rate_cont (P : Form) : Continuous (Function.uncurry (rate P)) := by
  unfold Function.uncurry rate
  simp only [mulVec,dotProduct]
  fun_prop

theorem negative {P A : Form} (e : Aᵀ*P + P*A = -1) {v : Species} (hv : v ≠ 0) :
    rate P A v < 0 := by
  rw [rate,mulVec_dotProduct_eq,← dotProduct_add, mulVec_mulVec,mulVec_mulVec,← add_mulVec,e,
    neg_mulVec,one_mulVec,dotProduct_neg]
  exact neg_neg_of_pos (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hv)))

theorem uniform_near {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {S : Set Y} (hs : IsCompact S) (f : X × Y → ℝ) (c : Continuous f)
    (h : ∀ y ∈ S, f (x,y) < 0) : ∀ᶠ z in 𝓝 x, ∀ y ∈ S, f (z,y) < 0 := by
  have sub : ({x} : Set X) ×ˢ S ⊆ {p | f p < 0} := by
    rintro ⟨a,b⟩ ⟨(rfl : a = x),hb⟩
    exact h b hb
  obtain ⟨U,V,ho,_,ha,hv,hv'⟩ := generalized_tube_lemma isCompact_singleton hs
    (isOpen_lt c continuous_const) sub
  filter_upwards [ho.mem_nhds (ha (mem_singleton x))] with z hz y hy
  exact hv' (show (z,y) ∈ U ×ˢ V from ⟨hz,hv hy⟩)

theorem negative_near {P A : Form} (e : Aᵀ*P + P*A = -1) :
    ∀ᶠ B in 𝓝 A, ∀ v : Species, v ≠ 0 → rate P B v < 0 := by
  have n (v : Species) (h : v ∈ Metric.sphere (0:Species) 1) : rate P A v < 0 :=
    negative e (by intro z; simp [z] at h)
  have near := uniform_near (x := A) (isCompact_sphere (0:Species) 1)
    (fun p => rate P p.1 p.2) (rate_cont P) n
  filter_upwards [near] with B hb v hn
  have pos := norm_pos_iff.mpr hn
  have unit : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Species) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ pos.ne']
  have neg : rate P B (‖v‖⁻¹ • v) < 0 := hb _ unit
  have eq : rate P B (‖v‖⁻¹ • v) = ‖v‖⁻¹^2 * rate P B v := by
    simp only [rate,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  rw [eq] at neg
  exact neg_of_mul_neg_right neg (sq_nonneg _)

theorem diameter {P : Form} (hp : ∀ v, v ≠ 0 → 0 < quad P v)
    {q : Params} {S : Set Species} (hs : core q S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ v, v ≠ 0 → rate P (linear q x y) v < 0) :
    S.Subsingleton := by
  intro a ha b hb
  let f := fun t : Species × Species => quad P (t.1-t.2)
  have c : Continuous f := (continuous_quad P).comp (continuous_fst.sub continuous_snd)
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,ma⟩ := (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(a,b),ha,hb⟩ c.continuousOn
  obtain ⟨g,hg,mg,dg⟩ := hs.lift x hx
  obtain ⟨u,hu,mu,du⟩ := hs.lift y hy
  have mx : IsLocalMax (fun t => quad P (g t-u t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg,hu]
    simpa only [f,Set.mem_ofPred_eq] using ma (show (g t,u t) ∈ S ×ˢ S from ⟨mg t,mu t⟩)
  have z := mx.hasDerivAt_eq_zero (hasDerivAt_quad P ((dg 0).sub (du 0)))
  rw [hg,hu] at z
  have eq : rate P (linear q x y) (x-y) = 0 := by
    rw [rate,← chord]
    exact z
  have same : x-y = 0 := by
    by_contra hn
    exact (hd x hx y hy _ hn).ne eq
  have cmp : quad P (a-b) ≤ quad P (x-y) := by simpa only [f,Set.mem_ofPred_eq] using ma (show (a,b) ∈ S ×ˢ S from ⟨ha,hb⟩)
  rw [same,show quad P 0 = 0 by simp [quad]] at cmp
  by_contra ne
  exact (hp _ (sub_ne_zero.mpr ne)).not_ge cmp

set_option maxHeartbeats 500000 in
theorem small_core {p : Params} {x : Species} (hp : valid p)
    (hx : Growth.PositiveSteady p.1 p.2.1 p.2.2.1 p.2.2.2 x) :
    ∃ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 p, ∀ S, core q S → S ⊆ V → S.Subsingleton := by
  have hm := hp.2.1
  have hur := Growth.Jacobian.full_hurwitz _ _ _ hm
    (Growth.Jacobian.balanced_hurwitz hp.1 hm.le hx)
  obtain ⟨P,eq,_,pos⟩ := converse_lyapunov hur
  have h : Tendsto (fun t : Params × Species × Species => linear t.1 t.2.1 t.2.2)
      (𝓝 (p,x,x)) (𝓝 (full p.1 p.2.1 x)) := by
    have e : linear p x x = full p.1 p.2.1 x := by
      unfold linear
      rw [← two_smul ℝ x,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
    rw [← e]
    exact linear_cont.continuousAt
  have near := h.eventually (negative_near eq)
  obtain ⟨U,hu,W,hw,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨A,ha,B,hb,sub'⟩ := mem_nhds_prod_iff.mp hw
  refine ⟨A ∩ B,inter_mem ha hb,?_⟩
  filter_upwards [hu] with q hq S hs hv
  apply diameter pos hs
  intro y hy z hz
  simpa only [Set.mem_ofPred_eq] using sub (show (q,y,z) ∈ U ×ˢ W from ⟨hq,sub' ⟨(hv hy).1,(hv hz).2⟩⟩)

#print axioms small_core

end
end GlobalEnvZ.Robust
