import AreaEnvelope
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


def feed (J m E : ℝ) (x : Species) := J*x 5 + m*E
def flux (b I J m : ℝ) (x : Species) := b*x 3*x 4 - (I+J+m)*x 5
def logRate (b I J m E : ℝ) (x : Species) :=
  J*flux b I J m x / feed J m E x

variable (h : Support (rates b I J l) m E R S)
include h

theorem Support.feed_pos (hj : 0 < J) (hm : 0 < m) (he : 0 < E) {x} (hx : x ∈ S) :
    0 < feed J m E x :=
  add_pos_of_nonneg_of_pos (mul_nonneg hj.le (h.nn x hx 5)) (mul_pos hm he)

theorem Support.ratio_max (hj : 0 < J) (hm : 0 < m) (he : 0 < E)
    (f g : Species → ℝ) (hf : Continuous f)
    (df : ∀ (z : ℝ → Species) (x : Species), z 0 = x →
      HasDerivAt z (velocity (rates b I J l) m E R x) 0 →
      HasDerivAt (fun t => f (z t)) (g x) 0) :
    ∃ x ∈ S, (∀ y ∈ S, f y / feed J m E y ≤ f x / feed J m E x) ∧
      g x = logRate b I J m E x * f x := by
  have co : ContinuousOn (fun y => f y / feed J m E y) S :=
    hf.continuousOn.div (by unfold feed; fun_prop) (fun _ hx => (h.feed_pos hj hm he hx).ne')
  obtain ⟨x,hx,ma⟩ := h.compact.exists_isMaxOn h.ne co
  obtain ⟨z,hz,dz,hs⟩ := h.curve x hx
  refine ⟨x,hx,fun _ hy => ma hy,?_⟩
  have ex : IsLocalMax (fun t => f (z t) / feed J m E (z t)) 0 := by
    filter_upwards [hs] with t ht
    change f (z t) / _ ≤ f (z 0) / _
    rw [hz]
    exact ma ht
  have den : HasDerivAt (fun t => feed J m E (z t)) (J*flux b I J m x) 0 := by
    have e : velocity (rates b I J l) m E R x 5 = flux b I J m x := by
      simp [velocity,rates,envz_field,flux]
      ring
    rw [← e]
    exact ((hasDerivAt_pi.mp dz 5).const_mul J).add_const (m*E)
  have pos := h.feed_pos hj hm he hx
  have eq := ex.hasDerivAt_eq_zero ((df z x hz dz).div den (by rw [hz]; exact pos.ne'))
  rw [hz,div_eq_zero_iff] at eq
  unfold logRate
  field_simp
  linarith only [eq.resolve_right (pow_ne_zero _ pos.ne')]

def fluxD (b I J l m E R : ℝ) (x : Species) :=
  let v := velocity (rates b I J l) m E R x
  b*v 3*x 4 + b*x 3*v 4 - (I+J+m)*v 5

theorem Support.rate_extreme (hj : 0 < J) (hm : 0 < m) (he : 0 < E)
    {α : ℝ} (ha : α ≠ 0) :
    ∃ x ∈ S, (∀ y ∈ S, α*logRate b I J m E y ≤ α*logRate b I J m E x) ∧
      (I+J+m+b*x 4+b*x 3+logRate b I J m E x)*logRate b I J m E x * feed J m E x =
      J*(b*x 4*(x 2-J*x 5-m*(x 3+x 5)) + b*x 3*(x 7-J*x 5+m*(x 6+x 7))) := by
  have d (z : ℝ → Species) (x : Species) (hz : z 0 = x)
      (dz : HasDerivAt z (velocity (rates b I J l) m E R x) 0) :
      HasDerivAt (fun t => α*(J*flux b I J m (z t))) (α*(J*fluxD b I J l m E R x)) 0 := by
    have p := hasDerivAt_pi.mp dz
    have w := (((p 3).const_mul b).mul (p 4)).sub ((p 5).const_mul (I+J+m))
    rw [hz] at w
    exact (w.const_mul J).const_mul α
  obtain ⟨x,hx,mx,dx⟩ := h.ratio_max hj hm he (fun x => α*(J*flux b I J m x)) (fun x => α*(J*fluxD b I J l m E R x)) (by unfold flux; fun_prop) d
  refine ⟨x,hx,fun y hy => by simpa only [logRate,mul_div_assoc] using mx y hy,?_⟩
  have eq : J*fluxD b I J l m E R x = logRate b I J m E x*(J*flux b I J m x) :=
    mul_left_cancel₀ ha (by linarith only [dx])
  have e : logRate b I J m E x * feed J m E x = J*flux b I J m x :=
    div_mul_cancel₀ _ (h.feed_pos hj hm he hx).ne'
  have r := (h.mass hx).2
  rw [mul_assoc,e]
  simp only [fluxD,velocity,envz_field,rates] at eq
  norm_num [flux] at eq ⊢
  linear_combination -eq - J*b*x 3*m*r

#print axioms Support.rate_extreme

theorem Support.rate_lower (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hm : 0 < m)
    (he : 0 < E) : ∀ y ∈ S, -J ≤ logRate b I J m E y := by
  obtain ⟨x,hx,lo,eq⟩ := h.rate_extreme hj hm he (α := -1) (by norm_num)
  have nn : ∀ i, 0 ≤ x i := h.nn x hx
  have f := h.feed_pos hj hm he hx
  have q : 0 < I+J+m+logRate b I J m E x := by
    apply pos_of_mul_pos_left _ f.le
    rw [add_mul,show logRate b I J m E x * feed J m E x = J*flux b I J m x from
      div_mul_cancel₀ _ f.ne']
    unfold feed flux
    linarith only [mul_pos (by positivity : 0 < I+J+m) (mul_pos hm he),
      mul_nonneg hj.le (mul_nonneg (mul_nonneg hb.le (nn 3)) (nn 4))]
  intro y hy
  by_contra! bad
  have neg : logRate b I J m E x < -J := by linarith only [lo y hy,bad]
  have u : -(feed J m E x) ≤ x 2-J*x 5-m*(x 3+x 5) := by
    unfold feed
    linarith only [nn 2,mul_le_mul_of_nonneg_left
      (show x 3+x 5 ≤ E by linarith [(h.mass hx).1,nn 0,nn 1,nn 2,nn 7]) hm.le]
  have v : -(feed J m E x) ≤ x 7-J*x 5+m*(x 6+x 7) := by
    unfold feed
    linarith only [nn 7,mul_pos hm he,mul_nonneg hm.le (add_nonneg (nn 6) (nn 7))]
  have w := mul_nonneg hb.le (nn 4)
  have z := mul_nonneg hb.le (nn 3)
  have p := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left neg
    (show 0 < I+J+m+b*x 4+b*x 3+logRate b I J m E x by linarith only [q,w,z])) f
  linarith only [eq,p,mul_pos hj (mul_pos q f),
    mul_le_mul_of_nonneg_left u (mul_nonneg hj.le w),
    mul_le_mul_of_nonneg_left v (mul_nonneg hj.le z)]

#print axioms Support.rate_lower

theorem Support.rate_upper (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hm : 0 < m)
    (he : 0 < E) {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ x ∈ S, J*x 2 ≤ C*feed J m E x)
    (hh : ∀ x ∈ S, J*(x 7+m*(x 6+x 7)) ≤ C*feed J m E x) :
    ∀ y ∈ S, logRate b I J m E y ≤ C := by
  obtain ⟨x,hx,up,eq⟩ := h.rate_extreme hj hm he (α := 1) one_ne_zero
  have nn : ∀ i, 0 ≤ x i := h.nn x hx
  have f := h.feed_pos hj hm he hx
  intro y hy
  by_contra! bad
  have high : C < logRate b I J m E x := by linarith only [bad,up y hy]
  have q := hc.trans_lt high
  have w := mul_nonneg hb.le (nn 4)
  have z := mul_nonneg hb.le (nn 3)
  have u : J*(x 2-J*x 5-m*(x 3+x 5)) ≤ C*feed J m E x := by
    apply le_trans _ (ht x hx)
    apply mul_le_mul_of_nonneg_left _ hj.le
    linarith only [mul_nonneg hj.le (nn 5),mul_nonneg hm.le (add_nonneg (nn 3) (nn 5))]
  have v : J*(x 7-J*x 5+m*(x 6+x 7)) ≤ C*feed J m E x := by
    apply le_trans _ (hh x hx)
    apply mul_le_mul_of_nonneg_left _ hj.le
    linarith only [mul_nonneg hj.le (nn 5)]
  linarith only [eq,mul_le_mul_of_nonneg_left u w,mul_le_mul_of_nonneg_left v z,
    mul_pos (by positivity : 0 < I+J+m+logRate b I J m E x) (mul_pos q f),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right high.le f.le) (add_nonneg w z)]

#print axioms Support.rate_upper

end
end GlobalEnvZ.Area
