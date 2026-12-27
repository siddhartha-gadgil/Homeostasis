import NineStep

namespace GlobalEnvZ.Nine
noncomputable section

def update (j : Fin 3) (x : X) : X :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  ![vec a z t h w (-a-z-t-h),vec a z t h w w,vec (a+h+w) z t (-w) w (x 5)] j

def projection (j : Fin 3) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := update j
    map_add' := by
      intro x y
      ext i
      fin_cases j <;> fin_cases i <;> simp [update,vec] <;> ring!
    map_smul' := by
      intro c x
      ext i
      fin_cases j <;> fin_cases i <;> simp [update,vec] <;> ring! }

namespace Shape
variable (p : Shape)

theorem transfer {a z t h w c u : ℝ}
    (hx : vec a z t h w c ∈ p.atoms) (hl : -a-z-t-h ≤ u) (hr : u ≤ w) :
    vec a z t h w u ∈ p.atoms := by
  rcases hx with ⟨hb,hw⟩|⟨he,hf,ht⟩
  · change LiftedCone p.b p.l p.g p.s a z t h w c at hb
    have hp : 0 ≤ a+z+t+h := by
      linarith only [hb.a0,hb.z0,hb.t0,mul_nonneg (sub_nonneg.mpr p.small.le) hb.h0]
    have hz : 0 ≤ a+z+h := by
      linarith only [hb.a0,hb.z0,mul_nonneg (sub_nonneg.mpr p.small.le) hb.h0,
        mul_nonneg p.sp.le hb.h0]
    have hu : 0 ≤ p.b*(a+z+h)+p.l*t+u := by
      linarith only [hl,mul_le_mul_of_nonneg_right p.low hp,mul_le_mul_of_nonneg_right p.high hz]
    left
    exact ⟨⟨hb.a0,hb.z0,hb.t0,hb.h0,hb.w0,hu,hr⟩,hw⟩
  · change h = -1 at he
    change w = 1 at hf
    change Trap p.d 1 a z t c at ht
    right
    exact ⟨he,hf,ht.a0,ht.z0,ht.t0,ht.mass,ht.upper,
      show 0 ≤ u by linarith [ht.mass],show u ≤ 1 by linarith⟩

theorem project (j : Fin 3) (x : X) (hx : x ∈ p.ball) : projection j x ∈ p.ball := by
  refine p.extend (projection j) ?_ x hx
  intro y hy
  obtain ⟨a,z,t,h,w,c,rfl⟩ : ∃ a z t h w c, y = vec a z t h w c :=
    ⟨y 0,y 1,y 2,y 3,y 4,y 5,by ext i; fin_cases i <;> rfl⟩
  have he : -a-z-t-h ≤ w := by
    rcases hy with ⟨hb,_⟩|⟨he,hf,ht⟩
    · change LiftedCone p.b p.l p.g p.s a z t h w c at hb
      linarith only [hb.a0,hb.z0,hb.t0,hb.w0,mul_nonneg (sub_nonneg.mpr p.small.le) hb.h0]
    · change h = -1 at he
      change w = 1 at hf
      change Trap p.d 1 a z t c at ht
      linarith [ht.mass]
  fin_cases j
  · exact p.atom (p.transfer hy le_rfl he)
  · exact p.atom (p.transfer hy he le_rfl)
  · change vec (a+h+w) z t (-w) w c ∈ p.ball
    rcases hy with ⟨hb,hw⟩|⟨he,hf,ht⟩
    · exact p.member ((p.bind_output (a := a) (h := h) (w := w) hb).trans hw)
    · change h = -1 at he
      change w = 1 at hf
      rw [hf,he,neg_add_cancel_right]
      exact p.atom (Or.inr ⟨rfl,rfl,ht⟩)

theorem safe (j : Fin 3) :
    Flow.Safe p.ball (fun x => projection j x - x) := by
  refine ⟨1,one_pos,fun x hx => ?_⟩
  simpa using p.project j x hx

#print axioms safe
end Shape
end
end GlobalEnvZ.Nine
