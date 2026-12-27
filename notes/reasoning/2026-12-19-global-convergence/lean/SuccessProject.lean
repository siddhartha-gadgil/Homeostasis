import SuccessMix
import NineProject

namespace GlobalEnvZ.Success.Shape
open GlobalEnvZ.Nine
noncomputable section

variable (p : Shape)

theorem extra_project (j : Fin 3) {x : X} (hx : p.Extra x) :
    p.Extra (projection j x) := by
  change p.Extra (update j x)
  cases hx with
  | @single a z t c v lo hi =>
    have hm := v.mass
    fin_cases j <;> simp [update,vec]
    · exact .single v (by linarith) (by linarith)
    · exact .single v zero_le_one le_rfl
    · have ht : Trap p.d 1 1 0 0 c :=
        ⟨zero_le_one,le_rfl,le_rfl,by ring,by simpa using p.dp.le,lo,hi⟩
      simpa [vec,sub_eq_add_neg,add_comm] using Extra.pair ht v
  | @pair a z t b y r c u v =>
    have hm := u.mass
    have hn := v.mass
    fin_cases j <;> simp [update,vec]
    · exact .pair ⟨u.a0,u.z0,u.t0,hm,u.upper,by linarith,by linarith⟩ v
    · exact .pair ⟨u.a0,u.z0,u.t0,hm,u.upper,zero_le_one,le_rfl⟩ v
    · exact .pair u v

theorem project (small : p.g+p.s < 1) (j : Fin 3) (x : X) (hx : x ∈ p.ball) :
    projection j x ∈ p.ball := by
  refine p.extend (projection j) ?_ x hx
  intro y hy
  rcases hy with h|h|rfl|⟨u,hu,rfl⟩
  · obtain ⟨a,z,t,h',w,c,rfl⟩ : ∃ a z t h w c, y = vec a z t h w c :=
      ⟨y 0,y 1,y 2,y 3,y 4,y 5,by ext i; fin_cases i <;> rfl⟩
    obtain ⟨hb,hw⟩ := h
    change Cone p.δ p.g p.s a z t h' w c at hb
    have hp : 0 ≤ a+z+t+h' := by
      linarith only [hb.a0,hb.z0,hb.t0,mul_nonneg (sub_nonneg.mpr small.le) hb.h0]
    have hz : 0 ≤ a+z+h' := by
      linarith only [hb.a0,hb.z0,mul_nonneg (sub_nonneg.mpr small.le) hb.h0,
        mul_nonneg p.sp.le hb.h0]
    have lift (u : ℝ) (hl : -a-z-t-h' ≤ u) (hr : u ≤ w) :
        vec a z t h' w u ∈ p.ball := by
      have hc : Cone p.δ p.g p.s a z t h' w u :=
        ⟨hb.a0,hb.z0,hb.t0,hb.h0,hb.w0,by linarith only [hl,mul_nonneg p.delta.le hz],hr⟩
      exact p.atom (Or.inl ⟨hc,hw⟩)
    have he : -a-z-t-h' ≤ w := by linarith [hb.w0]
    fin_cases j
    · exact lift _ le_rfl he
    · exact lift _ he le_rfl
    · exact p.member ((p.bind_output (a := a) (h := h') (w := w) hb).trans hw)
  · obtain ⟨a,z,t,h',w,c,rfl⟩ : ∃ a z t h w c, y = vec a z t h w c :=
      ⟨y 0,y 1,y 2,y 3,y 4,y 5,by ext i; fin_cases i <;> rfl⟩
    change h' = -1 ∧ w = 1 ∧ Trap p.d 1 a z t c at h
    obtain ⟨rfl,rfl,u⟩ := h
    apply p.atom
    right; left
    change p.top (update j _)
    fin_cases j <;> simp [update,vec,top]
    · exact ⟨u.a0,u.z0,u.t0,u.mass,u.upper,by linarith [u.mass],by linarith [u.mass]⟩
    · exact ⟨u.a0,u.z0,u.t0,u.mass,u.upper,zero_le_one,le_rfl⟩
    · exact u
  · have hz : (0 : X) ∈ p.ball := mem_of_mem_nhds p.neighborhood
    change update j pureC ∈ p.ball
    have eq : vec 0 0 0 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
    fin_cases j
    · simpa [update,pureC,vec] using (eq.symm ▸ hz : vec 0 0 0 0 0 0 ∈ p.ball)
    · simpa [update,pureC,vec] using (eq.symm ▸ hz : vec 0 0 0 0 0 0 ∈ p.ball)
    · simpa [update,pureC,vec] using p.member p.pure_cost
  · rw [map_smul]
    exact p.atom (Or.inr (Or.inr (Or.inr ⟨_,p.extra_project j hu,rfl⟩)))

theorem safe (small : p.g+p.s < 1) (j : Fin 3) :
    Flow.Safe p.ball (fun x => projection j x - x) := by
  refine ⟨1,one_pos,fun x hx => ?_⟩
  simpa using p.project small j x hx

#print axioms safe
end
end GlobalEnvZ.Success.Shape
