import NucleotideGauge
import NineProject
namespace GlobalEnvZ.Nucleotide.Shape
open GlobalEnvZ.Nine
noncomputable section

variable (p : Shape)

theorem extra_project (j : Fin 3) (hj : j = 1 ∨ j = 2) {x : X} {l : ℝ}
    (hx : p.Extra x l) : p.costOf (projection j x) ≤ l := by
  change p.costOf (update j x) ≤ l
  cases hx with
  | pure =>
    rcases hj with rfl|rfl
    · have eq : update 1 pureC = 0 := by ext i; fin_cases i <;> rfl
      rw [eq]
      exact gauge_zero.le.trans (zero_le_one.trans p.rho)
    · simpa [update,pureC,vec] using p.extra_cost .pure
  | @top a z t c u =>
    rcases hj with rfl|rfl
    · exact p.extra_cost (.top ⟨u.a0,u.z0,u.t0,u.mass,u.upper,zero_le_one,le_rfl⟩)
    · simpa [update,vec] using p.extra_cost (.top u)
  | @single a z t c v lo hi =>
    rcases hj with rfl|rfl
    · exact p.extra_cost (.single v zero_le_one le_rfl)
    · have ht : Trap p.d 1 1 0 0 c :=
        ⟨zero_le_one,le_rfl,le_rfl,by ring,by simpa using p.dp.le,lo,hi⟩
      simpa [update,vec,sub_eq_add_neg,add_comm,Z] using p.extra_cost (.pair ht v)
  | @pair a z t b y r c u v =>
    rcases hj with rfl|rfl
    · exact p.extra_cost (.pair ⟨u.a0,u.z0,u.t0,u.mass,u.upper,zero_le_one,le_rfl⟩ v)
    · simpa [update,vec] using p.extra_cost (.pair u v)

theorem project (j : Fin 3) (hj : j = 1 ∨ j = 2) (x : X) (hx : x ∈ p.ball) :
    projection j x ∈ p.ball := by
  refine p.extend (projection j) ?_ x hx
  intro y hy
  rcases hy with ⟨hb,hw⟩|⟨u,l,hu,rfl⟩
  · obtain ⟨a,z,t,h,w,c,rfl⟩ : ∃ a z t h w c, y = vec a z t h w c :=
      ⟨y 0,y 1,y 2,y 3,y 4,y 5,by ext i; fin_cases i <;> rfl⟩
    change LiftedCone p.q (p.q-p.r) p.g p.s a z t h w c at hb
    rcases hj with rfl|rfl
    · exact p.atom (Or.inl ⟨⟨hb.a0,hb.z0,hb.t0,hb.h0,hb.w0,
        (hb.lower.trans (add_le_add_right hb.upper _)),le_rfl⟩,hw⟩)
    · exact p.member ((p.bind_output (a := a) (h := h) (w := w) hb).trans hw)
  · rw [map_smul]
    exact p.normalize hu (p.extra_project j hj hu)

theorem safe (j : Fin 3) (hj : j = 1 ∨ j = 2) :
    Flow.Safe p.ball (fun x => projection j x - x) := by
  refine ⟨1,one_pos,fun x hx => ?_⟩
  simpa using p.project j hj x hx

#print axioms safe
end
end GlobalEnvZ.Nucleotide.Shape
