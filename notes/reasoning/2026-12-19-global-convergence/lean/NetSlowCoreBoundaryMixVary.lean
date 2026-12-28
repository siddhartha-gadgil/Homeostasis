import NetSlowCoreBoundaryMixRatio
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Mixed
variable {α y : ℝ}

theorem moves (ha : 0 ≤ α) (hb : α ≤ 1) : varies (read α) := by
  rcases ha.eq_or_lt with z|pa
  · subst α
    rw [show read 0 = fun x => x 6 by funext x; simp [read]]
    exact free_varies
  rintro ⟨k,m,E,R,p⟩ S ⟨c,ne⟩ h y
  obtain ⟨x,hx⟩ := ne
  obtain ⟨_,hk,hm,he,hp,tp,_⟩ := h x hx
  have out : p ∉ S := fun a => (h p a).2.2.2.2.2.2.2 rfl
  have hw : m = 0 → ∀ w ∈ S, 0 < Critical.W k w :=
    fun e w i => (h w i).2.2.2.2.2.2.1 e
  have pos := adp hk hm he c hw
  have u := support_of_core c ⟨x,hx⟩
  by_contra! flat
  have hy : 0 ≤ y := (flat x hx) ▸ add_nonneg (u.nn _ hx 6) (mul_nonneg pa.le (u.nn _ hx 7))
  obtain ⟨b,i,hi,bi,mi,xi,di⟩ := peak hk pa.le hb u flat 1
  obtain ⟨d,j,hj,dj,mj,xj,dj'⟩ := peak hk pa.le hb u flat (-1)
  simp only [one_mul,neg_one_mul,neg_eq_zero] at bi mi xi di dj mj xj dj'
  obtain ⟨l,hl,a⟩ := core_joint hk hm he hp tp c ⟨x,hx⟩ hw out one_ne_zero
  obtain ⟨r,hr,f⟩ := core_joint hk hm he hp tp c ⟨x,hx⟩ hw out (s := -1) (by norm_num)
  have gap : j 7 < i 7 := by
    linarith only [bi,dj,mi l hl,mj r hr,(lt_min_iff.mp a).1,(lt_min_iff.mp f).1]
  have t := ratio hk hm pa (pos i hi) (u.nn _ hj 7) (pos j hj) gap
    ((flat i hi).trans (flat j hj).symm) di dj'
  have o := order hk hm he hy b d (bi.symm ▸ u.nn _ hi 7)
    (by rw [dj,neg_neg]; exact u.nn _ hj 7) (by rw [bi,dj]; linarith only [gap])
  rw [bi,dj,neg_neg] at o
  linarith only [o,t,mul_le_mul_of_nonneg_right xi (u.nn _ hj 7),
    mul_le_mul_of_nonneg_right xj (u.nn _ hi 7)]

end Mixed
#print axioms Mixed.moves
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
