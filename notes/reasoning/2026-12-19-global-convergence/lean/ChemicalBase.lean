import NineBase
import SuccessProject
import ChemicalPair
import ChemicalCone
import ChemicalRates

namespace GlobalEnvZ.Chemical
open Nine Success
noncomputable section

structure Config (k : Rates) where
  pos : ∀ i, 0 < k i
  d : ℝ
  g : ℝ
  s : ℝ
  δ : ℝ
  U : ℝ
  up : 0 < U
  v : ℝ
  vp : 0 ≤ v
  width : d = K k/k 3
  floor : floorRate (k 2) (k 3) (k 4) (k 7) (K k) (k 10) ≤ k 6+v
  test : Success.Test (k 0) (k 1) (k 2) (k 3) (k 4) U (k 7) (K k) (k 10) d g s δ

variable {k : Rates}

def Config.shape (q : Config k) : Success.Shape where
  δ := k 4/(k 3+k 2)
  ρ := 1+(k 6+q.v)/k 7
  delta := div_pos (q.pos 4) (add_pos (q.pos 3) (q.pos 2))
  rho := le_add_of_nonneg_right (div_pos (add_pos_of_pos_of_nonneg (q.pos 6) q.vp) (q.pos 7)).le
  b := 1
  l := 1
  low := le_rfl
  high := le_rfl
  small := q.test.small
  α := k 2*k 4/(k 1*(k 3+k 4))
  β := k 10/K k
  θ := k 3/(k 3+k 4)
  d := q.d
  g := q.g
  s := q.s
  ap := div_pos (mul_pos (q.pos 2) (q.pos 4))
    (mul_pos (q.pos 1) (add_pos (q.pos 3) (q.pos 4)))
  bp := div_pos (q.pos 10) (add_pos (q.pos 9) (q.pos 10))
  tp := div_pos (q.pos 3) (add_pos (q.pos 3) (q.pos 4))
  dp := q.test.width.1
  gp := q.test.gp
  sp := q.test.sp
  cost := q.test.cost

def adjusted (k : Rates) (L v : ℝ) (x : X) :=
  vec (k 1*x 1-(k 0+L)*x 0+K k*x 3) (k 0*x 0+k 3*x 2+k 7*x 5-(k 1+k 2)*x 1)
    (k 2*x 1-(k 3+k 4)*x 2) (L*x 0-K k*x 3) (k 10*x 3-k 7*x 5)
    (-((k 6+k 7)*x 5-v*(x 4-x 5)))

def adjustedMap (k : Rates) (L v : ℝ) : X →L[ℝ] X :=
  matrix k L + v • (projection 1 - ContinuousLinearMap.id ℝ X)

theorem adjusted_eq (k : Rates) (L v : ℝ) (x : X) :
    adjustedMap k L v x = adjusted k L v x := by
  change base k L x + v • (update 1 x - x) = _
  ext i
  fin_cases i <;> simp [base,update,adjusted,vec,-mul_eq_zero] <;> ring!

namespace Config
variable (q : Config k)

theorem drift (L : ℝ) (x : X) :
    q.shape.W (base k L x) = q.shape.β*(L-Lmax k)*x 0 := by
  have ht := add_pos (q.pos 3) (q.pos 4)
  have hk : 0 < K k := add_pos (q.pos 9) (q.pos 10)
  have hb := q.pos 1
  have ho := q.pos 10
  have ha : q.shape.α*k 1 = k 2*(1-q.shape.θ) := by
    simp only [shape]
    field_simp
    ring
  have hd : q.shape.θ*(k 3+k 4) = k 3 := div_mul_cancel₀ _ ht.ne'
  have hn : q.shape.β*K k = k 10 := div_mul_cancel₀ _ hk.ne'
  have hl : q.shape.β*Lmax k = k 0*q.shape.α := by
    simp only [shape,Lmax,cap]
    field_simp
  simp [Success.Shape.W,Nine.Shape.W,base,vec]
  linear_combination x 1*ha - x 2*hd - x 3*hn + x 0*hl

theorem base_safe {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ Lmax k) :
    Flow.Safe q.shape.ball (adjusted k L q.v) := by
  have ha := q.pos 0
  have hb := q.pos 1
  have hc := q.pos 2
  have hd := q.pos 3
  have hf := q.pos 4
  have hi := q.pos 6
  have hj := q.pos 7
  have hn := q.pos 9
  have ho := q.pos 10
  have hk : k 10 ≤ K k := by unfold K; linarith
  have hm := mul_nonneg q.test.width.1.le hl
  have hj' := mul_pos q.test.dp hj
  have hv := q.vp
  have hU := q.up
  obtain ⟨hη,hδ,can,fl,cost⟩ := bounds q.test hc hd hf hj q.width q.floor
  let b := k 0+k 1+k 2+k 3+k 4+k 6+k 7+K k+L+q.d*L+q.δ*k 7+q.U+q.v
  have hp : 0 < b := by unfold b; linarith
  let e := b⁻¹
  have he : 0 < e := inv_pos.mpr hp
  have small (v : ℝ) (hv : v ≤ b) : e*v ≤ 1 := (inv_mul_le_iff₀ hp).mpr (by simpa)
  refine ⟨e,he,?_⟩
  let f := ContinuousLinearMap.id ℝ X + e • adjustedMap k L q.v
  suffices ∀ x ∈ q.shape.ball, f x ∈ q.shape.ball from by
    intro x hx
    rw [← adjusted_eq]
    exact this x hx
  apply q.shape.extend
  intro x hx
  change x + e • adjustedMap k L q.v x ∈ q.shape.ball
  rw [adjusted_eq]
  rcases hx with ⟨hx,hw⟩|⟨h₃,h₄,ht⟩|rfl|⟨y,hy,rfl⟩
  · apply q.shape.atom
    left
    constructor
    · have h := Chemical.cone q.test hj.le hc.le hb.le hl hi.le hv hη.le hδ can fl
        (show Success.Cone (k 4/(k 3+k 2)) q.g q.s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) from hx) he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith))
      simp [Success.Shape.base,shape,adjusted,vec,sub_eq_add_neg] at h ⊢
      convert h using 1
      ring
    · have hadd : q.shape.W (x + e • adjusted k L q.v x) =
          q.shape.W x + e*q.shape.W (base k L x) := by simp [Success.Shape.W,Nine.Shape.W,adjusted,base,vec]; ring
      rw [hadd,q.drift]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos q.shape.bp.le (sub_nonpos.mpr hu)) hx.a0))).trans hw
  · have h := Chemical.corner_step q.test q.shape rfl ha.le hb.le hc.le hd.le hf.le hj.le hl hu hi.le hv ht he.le
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
    convert h using 1
    ext i
    fin_cases i <;> simp [adjusted,vec,h₃,h₄,he.ne'] <;> ring!

  · have h := q.shape.pure_step hj he.le (U := k 6+q.v) rfl (small _ (by unfold b; linarith))
    convert h using 1
    ext i
    fin_cases i <;> simp [Success.Shape.pureC,adjusted,vec] ; ring!
  · rw [← adjusted_eq]
    change f (q.shape.ρ⁻¹ • y) ∈ q.shape.ball
    rw [map_smul]
    apply q.shape.member
    have hr : 0 < q.shape.ρ := zero_lt_one.trans_le q.shape.rho
    rw [q.shape.scale,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    change q.shape.costOf (y + e • adjustedMap k L q.v y) ≤ q.shape.ρ
    rw [adjusted_eq]
    cases hy with
    | single v lo hc1 =>
      have h := Chemical.single_step q.test q.shape hb.le hc.le hf.le hi.le hv (small _ (by unfold b; linarith)) hj hl v lo hc1 he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith))
      convert h using 1
      congr 1
      ext i
      fin_cases i <;> simp [adjusted,vec] <;> ring!
    | pair u v =>
      have h := Chemical.pair_step q.test q.shape rfl cost hi.le hv (small _ (by unfold b; linarith)) ha.le hb.le hc.le hd.le hf.le hj hl hu u v he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      convert h using 1
      congr 1
      ext i
      fin_cases i <;> simp [adjusted,vec,he.ne'] <;> ring!

#print axioms base_safe
end Config
end
end GlobalEnvZ.Chemical
