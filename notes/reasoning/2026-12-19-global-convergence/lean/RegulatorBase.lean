import NineBase
import RegulatorCone

namespace GlobalEnvZ.Regulator
open Nine
noncomputable section

structure Config (k : Rates) where
  pos : ∀ i, 0 < k i
  d : ℝ
  g : ℝ
  s : ℝ
  G : ℝ
  δ : ℝ
  gp : 0 < G
  test : Test (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (K k) (k 10) G d g s δ

variable {k : Rates}

def Config.shape (q : Config k) : Shape where
  b := 2
  l := 2-q.δ
  low := by linarith [q.test.du]
  high := by linarith [q.test.dp]
  small := q.test.old.small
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
  dp := q.test.old.width.1
  gp := q.test.old.gp
  sp := q.test.old.sp
  cost := q.test.old.cost


def driven (k : Rates) (L G : ℝ) (x : X) :=
  vec (k 1*x 1-(k 0+L)*x 0+K k*x 3) (k 0*x 0+k 3*x 2+k 7*x 5-(k 1+k 2)*x 1)
    (k 2*x 1-(k 3+k 4)*x 2) (L*x 0-K k*x 3) (k 10*x 3-k 7*x 5)
    (-((k 6+k 7)*x 5+G*(x 0+x 1+x 2+x 3+x 5)))

def drivenMap (k : Rates) (L G : ℝ) : X →L[ℝ] X :=
  matrix k L + G • (projection 0 - ContinuousLinearMap.id ℝ X)

theorem driven_eq (k : Rates) (L G : ℝ) (x : X) :
    drivenMap k L G x = driven k L G x := by
  change base k L x + G • (update 0 x - x) = _
  ext i
  fin_cases i <;> simp [base,update,driven,vec,-mul_eq_zero] <;> ring!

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
  simp [Shape.W,base,vec]
  linear_combination x 1*ha - x 2*hd - x 3*hn + x 0*hl

theorem base_safe {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ Lmax k) :
    Flow.Safe q.shape.ball (driven k L q.G) := by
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
  have hm := mul_nonneg q.test.old.width.1.le hl
  have hG := q.gp
  let b := k 0+k 1+k 2+k 3+k 4+k 6+k 7+K k+L+q.d*L+q.G+k 7
  have hp : 0 < b := by unfold b; linarith
  let e := b⁻¹
  have he : 0 < e := inv_pos.mpr hp
  have small (v : ℝ) (hv : v ≤ b) : e*v ≤ 1 := (inv_mul_le_iff₀ hp).mpr (by simpa)
  refine ⟨e,he,?_⟩
  let f := ContinuousLinearMap.id ℝ X + e • drivenMap k L q.G
  suffices ∀ x ∈ q.shape.ball, f x ∈ q.shape.ball from by
    intro x hx
    rw [← driven_eq]
    exact this x hx
  apply q.shape.extend
  intro x hx
  change x + e • drivenMap k L q.G x ∈ q.shape.ball
  rw [driven_eq]
  rcases hx with ⟨hx,hw⟩|⟨h₃,h₄,ht⟩
  · apply q.shape.atom
    left
    constructor
    · have h := q.test.cone hi.le hj.le hc.le hb.le hl
        (show LiftedCone 2 (2-q.δ) q.g q.s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) from hx) he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      simp [Shape.base,shape,driven,vec,sub_eq_add_neg] at h ⊢
      convert h using 1
      ring
    · have hadd : q.shape.W (x + e • driven k L q.G x) =
          q.shape.W x + e*q.shape.W (base k L x) := by simp [Shape.W,base,driven,vec]; ring
      rw [hadd,q.drift]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos q.shape.bp.le (sub_nonpos.mpr hu)) hx.a0))).trans hw
  · have h := q.test.old.corner_step q.shape rfl ha.le hb.le hc.le hd.le hf.le hj.le hk hl hu ht he.le
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
    convert h using 1
    have eq := ht.mass
    ext i
    fin_cases i <;> simp [driven,vec,h₃,h₄,he.ne',eq] <;> ring!

#print axioms base_safe
end Config
end
end GlobalEnvZ.Regulator
