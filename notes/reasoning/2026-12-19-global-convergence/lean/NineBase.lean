import NineProject
namespace GlobalEnvZ.Nine
noncomputable section

abbrev Rates := Fin 11 → ℝ

def K (k : Rates) := k 9+k 10
def Lmax (k : Rates) := cap (k 0) (k 1) (k 2) (k 3) (k 4) (K k) (k 10)

structure Config (k : Rates) where
  pos : ∀ i, 0 < k i
  d : ℝ
  g : ℝ
  s : ℝ
  test : Test (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (K k) (k 10) d g s

variable {k : Rates}

def Config.shape (q : Config k) : Shape where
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

def base (k : Rates) (L : ℝ) (x : X) : X :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let c := x 5
  vec (k 1*z-(k 0+L)*a+K k*h) (k 0*a+k 3*t+k 7*c-(k 1+k 2)*z)
    (k 2*z-(k 3+k 4)*t) (L*a-K k*h) (k 10*h-k 7*c) (-((k 6+k 7)*c))

def matrix (k : Rates) (L : ℝ) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := base k L
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [base,vec] <;> ring!
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp [base,vec] <;> ring! }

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
    Flow.Safe q.shape.ball (base k L) := by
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
  let b := k 0+k 1+k 2+k 3+k 4+k 6+k 7+K k+L+q.d*L
  have hp : 0 < b := by unfold b; linarith
  let e := b⁻¹
  have he : 0 < e := inv_pos.mpr hp
  have small (v : ℝ) (hv : v ≤ b) : e*v ≤ 1 := (inv_mul_le_iff₀ hp).mpr (by simpa)
  refine ⟨e,he,?_⟩
  let f := ContinuousLinearMap.id ℝ X + e • matrix k L
  suffices ∀ x ∈ q.shape.ball, f x ∈ q.shape.ball from this
  apply q.shape.extend
  intro x hx
  change x + e • base k L x ∈ q.shape.ball
  rcases hx with ⟨hx,hw⟩|⟨h₃,h₄,ht⟩
  · apply q.shape.atom
    left
    constructor
    · have h := q.test.cone hf.le hj.le hc.le hb.le hl
        (show Cone q.g q.s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) from hx) he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      simpa [Shape.base,shape,base,vec,sub_eq_add_neg] using h
    · have hadd : q.shape.W (x + e • base k L x) =
          q.shape.W x + e*q.shape.W (base k L x) := by simp [Shape.W]; ring
      rw [hadd,q.drift]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos q.shape.bp.le (sub_nonpos.mpr hu)) hx.a0))).trans hw
  · have h := q.test.corner_step q.shape rfl ha.le hb.le hc.le hd.le hf.le hj.le hk hl hu ht he.le
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
    convert h using 1
    ext i
    fin_cases i <;> simp [base,vec,h₃,h₄,he.ne'] <;> ring!

#print axioms base_safe
end Config
end
end GlobalEnvZ.Nine
