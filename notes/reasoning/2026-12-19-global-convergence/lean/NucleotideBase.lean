import RegulatorGlobal
import NucleotidePair

namespace GlobalEnvZ.Nucleotide
open Nine
open Regulator (driven drivenMap driven_eq)
noncomputable section

structure Config (k : Rates) where
  pos : ∀ i, 0 < k i
  G : ℝ
  gp : 0 < G
  Q : ℝ
  ord : Order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (K k) (k 10)
  capQ : Capture (k 2) (k 3) (k 4) (k 6) (k 7) (k 10) G Q

namespace Config
variable {k : Rates} (q : Config k)

abbrev test := bounds q.ord q.capQ
abbrev pot := potential q.ord
abbrev geo := geometry q.ord
abbrev width (k : Rates) := d (k 2) (k 3) (k 4) (K k)

def shape : Nucleotide.Shape where
  q := q.Q
  r := δ (k 3) (k 4) (k 7) q.Q
  u := τ (k 0) (k 1) (k 2) (k 3) (k 4)
  v := weight (k 0) (k 1) (k 2) (k 3) (k 4)
  ρ := 1+k 0*τ (k 0) (k 1) (k 2) (k 3) (k 4)/k 10
  rp := q.test.rp
  rq := q.test.lt
  up := q.pot.pos
  uv := q.pot.order
  vl := q.pot.lt
  rho := q.pot.rho
  b := 1
  l := 1
  low := le_rfl
  high := le_rfl
  small := q.test.small
  α := k 2*k 4/(k 1*(k 3+k 4))
  β := k 10/K k
  θ := k 3/(k 3+k 4)
  d := width k
  g := γ (k 1) (k 7) (K k) q.Q
  s := σ (k 1) (k 2) (k 3) (k 4) (k 7) (K k) q.Q
  ap := div_pos (mul_pos (q.pos 2) (q.pos 4))
    (mul_pos (q.pos 1) (add_pos (q.pos 3) (q.pos 4)))
  bp := div_pos (q.pos 10) (add_pos (q.pos 9) (q.pos 10))
  tp := div_pos (q.pos 3) (add_pos (q.pos 3) (q.pos 4))
  dp := q.geo.width.1
  gp := q.test.gp
  sp := q.test.sp
  cost := q.test.cost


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
  simp [Shape.W,Nine.Shape.W,base,vec]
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
  have hm : 0 ≤ width k*L := mul_nonneg q.geo.width.1.le hl
  have qj := mul_le_mul_of_nonneg_right q.capQ.high hj.le
  have hG := q.gp
  let b := k 0+k 1+k 2+k 3+k 4+k 6+k 7+K k+L+width k*L+q.G+k 7+k 10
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
  rcases hx with ⟨hx,hw⟩|⟨y,w,hy,rfl⟩
  · change x + e • drivenMap k L q.G x ∈ q.shape.ball
    rw [driven_eq]
    apply q.shape.atom
    left
    constructor
    · have h := q.test.cone ho.le hG.le hi.le hj.le hc.le hb.le hl
        (show LiftedCone q.Q (q.Q-q.shape.r) q.shape.g q.shape.s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) from hx) he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      simp [Shape.base,shape,driven,vec,sub_eq_add_neg] at h ⊢
      convert h using 1
      ring
    · have hadd : q.shape.W (x + e • driven k L q.G x) =
          q.shape.W x + e*q.shape.W (base k L x) := by simp [Shape.W,Nine.Shape.W,base,driven,vec]; ring
      rw [hadd,q.drift]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos q.shape.bp.le (sub_nonpos.mpr hu)) hx.a0))).trans hw
  · rw [map_smul]
    apply q.shape.normalize hy
    change q.shape.costOf (y + e • drivenMap k L q.G y) ≤ w
    rw [driven_eq]
    cases hy with
    | pure =>
      have h := q.shape.pure_step hj (add_nonneg hi.le hG.le) he.le
        (small _ (by unfold b; linarith))
      convert h using 1
      congr 1
      ext i
      fin_cases i <;> simp [driven,Shape.pureC,vec,-mul_eq_zero]
      ring!
    | top u =>
      have h := corner_step q.geo q.shape rfl q.pot q.ord.jo q.ord.delivered
        ha.le hb.le hc.le hd.le hf.le hj hl hu hi.le hG.le u he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      convert h using 1
      congr 1
      ext i
      fin_cases i <;> simp [driven,vec,u.mass,he.ne'] <;> ring!
    | single v lo hi' =>
      have h := single_step q.geo q.shape hb.le hc.le hf.le hi.le hG.le
        (small _ (by unfold b; linarith)) hj hl v lo hi' he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith))
      convert h using 1
      congr 1
      ext i
      have eq := congrArg (fun t => e*q.G*t) v.mass
      fin_cases i <;> simp [driven,vec] <;> linarith only [eq]
    | pair u v =>
      have h := pair_step q.geo q.shape rfl q.pot q.capQ.low hi.le hG.le
        (small _ (by unfold b; linarith)) ha.le hb.le hc.le hd.le hf.le hj hl hu u v he.le
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
        (small _ (by unfold b; linarith)) (small _ (by unfold b; linarith))
      convert h using 1
      congr 1
      ext i
      have eq := congrArg (fun t => e*q.G*t) (u.mass.trans v.mass.symm)
      fin_cases i <;> simp [driven,vec,he.ne'] <;> linarith only [eq]

#print axioms base_safe
end Config
end
end GlobalEnvZ.Nucleotide
