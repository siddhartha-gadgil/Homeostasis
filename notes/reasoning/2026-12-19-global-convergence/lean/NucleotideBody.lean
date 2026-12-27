import SuccessBody
import NucleotideCone
import NucleotidePotential

/-! A signed convex hull with different prices for the two nucleotide pools. -/
namespace GlobalEnvZ.Nucleotide
open Nine Set Filter Topology
open scoped Pointwise
noncomputable section

structure Shape extends Nine.Shape where
  q : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
  ρ : ℝ
  rp : 0 < r
  rq : r < q
  up : 0 < u
  uv : u < v
  vl : v < 1
  rho : 1 ≤ ρ

namespace Shape
variable (p : Shape)

abbrev W := p.toShape.W
def Z (z t : ℝ) := p.u*z+p.v*t
def pureC := vec 0 0 0 0 0 1

inductive Extra : X → ℝ → Prop
  | pure : Extra pureC p.ρ
  | top {a z t c : ℝ} (u : Trap p.d 1 a z t c) :
      Extra (vec a z t (-1) 1 c) (1-p.Z z t)
  | single {a z t c : ℝ} (v : Success.Simplex 1 a z t) (lo : 0 ≤ c) (hi : c ≤ 1) :
      Extra (vec (-a) (-z) (-t) 0 1 c) p.ρ
  | pair {a z t b y r c : ℝ} (u : Trap p.d 1 a z t c) (v : Success.Simplex 1 b y r) :
      Extra (vec (a-b) (z-y) (t-r) (-1) 1 c) (p.ρ+p.Z z t)

def base (x : X) := LiftedCone p.q (p.q-p.r) p.g p.s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
def atoms := {x | (p.base x ∧ p.W x ≤ 1) ∨ ∃ y l, p.Extra y l ∧ x = l⁻¹ • y}
def ball := closedConvexHull ℝ (p.atoms ∪ -p.atoms)

theorem cv : Convex ℝ p.ball := convex_closedConvexHull
theorem closed : IsClosed p.ball := isClosed_closedConvexHull
theorem atom {x : X} (hx : x ∈ p.atoms) : x ∈ p.ball :=
  subset_closedConvexHull (Or.inl hx)
theorem opp {x : X} (hx : x ∈ p.atoms) : -x ∈ p.ball :=
  subset_closedConvexHull (Or.inr (by simpa using hx))

theorem lower {x : X} (hx : p.base x) :
    x 0+(x 1+p.g*x 3)+p.θ*(x 2+p.s*x 3)+x 3+x 4 ≤ p.W x := by
  unfold W Nine.Shape.W
  linarith only [mul_nonneg p.ap.le hx.a0,mul_nonneg p.ap.le hx.h0,
    mul_le_mul_of_nonneg_right p.cost hx.h0,mul_nonneg p.bp.le hx.h0]

theorem price {x : X} {l : ℝ} (hx : p.Extra x l) : 1-p.v ≤ l := by
  have pv := p.up.trans p.uv
  cases hx with
  | pure | single => linarith [p.rho]
  | @top a z t c u =>
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right p.uv.le u.z0,
      mul_le_mul_of_nonneg_left (show z+t ≤ 1 by linarith [u.mass,u.a0]) pv.le]
  | pair u _ =>
    unfold Z
    linarith only [p.rho,pv,mul_nonneg p.up.le u.z0,mul_nonneg pv.le u.t0]

theorem extra_bound {x : X} {l : ℝ} (hx : p.Extra x l) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  cases hx with
  | pure => fin_cases i <;> norm_num [pureC,vec]
  | top u =>
    obtain ⟨_,_,_,_,_,_,_⟩ := u
    fin_cases i <;> norm_num [vec] <;> apply abs_le.mpr <;> constructor <;> linarith
  | single v lo hi =>
    obtain ⟨_,_,_,_⟩ := v
    fin_cases i <;> norm_num [vec] <;> apply abs_le.mpr <;> constructor <;> linarith
  | pair u v =>
    obtain ⟨_,_,_,_⟩ := v
    obtain ⟨_,_,_,_,_,_,_⟩ := u
    fin_cases i <;> norm_num [vec] <;> apply abs_le.mpr <;> constructor <;> linarith

theorem bounded : Bornology.IsBounded p.atoms := by
  let b := 1/p.θ
  have ht := p.tp
  have hp : 0 < b := by unfold b; positivity
  have hg := p.gp
  have hs := p.sp
  have hq := p.rp.trans p.rq
  have hl := sub_pos.mpr p.rq
  have hv := sub_pos.mpr p.vl
  refine isBounded_iff_forall_norm_le.mpr ⟨5+b+p.g+p.s+p.q+(p.q-p.r)*b+(1-p.v)⁻¹,fun x hx => ?_⟩
  rcases hx with ⟨hc,hw⟩|⟨y,l,hy,rfl⟩
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 5+b+p.g+p.s+p.q+(p.q-p.r)*b+(1-p.v)⁻¹)).mpr
    intro i
    rw [Real.norm_eq_abs]
    have := inv_pos.mpr hv
    have := mul_pos hl hp
    have he := (p.lower hc).trans hw
    have hn := mul_nonneg ht.le hc.t0
    have hu : x 2+p.s*x 3 ≤ b := (le_div_iff₀' ht).mpr
      (by linarith [hc.a0,hc.z0,hc.h0,hc.w0])
    have hh : x 3 ≤ 1 := by linarith [hc.a0,hc.z0,hc.w0]
    have h₁ := mul_le_of_le_one_right hg.le hh
    have h₂ := mul_le_of_le_one_right hs.le hh
    have h₃ := mul_nonneg hg.le hc.h0
    have h₄ := mul_nonneg hs.le hc.h0
    have hu' : x 0+x 1+x 3 ≤ 1 := by linarith [hc.w0]
    have hd' := mul_le_of_le_one_right hq.le hu'
    have := mul_le_mul_of_nonneg_left (show x 2 ≤ b by linarith) hl.le
    obtain ⟨_,_,_,_,_,_,_⟩ := hc
    fin_cases i <;> norm_num <;> apply abs_le.mpr <;> constructor <;> linarith
  · have pl := hv.trans_le (p.price hy)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pl)]
    apply le_trans (mul_le_of_le_one_right (inv_pos.mpr pl).le (p.extra_bound hy))
    have hw := one_div_le_one_div_of_le hv (p.price hy)
    simp only [one_div] at hw
    linarith [mul_pos hl hp]

theorem compact : IsCompact p.ball := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  exact ⟨p.closed,TauCeti.isBounded_closedConvexHull.mpr (p.bounded.union p.bounded.neg)⟩


theorem neighborhood : p.ball ∈ 𝓝 (0 : X) := by
  let r := (6+2*p.α+p.θ+p.β)⁻¹
  have ha := p.ap
  have ht := p.tp
  have hb := p.bp
  have hg := p.gp
  have hs := p.sp
  have hq := p.rp.trans p.rq
  have hl := sub_pos.mpr p.rq
  have hr : 0 < r := by unfold r; positivity
  let z : X := ![r,r,r,r,r,0]
  have hw : p.W z < 1 := by
    have he : (6+2*p.α+p.θ+p.β)*r = 1 := mul_inv_cancel₀ (by positivity)
    simp [W,Nine.Shape.W,z]
    linarith
  have hn : p.atoms ∈ 𝓝 z := by
    have aux (f : X → ℝ) (hf : Continuous f) (hp : 0 < f z) :
        ∀ᶠ x in 𝓝 z, 0 < f x := hf.continuousAt.eventually (lt_mem_nhds hp)
    have hw' := (show Continuous p.W by unfold W Nine.Shape.W; fun_prop).continuousAt.eventually
      (gt_mem_nhds hw)
    filter_upwards [aux (fun x => x 0) (by fun_prop) hr,
      aux (fun x => x 1+p.g*x 3) (by fun_prop) (by simp [z]; positivity),
      aux (fun x => x 2+p.s*x 3) (by fun_prop) (by simp [z]; positivity),
      aux (fun x => x 3) (by fun_prop) hr,aux (fun x => x 4) (by fun_prop) hr,
      aux (fun x => p.q*(x 0+x 1+x 3)+(p.q-p.r)*x 2+x 5) (by fun_prop) (by simp [z]; positivity),
      aux (fun x => x 4-x 5) (by fun_prop) (by simpa [z]),hw']
      with x a b c d e f g w
    exact Or.inl ⟨⟨a.le,b.le,c.le,d.le,e.le,f.le,(sub_pos.mp g).le⟩,w.le⟩
  have he : Tendsto (fun x : X => z + (2:ℝ) • x) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun x : X => z + (2:ℝ) • x) by fun_prop).tendsto 0
  filter_upwards [he hn] with x hx
  have hm := p.cv (p.atom hx) (p.opp (mem_of_mem_nhds hn))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change (1/2:ℝ) • (z + (2:ℝ) • x) + (1/2:ℝ) • -z ∈ p.ball at hm
  convert hm using 1
  ext i
  simp

theorem body : Flow.Body p.ball := ⟨p.cv,p.neighborhood,p.compact⟩

#print axioms body
end Shape
end
end GlobalEnvZ.Nucleotide
