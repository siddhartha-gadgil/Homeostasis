import NucleotideBody

namespace GlobalEnvZ.Nucleotide.Shape
open GlobalEnvZ.Nine Set
open scoped Pointwise
noncomputable section

variable (p : Shape)

theorem symm_mem {x : X} (hx : x ∈ p.ball) : -x ∈ p.ball := by
  suffices p.ball ⊆ (fun y => -y) ⁻¹' p.ball from this hx
  apply closedConvexHull_min
  · intro y hy
    rcases hy with h|h
    · exact p.opp h
    · exact p.atom h
  · intro y hy z hz a b ha hb hs
    change -(a • y + b • z) ∈ p.ball
    rw [neg_add,← smul_neg,← smul_neg]
    exact p.cv hy hz ha hb hs
  · exact p.closed.preimage continuous_neg

theorem extend (f : X →L[ℝ] X) (hf : ∀ x ∈ p.atoms, f x ∈ p.ball) :
    ∀ x ∈ p.ball, f x ∈ p.ball := by
  suffices p.ball ⊆ f ⁻¹' p.ball from fun _ hx => this hx
  apply closedConvexHull_min
  · intro x hx
    rcases hx with h|h
    · exact hf x h
    · have he := p.symm_mem (hf (-x) h)
      rw [map_neg,neg_neg] at he
      exact he
  · intro x hx y hy a b ha hb hs
    change f _ ∈ p.ball
    rw [map_add,map_smul,map_smul]
    exact p.cv hx hy ha hb hs
  · exact p.closed.preimage f.continuous

def costOf := gauge p.ball

theorem member {x : X} (h : p.costOf x ≤ 1) : x ∈ p.ball := by
  have he := (gauge_le_one_iff_mem_closure p.cv p.neighborhood).mp h
  rwa [p.closed.closure_eq] at he

theorem add (x y : X) : p.costOf (x+y) ≤ p.costOf x + p.costOf y :=
  gauge_add_le p.cv p.body.absorbs x y

theorem neg (x : X) : p.costOf (-x) = p.costOf x :=
  gauge_neg (fun _ => p.symm_mem) x

theorem scale (x : X) (r : ℝ) : p.costOf (r • x) = |r| * p.costOf x := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    exact gauge_smul_of_nonneg hr x
  · rw [abs_of_nonpos hr,← p.neg (r • x),← neg_smul]
    exact gauge_smul_of_nonneg (neg_nonneg.mpr hr) x

theorem base_cost {x : X} (h : p.base x) : p.costOf x ≤ p.W x := by
  have hn : 0 ≤ p.W x := le_trans (by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg h.a0 h.z0)
      (mul_nonneg p.tp.le h.t0)) h.h0) h.w0) (p.lower h)
  by_contra! hgt
  obtain ⟨r,hr,hr'⟩ := exists_between hgt

  have hp := hn.trans_lt hr
  let u := r⁻¹
  have hu : 0 ≤ u := (inv_pos.mpr hp).le
  have hx : u • x ∈ p.atoms := by
    left
    constructor
    · unfold base
      simp only [Pi.smul_apply,smul_eq_mul]
      refine ⟨mul_nonneg hu h.a0,?_,?_,mul_nonneg hu h.h0,mul_nonneg hu h.w0,?_,
        mul_le_mul_of_nonneg_left h.upper hu⟩
      · linarith only [mul_nonneg hu h.z0]
      · linarith only [mul_nonneg hu h.t0]
      · linarith only [mul_nonneg hu h.lower]
    · rw [show p.W (u • x) = u*p.W x by simp [W,Nine.Shape.W]; ring]
      exact (inv_mul_le_iff₀ hp).mpr (by simpa using hr.le)
  have hl : p.costOf (u • x) ≤ 1 := gauge_le_one_of_mem (p.atom hx)
  rw [p.scale,abs_of_nonneg hu] at hl
  have hl' : p.costOf x ≤ r := by simpa using (inv_mul_le_iff₀ hp).mp hl
  exact hr'.not_ge hl'


theorem extra_cost {x : X} {l : ℝ} (hx : p.Extra x l) : p.costOf x ≤ l := by
  have hr := (sub_pos.mpr p.vl).trans_le (p.price hx)
  have he : l⁻¹ • x ∈ p.atoms := Or.inr ⟨x,l,hx,rfl⟩
  have hc : p.costOf (l⁻¹ • x) ≤ 1 := gauge_le_one_of_mem (p.atom he)
  rw [p.scale,abs_of_pos (inv_pos.mpr hr)] at hc
  simpa using (inv_mul_le_iff₀ hr).mp hc

theorem normalize {x y : X} {l : ℝ} (hx : p.Extra x l) (hy : p.costOf y ≤ l) :
    l⁻¹ • y ∈ p.ball := by
  have hr := (sub_pos.mpr p.vl).trans_le (p.price hx)
  apply p.member
  rw [p.scale,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
  exact hy

variable {a z t h w c : ℝ}

theorem cost_base (hx : LiftedCone p.q (p.q-p.r) p.g p.s a z t h w c) :
    p.costOf (vec a z t h w c) ≤ (1+p.α)*a+z+p.θ*t+(1+p.α+p.β)*h+w :=
  p.base_cost (x := vec a z t h w c) hx

theorem cost_trap (hx : Trap p.d w a z t c) :
    p.costOf (vec a z t (-w) w c) ≤ w-p.Z z t := by
  obtain ⟨ha,hz,ht,hm,hu,hc,hc'⟩ := hx
  rcases (hc.trans hc').eq_or_lt with hw|hw
  · have ht' : t = 0 := by linarith
    have hz' : z = 0 := by linarith
    have ha' : a = 0 := by linarith
    have hc'' : c = 0 := by linarith
    rw [← hw,ht',hz',ha',hc'',neg_zero,show vec 0 0 0 0 0 0 = 0 by
      ext i; fin_cases i <;> simp [vec]]
    simp [Z,costOf]
  have hv : Trap p.d 1 (a/w) (z/w) (t/w) (c/w) := by
    refine ⟨div_nonneg ha hw.le,div_nonneg hz hw.le,div_nonneg ht hw.le,
      ?_,?_,div_nonneg hc hw.le,(div_le_one hw).mpr hc'⟩
    · rw [← add_div,← add_div,hm,div_self hw.ne']
    · rw [mul_one,div_le_iff₀ hw]
      exact hu
  have he : vec a z t (-w) w c = w • vec (a/w) (z/w) (t/w) (-1) 1 (c/w) := by
    ext i
    fin_cases i <;> simp [vec,mul_div_cancel₀ _ hw.ne']
  rw [he,p.scale,abs_of_pos hw]
  refine (mul_le_mul_of_nonneg_left (p.extra_cost (.top hv)) hw.le).trans_eq ?_
  unfold Z
  field_simp

theorem bind_output (hx : LiftedCone p.q (p.q-p.r) p.g p.s a z t h w c) :
    p.costOf (vec (a+h+w) z t (-w) w c) ≤
      (1+p.α)*a+z+p.θ*t+(1+p.α+p.β)*h+w := by
  obtain ⟨ha,hz,ht,hh,hw,hl,hu⟩ := hx
  have hg := mul_nonneg p.gp.le hh
  have hs := mul_nonneg p.sp.le hh
  have hq := (p.rp.trans p.rq).le
  have hr := (sub_pos.mpr p.rq).le
  have dh := mul_nonneg hq hg
  have ds := mul_nonneg hr hs
  have da := mul_nonneg hq ha
  have dhh := mul_nonneg hq hh
  have dz := mul_nonneg hq hz
  have dt := mul_nonneg hr ht
  let x := vec (a+h) (z+p.g*h) (t+p.s*h) 0 0 (min c 0)
  let y := vec 0 (p.g*h) (p.s*h) 0 0 0
  let u := vec w 0 0 (-w) w (max c 0)
  have hx' : LiftedCone p.q (p.q-p.r) p.g p.s (a+h) (z+p.g*h) (t+p.s*h) 0 0 (min c 0) := by
    refine ⟨add_nonneg ha hh,by simpa,by simpa,le_rfl,le_rfl,?_,min_le_right _ _⟩
    rcases le_total c 0 with h'|h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  have hy : LiftedCone p.q (p.q-p.r) p.g p.s 0 (p.g*h) (p.s*h) 0 0 0 :=
    ⟨le_rfl,by simpa,by simpa,le_rfl,le_rfl,by linarith,le_rfl⟩
  have hu' : Trap p.d w w 0 0 (max c 0) :=
    ⟨hw,le_rfl,le_rfl,by ring,mul_nonneg p.dp.le hw,le_max_right _ _,max_le hu hw⟩
  have he : vec (a+h+w) z t (-w) w c = (x + -y) + u := by
    ext i
    fin_cases i <;> simp [x,y,u,vec,min_add_max]
  rw [he]
  refine (p.add _ _).trans ((add_le_add (p.add x (-y)) (p.cost_trap hu')).trans ?_)
  rw [p.neg]
  unfold x y Z
  linarith only [p.cost_base hx',p.cost_base hy,mul_le_mul_of_nonneg_right p.cost hh]

#print axioms bind_output
variable {b y r U V : ℝ}

/-- Pair all positive mass with the same normalized negative simplex.
Any unused negative mass is carried separately. -/
theorem mix (u : Trap p.d U a z t 0) (v : GlobalEnvZ.Success.Simplex V b y r)
    (hu : U ≤ V) (hc : 0 ≤ c) (hc' : c ≤ V) :
    p.costOf (vec (a-b) (z-y) (t-r) (-U) V c) ≤ p.ρ*V+p.Z z t := by
  obtain ⟨ha,hz,ht,hm,hd,_,hU⟩ := u
  obtain ⟨hb,hy,hr,hv⟩ := v
  obtain ⟨a',z',t',hpos,ea,ez,et⟩ :
      ∃ a' z' t', Trap p.d 1 a' z' t' 0 ∧ U*a'=a ∧ U*z'=z ∧ U*t'=t := by
    rcases hU.eq_or_lt with h|h
    · exact ⟨1,0,0,⟨zero_le_one,le_rfl,le_rfl,by ring,by simpa using p.dp.le,
        le_rfl,zero_le_one⟩,by linarith,by linarith,by linarith⟩
    refine ⟨a/U,z/U,t/U,⟨div_nonneg ha h.le,div_nonneg hz h.le,div_nonneg ht h.le,
      ?_,?_,le_rfl,zero_le_one⟩,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ h.ne'⟩
    · rw [← add_div,← add_div,hm,div_self h.ne']
    · rw [mul_one,div_le_iff₀ h]; exact hd
  rcases (hc.trans hc').eq_or_lt with h|h
  · have eq : vec (a-b) (z-y) (t-r) (-U) V c = 0 := by
      ext i
      fin_cases i <;> simp [vec] <;> linarith
    rw [eq,← h,mul_zero]
    have : z = 0 := by linarith
    have : t = 0 := by linarith
    simp [costOf,Z,show z = 0 by linarith,this]
  have lo := div_nonneg hc h.le
  have hi := (div_le_one h).mpr hc'
  have vn : GlobalEnvZ.Success.Simplex 1 (b/V) (y/V) (r/V) :=
    ⟨div_nonneg hb h.le,div_nonneg hy h.le,div_nonneg hr h.le,by
      rw [← add_div,← add_div,hv,div_self h.ne']⟩
  have un : Trap p.d 1 a' z' t' (c/V) :=
    ⟨hpos.a0,hpos.z0,hpos.t0,hpos.mass,hpos.upper,lo,hi⟩
  let x := vec (a'-b/V) (z'-y/V) (t'-r/V) (-1) 1 (c/V)
  let w := vec (-(b/V)) (-(y/V)) (-(r/V)) 0 1 (c/V)
  have hx : p.costOf x ≤ p.ρ+p.Z z' t' := p.extra_cost (.pair un vn)
  have hw : p.costOf w ≤ p.ρ := p.extra_cost (.single vn lo hi)
  have eq : vec (a-b) (z-y) (t-r) (-U) V c = U • x + (V-U) • w := by
    ext i
    fin_cases i <;> simp [vec,x,w] <;>
      linarith only [ea,ez,et,mul_div_cancel₀ b h.ne',mul_div_cancel₀ y h.ne',
        mul_div_cancel₀ r h.ne',mul_div_cancel₀ c h.ne']
  rw [eq]
  apply (p.add _ _).trans
  rw [p.scale,p.scale,abs_of_nonneg hU,abs_of_nonneg (sub_nonneg.mpr hu)]
  unfold Z at hx ⊢
  linarith only [congrArg (fun v => p.u*v) ez,congrArg (fun v => p.v*v) et,
    mul_le_mul_of_nonneg_left hx hU,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hu)]

#print axioms mix
end
end GlobalEnvZ.Nucleotide.Shape
