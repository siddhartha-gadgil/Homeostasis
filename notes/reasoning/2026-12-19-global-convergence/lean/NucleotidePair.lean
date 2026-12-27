import NucleotideStep

namespace GlobalEnvZ.Nucleotide
open Nine Success
noncomputable section

variable {A B C D F U J K O d g s δ L a z t c e b y r I V₀ : ℝ}

theorem pair_step (h : Success.Test A B C D F U J K O d g s δ) (p : Nucleotide.Shape)
    (hp : p.d = d) (pot : Potential A B C D F J O p.u p.v p.ρ) (low : 1-J/O ≤ p.q)
    (hi : 0 ≤ I) (hv : 0 ≤ V₀) (hs : e*(O+V₀) ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hj : 0 < J) (hl : 0 ≤ L) (hl' : L ≤ cap A B C D F K O)
    (x : Trap d 1 a z t c) (v : Simplex 1 b y r) (he : 0 ≤ e)
    (h₁ : e*(A+B+L) ≤ 1) (h₂ : e*(B+C+O+J) ≤ 1)
    (h₃ : e*(C+d*L+D+F) ≤ 1) (h₄ : e*(I+J) ≤ 1) :
    p.costOf (vec (a-b+e*(B*(z-y)-(A+L)*(a-b)-K))
      (z-y+e*(A*(a-b)+D*(t-r)+J*c-(B+C)*(z-y)))
      (t-r+e*(C*(z-y)-(D+F)*(t-r))) (-1+e*(L*(a-b)+K))
      (1+e*(-O-J*c)) (c-e*((I+J)*c-V₀*(1-c)))) ≤ p.ρ+p.Z z t := by
  let ω := O+J*c
  let q := O+F*(t-r)
  let V := 1-e*ω
  let l := K+L*(a-b)
  have ho := hj.le.trans h.jo
  have ew : e*ω ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show ω ≤ B+C+O+J by
      unfold ω; linarith [mul_le_of_le_one_right hj.le x.c1]) he).trans h₂
  have pos := h.positive ha hb hc hd hf hl hl' v.a0 x he h₁
    ((mul_le_mul_of_nonneg_left (by linarith) he).trans h₂) h₃
  rw [← hp] at pos
  have neg := h.negative hb hc hf v he
    ((mul_le_mul_of_nonneg_left (by linarith) he).trans h₁) h₂
    ((mul_le_mul_of_nonneg_left (by linarith [mul_nonneg h.width.1.le hl]) he).trans h₃)
    (r := ω) (by unfold ω; linarith [mul_le_of_le_one_right hj.le x.c1])
  obtain ⟨order,pq,_⟩ := h.paired hj hf hl hl' x v
  have py : 0 ≤ c-e*((I+J)*c-V₀*(1-c)) := by
    linarith only [mul_le_mul_of_nonneg_right h₄ x.c0,
      mul_nonneg he (mul_nonneg hv (sub_nonneg.mpr x.c1))]
  let M := max (c*O-p.q*q) 0
  have qp := p.rp.trans p.rq
  have pay : max (p.q*(e*q)) (c-e*((I+J)*c-V₀*(1-c))-V) ≤ p.q*(e*q)+e*M := by
    apply max_le
    · exact le_add_of_nonneg_right (mul_nonneg he (le_max_right _ _))
    · have hM : c*O-p.q*q ≤ M := le_max_left _ _
      unfold V ω
      linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr x.c1),
        mul_nonneg he (mul_nonneg hi x.c0),mul_le_mul_of_nonneg_left hM he]
  obtain ⟨i,j,m,pi,bi,pj,bj,pm,eq,bd⟩ :=
    allocate (sub_nonneg.mpr ew) (mul_nonneg qp.le (mul_nonneg he pq)) py pay
  have ord : 1-e*l ≤ V := sub_le_sub_left (mul_le_mul_of_nonneg_left order he) _
  have mix := p.mix pos neg ord pi bi
  have zv := p.z_bound pj (mul_nonneg he pq) bj
  have mv := p.pure_bound pm
  have aux := add_le_add (add_le_add mix zv) mv
  have sum := (p.add _ _).trans ((add_le_add (p.add _ _) le_rfl).trans aux)
  have hf' := (mul_le_of_le_one_right hf (show r ≤ 1 by linarith [v.mass,v.a0,v.z0])).trans h.transfer
  have price : p.ρ*M ≤ p.ρ*J*c+F*r := by
    unfold M q
    rw [show O+F*(t-r) = O+F*t-F*r by ring]
    exact pot.pair (hj.trans_le h.jo) hj h.jo low x.c0 x.c1 (mul_nonneg hf v.t0) hf'
      (mul_nonneg hf x.t0)
  have result := sum.trans (show _ ≤ p.ρ+p.Z z t by
    unfold Shape.Z ω
    linarith only [pot.increment x.mass e,mul_le_mul_of_nonneg_left price he,
      mul_le_mul_of_nonneg_left (show m ≤ e*M by linarith only [bd]) (zero_le_one.trans p.rho),
      congrArg (fun w => e*w) pot.loss])
  convert result using 1
  congr 1
  ext k
  fin_cases k <;> simp [vec,ω] <;> linarith only [eq]

theorem single_step (h : Success.Test A B C D F U J K O d g s δ) (p : Nucleotide.Shape)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : 0 ≤ F) (hi : 0 ≤ I) (hv : 0 ≤ V₀) (hs : e*V₀ ≤ 1)
    (hj : 0 < J) (hl : 0 ≤ L)
    (v : Simplex 1 b y r) (pc : 0 ≤ c) (bc : c ≤ 1) (he : 0 ≤ e)
    (h₁ : e*A ≤ 1) (h₂ : e*(B+C+O+J) ≤ 1)
    (h₃ : e*(D+F) ≤ 1) (h₄ : e*(I+J) ≤ 1) (h₅ : e*(F+J+L) ≤ 1) :
    p.costOf (vec (-b+e*(B*(-y)-(A+L)*(-b)))
      (-y+e*(A*(-b)+D*(-r)+J*c-(B+C)*(-y)))
      (-r+e*(C*(-y)-(D+F)*(-r))) (e*(L*(-b)))
      (1-e*(J*c)) (c-e*((I+J)*c-V₀*(1-c)))) ≤ p.ρ := by
  let ω := F*r+J*c
  have ft := mul_nonneg hf v.t0
  have jc := mul_nonneg hj.le pc
  have jc' := mul_le_of_le_one_right hj.le bc
  have ft' := mul_le_of_le_one_right hf (show r ≤ 1 by linarith [v.a0,v.z0,v.mass])
  have la := mul_nonneg hl v.a0
  have la' := mul_le_of_le_one_right hl (show b ≤ 1 by linarith [v.t0,v.z0,v.mass])
  have neg := h.negative hb hc hf v he h₁ h₂ h₃ (r := ω)
    (by unfold ω; linarith [h.transfer])
  have pos : Trap p.d (e*(L*b)) (e*(L*b)) 0 0 0 :=
    ⟨mul_nonneg he la,le_rfl,le_rfl,by ring,mul_nonneg p.dp.le (mul_nonneg he la),
      le_rfl,mul_nonneg he la⟩
  have ord : e*(L*b) ≤ 1-e*ω := by
    have le : L*b+ω ≤ F+J+L := by unfold ω; linarith
    linarith only [mul_le_mul_of_nonneg_left le he,h₅]
  have py : 0 ≤ c-e*((I+J)*c-V₀*(1-c)) := by
    linarith only [mul_le_mul_of_nonneg_right h₄ pc,
      mul_nonneg he (mul_nonneg hv (sub_nonneg.mpr bc))]
  have cap' : c-e*((I+J)*c-V₀*(1-c))-(1-e*ω) ≤ e*(F*r) := by
    unfold ω
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr bc),mul_nonneg he (mul_nonneg hi pc)]
  obtain ⟨i,j,m,pi,bi,pj,bj,pm,eq,bd⟩ :=
    allocate (pos.c1.trans ord) (mul_nonneg he ft) py (max_le le_rfl cap')
  have mz : m = 0 := by linarith
  subst m
  have mix := p.mix pos neg ord pi bi
  have wv := p.w_bound (mul_nonneg he ft) pj bj
  have sum := (p.add _ _).trans (add_le_add mix wv)
  have limit : p.ρ*(1-e*ω)+p.Z 0 0+e*(F*r) ≤ p.ρ := by
    simp only [Shape.Z,mul_zero,add_zero]
    have hw : F*r ≤ ω := by unfold ω; linarith
    have hcost := hw.trans (le_mul_of_one_le_left (ft.trans hw) p.rho)
    linarith only [mul_le_mul_of_nonneg_left hcost he]
  have result := sum.trans limit
  convert result using 1
  congr 1
  ext k
  fin_cases k <;> simp [vec,ω] <;> linarith only [eq]

#print axioms single_step
#print axioms pair_step
end
end GlobalEnvZ.Nucleotide
