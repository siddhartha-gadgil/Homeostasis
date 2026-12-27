import ResidencePanelCurve
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

theorem dependent_rows {a b c : Panel} {d g j : ℝ} (hd : rankTest a b c = 0)
    (ha : a.remain = d*a.boundPool+g*a.removal+j*a.transfer)
    (hb : b.remain = d*b.boundPool+g*b.removal+j*b.transfer)
    (hc : c.remain = d*c.boundPool+g*c.removal+j*c.transfer) :
    minor a b c Panel.boundPool Panel.removal Panel.remain = 0 := by
  unfold rankTest minor at *
  rw [ha,hb,hc]
  linarith only [congrArg (fun t => j*t) hd]

theorem scaled_rows {a b c u v w p q r s t l : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (eq : u*(v/b*r-w/c*q) - v*(u/a*r-w/c*p) + w*(u/a*q-v/b*p) = 0)
    (hs : s = a/u) (ht : t = b/v) (hl : l = c/w) :
    cross a b c (p*s) (q*t) (r*l) = 0 := by
  rw [hs,ht,hl]
  unfold cross
  field_simp at eq ⊢
  linarith only [eq]

theorem fixed_rank (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m E V z)
    (hw : Growth.PositiveSteady k m E Z w) (det : x 5*z 7 ≠ z 5*x 7)
    (ab : x 6 ≠ z 6) (ac : x 6 ≠ w 6) (bc : z 6 ≠ w 6) :
    rankTest (panel E R x) (panel E V z) (panel E Z w) ≠ 0 := by
  intro zero
  have dep := dependent_rows zero (panel_line hk hm hx) (panel_line hk hm hz) (panel_line hk hm hw)
  simp only [minor,Panel.boundPool,Panel.removal,panel,observe,Reading.free,add_sub_cancel_right] at dep
  have row : cross (x 6) (z 6) (w 6) ((panel E R x).remain*invPool x)
      ((panel E V z).remain*invPool z) ((panel E Z w).remain*invPool w) = 0 :=
    scaled_rows (hx.1 6) (hz.1 6) (hw.1 6) (hx.1 7) (hz.1 7) (hw.1 7) dep rfl rfl rfl
  have lineEq := curve_identity hk hm hx hz hw
  have ne := curved ab ac bc (pool_contrast hm hx hz hk det) lineEq
  apply mul_ne_zero (mul_pos (add_pos (hk 7) hm) he).ne' ne
  unfold cross at *
  linarith only [congrArg (fun v => k 7*v) row,congrArg (fun v => m*v) lineEq,
    congrArg (fun v => (z 6-w 6)*v) (affine_pool hx),
    congrArg (fun v => (w 6-x 6)*v) (affine_pool hz),
    congrArg (fun v => (x 6-z 6)*v) (affine_pool hw)]

#print axioms fixed_rank
end
end GlobalEnvZ.Residence
