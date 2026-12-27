import RadiiSerial
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem link {f t o : ℝ} (pf : 0 < f) (he : 0 < E) (ho : o ≤ 201/20)
    (a : f ≤ 9/5*(1+(1+f)*t)) (pn : 0 ≤ p 3) (xn : 0 ≤ x 4)
    (don : (1+f)*p 3 ≤ f*E) (ret : (329/10-9*t)*E ≤ x 4) (pt : 0 ≤ t) :
    Reserve (223/100) o ((f-223/100)/(1+f)) (223/100*(1+t)) p x := by
  let d := (f-223/100)/(1+f)
  let L := 223/100*(1+t)
  have e : d*(1+f) = f-223/100 := div_mul_cancel₀ _ (by positivity)
  have gap : 43/180*f ≤ (1+f)*(L-(223/100+d)) := by
    unfold L
    linarith only [e,a]
  have cost : (o-L)*E ≤ 43/180*x 4 := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right ho he.le,ret,he,mul_nonneg pt he.le]
  unfold Reserve
  change x 4*(223/100+d-L)+p 3*(o-L) ≤ 0
  apply le_of_mul_le_mul_left _ (show 0 < 1+f by positivity)
  have loss := mul_le_mul_of_nonneg_left gap xn
  rcases le_total o L with l|l
  · linarith only [loss,mul_nonneg xn pf.le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0 ≤ 1+f by positivity) pn) (sub_nonpos.mpr l)]
  linarith only [loss,mul_le_mul_of_nonneg_right don (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left cost pf.le]

theorem serial_frame (hk : ∀ i, 0 < k i) (hm : 0 < m) {N : ℝ} (fast : 223/100 ≤ N) (upper : N ≤ k 10/m)
    (margin : 2*(k 0*(k 0+k 1)+k 1*(223/100*m)) ≤ m^2) :
    let f := delivery k m/m
    Shift k m (223/100) N ((f-223/100)/(1+f)) (223/100*(1+m/k 7)) (k 10/k 0) := by
  intro f
  have a := hk 0
  have b := hk 1
  have o := hk 10
  have j := hk 7
  have pf : 0 < f := div_pos (delivery_pos hk hm) hm
  let d := (f-223/100)/(1+f)
  have e : d*(1+f) = f-223/100 := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨hk,hm,by norm_num,?_,?_,?_,?_,?_,?_,by linarith,by linarith⟩,
    div_mul_cancel₀ _ a.ne',?_,?_⟩
  · change 0 < 223/100+d
    apply pos_of_mul_pos_left _ (show 0 ≤ 1+f by positivity)
    linarith only [e,pf]
  · linarith only [div_pos hm j]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · change delivery k m*(1-d) ≤ m*(223/100+d)
    rw [show delivery k m = f*m from (div_mul_cancel₀ _ hm.ne').symm]
    linarith only [congrArg (fun z => z*m) e]
  · linarith only [div_mul_cancel₀ m j.ne']
  · exact Or.inr fast
  · apply lt_of_le_of_lt upper
    apply div_lt_div_of_pos_left o a
    by_contra! hi
    linarith only [margin,mul_pos b hm,mul_pos a b,pow_le_pow_left₀ hm.le hi 2,sq_pos_of_pos hm]
  apply le_trans (mul_le_mul_of_nonneg_left upper (by positivity))
  field_simp
  linarith only [margin]

#print axioms link
#print axioms serial_frame
end
end GlobalEnvZ.Width.Radii
