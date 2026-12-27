import TotalBounds
namespace GlobalEnvZ.Total
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

theorem constant (u : Support k m E R S) (hk : ∀ i, 0 < k i)
    (hm : 0 < m) (he : 0 < E) (flat : ∀ x ∈ S, output x = y) : S.Subsingleton := by
  obtain ⟨x,hx,low⟩ := u.compact.exists_isMinOn u.ne (continuous_apply 7).continuousOn
  have hy : 0 ≤ y := (flat x hx) ▸ (show 0 ≤ output x from add_nonneg (u.nn _ hx 6) (u.nn _ hx 7))
  let L := k 8*x 6
  have hl : 0 ≤ L := mul_nonneg (hk 8).le (u.nn _ hx 6)
  obtain ⟨b,_,up⟩ := estimates u hk flat hx (fun _ h => low h) 1 (.inl rfl)
  obtain ⟨c,⟨z,hz,ez⟩,dn⟩ := estimates u hk flat hx (fun _ h => low h) (-1) (.inr rfl)
  obtain ⟨bh,ba,bz⟩ := b.control hk hm hl
  obtain ⟨ch,ca,cz⟩ := c.control hk hm hl
  have nz : c.z ≤ 0 := by
    rw [ez]
    unfold Z X
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (add_nonneg (add_nonneg (u.nn _ hz 0) (u.nn _ hz 7)) (u.nn _ hz 1))
  have cf : 0 < coeff k m L := by
    by_contra! non
    have v := mul_nonneg_of_nonpos_of_nonpos non nz
    have w := mul_pos (add_pos (add_pos (hk 4) hm) (hk 3)) (mul_pos hm (add_pos_of_pos_of_nonneg he hy))
    linarith only [cz,v,w]
  have z0 : b.z+c.z ≤ 0 := nonpos_of_mul_nonpos_right (by
    linarith only [bz,cz] : coeff k m L*(b.z+c.z) ≤ 0) cf
  obtain ⟨r,_,a⟩ := gains hk hm hl
  have a0 : b.a+c.a ≤ 0 := by linarith only [ba,ca,mul_nonpos_of_nonneg_of_nonpos a z0]
  have h0 : b.h+c.h ≤ 0 := by linarith only [bh,ch,mul_nonpos_of_nonneg_of_nonpos r a0]
  have w0 : b.w+c.w ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (add_pos (hk 4) hm)
    linarith only [b.stock,c.stock,mul_nonpos_of_nonneg_of_nonpos (hk 4).le z0,
      mul_nonpos_of_nonneg_of_nonpos (hk 10).le h0]
  have out := output_zero u flat
  intro v hv w hw
  have eq : ∀ a ∈ S, ∀ d ∈ S,
      X a ≤ X d ∧ a 7 ≤ d 7 ∧ Z a ≤ Z d ∧ W a ≤ W d := by
    intro a ha d hd
    obtain ⟨x1,x2,x3,x4⟩ := up a ha
    obtain ⟨y1,y2,y3,y4⟩ := dn d hd
    exact ⟨by linarith only [x1,y1,a0],by linarith only [x2,y2,h0],
      by linarith only [x3,y3,z0],by linarith only [x4,y4,w0]⟩
  have l := eq v hv w hw
  have r' := eq w hw v hv
  have va := le_antisymm l.1 r'.1
  have vh := le_antisymm l.2.1 r'.2.1
  have vv := out v hv
  have ww := out w hw
  have vy := (flat v hv).trans (flat w hw).symm
  unfold output at vy
  simp [output,velocity,envz_field] at vv ww
  have vc : v 5 = w 5 := by
    apply mul_left_cancel₀ (hk 7).ne'
    linarith only [vv,ww,congrArg (fun q => m*q) vy,congrArg (fun q => k 10*q) vh]
  have vz := le_antisymm l.2.2.1 r'.2.2.1
  have vt := le_antisymm l.2.2.2 r'.2.2.2
  simp [W,Z,X] at vz vt va
  ext i
  fin_cases i <;> norm_num <;> linarith only [va,vh,vc,vz,vt,vy,u.mass hv,u.mass hw]

#print axioms constant
end
end GlobalEnvZ.Total
