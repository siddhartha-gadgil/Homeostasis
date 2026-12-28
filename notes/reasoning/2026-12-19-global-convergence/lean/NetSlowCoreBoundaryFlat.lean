import NetSlowCoreBoundarySlack
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem flat_h (hk : ∀ i, 0 < k i) (h : Support k 0 E R S)
    (flat : ∀ x ∈ S, x 6 = Growth.Y k)
    (stock : ∀ x ∈ S, ∀ y ∈ S, Critical.W k x = Critical.W k y) :
    ∃ x ∈ S, ∀ y ∈ S, y 7 = x 7 := by
  obtain ⟨u,hu⟩ := h.ne
  have hy : 0 ≤ Growth.Y k := (flat u hu) ▸ h.nn _ hu 6
  obtain ⟨b,⟨v,hv,eq⟩,up⟩ := Flat.estimates h hk hy flat 1
  obtain ⟨x,hx,mx,dx⟩ := h.peak Flat.Z (by unfold Flat.Z; fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 0).add (hasDerivAt_pi.mp d 1))
  simp only [one_mul] at eq up
  have zx := le_antisymm (up x hx).2.2.1 (eq.trans_le (mx v hv))
  have dy := Flat.fixed_deriv h (fun x => x 6) (fun _ _ d => hasDerivAt_pi.mp d 6)
    (fun a ha c hc => (flat a ha).trans (flat c hc).symm) x hx
  have sat : k 2*b.a+k 3*b.w+k 10*b.h = k 2*x 0+k 3*Flat.W x+k 10*x 7 := by
    rw [← slack hk b,← zx]
    simp [Flat.W,Flat.Z,velocity,envz_field] at dx dy ⊢
    linarith only [dx,dy]
  obtain ⟨a,g,_,w⟩ := up x hx
  have la := mul_le_mul_of_nonneg_left a (hk 2).le
  have lg := mul_le_mul_of_nonneg_left g (hk 10).le
  have lw := mul_le_mul_of_nonneg_left w (hk 3).le
  have ax : b.a ≤ x 0 := le_of_mul_le_mul_left (by linarith only [sat,lg,lw]) (hk 2)
  have gx : b.h ≤ x 7 := le_of_mul_le_mul_left (by linarith only [sat,la,lw]) (hk 10)
  have wx : b.w ≤ Flat.W x := le_of_mul_le_mul_left (by linarith only [sat,la,lg]) (hk 3)
  refine ⟨x,hx,?_⟩
  intro y hy'
  obtain ⟨ay,gy,zy,wy⟩ := up y hy'
  obtain ⟨r,t,o,_⟩ := Critical.coeff hk
  have q : 0 < 1 - τ k := sub_pos.mpr ((div_lt_one (add_pos (hk 3) (hk 4))).mpr
    (lt_add_of_pos_right _ (hk 4)))
  refine le_antisymm (gy.trans gx) (le_of_mul_le_mul_left ?_ (add_pos r o))
  have st := stock x hx y hy'
  have aa := mul_le_mul_of_nonneg_left (ay.trans ax) r.le
  have zz := mul_le_mul_of_nonneg_left (zy.trans zx.ge) q.le
  have ww := mul_le_mul_of_nonneg_left (wy.trans wx) t.le
  simp only [Critical.W,Flat.W,Flat.Z] at st zz ww
  linarith only [st,aa,zz,ww,(h.mass hx).2,(h.mass hy').2,flat x hx,flat y hy']

#print axioms flat_h
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
