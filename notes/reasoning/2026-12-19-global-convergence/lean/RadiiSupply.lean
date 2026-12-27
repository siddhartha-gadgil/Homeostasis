import RadiiCancel
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

variable {f : ℝ}

theorem flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : delivery k m ≤ f*m)
    {z t B : ℝ} (ht : 0 ≤ t) (balance : k 2*z = (k 3+k 4+m)*t) (cap : z+t ≤ B) :
    k 4*t ≤ f*m*B := by
  have c := hk 2
  have g := hk 3
  have a := hk 4
  have e : k 4*t = delivery k m*(z+t) := by
    unfold delivery
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
    linarith only [congrArg (fun x => k 4*x) balance]
  have p : 0 ≤ z+t := nonneg_of_mul_nonneg_right
    (show 0 ≤ delivery k m*(z+t) by rw [← e]; positivity) (delivery_pos hk hm)
  rw [e]
  exact mul_le_mul hf cap p ((delivery_pos hk hm).le.trans hf)

theorem supply_peak (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : delivery k m ≤ f*m)
    (h : Area.Support k m E R S) (hx : x ∈ S) : k 4*x 2 ≤ f*m*E := by
  obtain ⟨z,hz,peak,eq⟩ := h.peak (fun z => z 2) (by fun_prop)
    (fun _ _ hd => hasDerivAt_pi.mp hd 2)
  have e : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (h.totals _ hz) 0
  have nn : ∀ i, 0 ≤ z i := h.nn _ hz
  norm_num [velocity,envz_field] at eq
  exact (mul_le_mul_of_nonneg_left (peak x hx) (hk 4).le).trans
    (flux hk hm hf (z := z 1) (nn 2) (by linarith only [eq])
      (by linarith only [e,nn 0,nn 3,nn 5,nn 7]))

theorem free (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : delivery k m ≤ f*m)
    (h : Area.Support k m E R S) (hx : x ∈ S) : R-f*E ≤ x 4 := by
  obtain ⟨z,hz,peak,eq⟩ := h.peak (fun z => z 3+z 5+z 6+z 7) (by fun_prop)
    (fun _ _ hd => (((hasDerivAt_pi.mp hd 3).add (hasDerivAt_pi.mp hd 5)).add
      (hasDerivAt_pi.mp hd 6)).add (hasDerivAt_pi.mp hd 7))
  have r : x 4+x 5+x 6+x 7 = R := congrFun (h.totals _ hx) 1
  norm_num [velocity,envz_field] at eq
  have q : R-x 4 ≤ z 3+z 5+z 6+z 7 := by
    linarith only [peak x hx,r,show 0 ≤ x 3 from h.nn _ hx 3]
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_left q hm.le,eq,supply_peak hk hm hf h hz,
    mul_nonneg (hk 10).le (show 0 ≤ z 7 from h.nn _ hz 7)]

theorem donor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : delivery k m ≤ f*m)
    (hp : Growth.PositiveSteady k m E R p) : (1+f)*p 3 ≤ f*E := by
  have e : p 0+p 1+p 2+p 3+p 5+p 7 = E :=
    congrFun (Critical.equilibrium_totals hm p hp.2) 0
  have q (i) : velocity k m E R p i = 0 := hp.2 i
  have h2 := q 2
  have h3 := q 3
  have h5 := q 5
  norm_num [velocity,envz_field] at h2 h3 h5
  have b := flux hk hm hf (z := p 1) (hp.1 2).le (by linarith only [h2])
    (show p 1+p 2 ≤ E-p 3 by linarith only [e,hp.1 0,hp.1 5,hp.1 7])
  apply le_of_mul_le_mul_left _ hm
  linarith only [b,h3,h5,mul_pos (hk 7) (hp.1 5),mul_pos hm (hp.1 5)]

theorem reserve (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : delivery k m ≤ f*m) (le : f ≤ M)
    (supply : f*E*(k 10/m-M) ≤ (M-f)*(R-f*E)) (fast : M ≤ k 10/m)
    (hp : Growth.PositiveSteady k m E R p) (h : Area.Support k m E R S) (hx : x ∈ S) :
    Reserve M (k 10/m) ((f-M)/(1+f)) M p x := by
  have nz : 0 ≤ f := nonneg_of_mul_nonneg_left ((delivery_pos hk hm).le.trans hf) hm
  have a := mul_le_mul_of_nonneg_left (free hk hm hf h hx) (sub_nonneg.mpr le)
  have b := mul_le_mul_of_nonneg_right (donor hk hm hf hp) (sub_nonneg.mpr fast)
  unfold Reserve
  apply le_of_mul_le_mul_left _ (show 0 < 1+f by positivity)
  linarith only [a,b,supply,congrArg (fun z => z*x 4)
    (div_mul_cancel₀ (f-M) (show 1+f ≠ 0 by positivity))]

#print axioms supply_peak
#print axioms free
#print axioms donor
#print axioms reserve
end
end GlobalEnvZ.Width.Radii
