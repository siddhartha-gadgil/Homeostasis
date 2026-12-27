import RadiiCancel
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

variable {f : ℝ}

theorem free (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : k 4 ≤ f*m)
    (hp : Growth.PositiveSteady k m E R p) : R-f*E ≤ p 4 := by
  have a := Critical.equilibrium_totals hm p hp.2
  have e : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun a 0
  have r : p 4+p 5+p 6+p 7 = R := congrFun a 1
  have q (i) : velocity k m E R p i = 0 := hp.2 i
  have h3 := q 3
  have h5 := q 5
  have h6 := q 6
  have h7 := q 7
  norm_num [velocity,envz_field] at h3 h5 h6 h7
  have pe : p 2 ≤ E := by linarith only [e,hp.1 0,hp.1 1,hp.1 3,hp.1 5,hp.1 7]
  apply le_of_mul_le_mul_left _ hm
  linarith only [h3,h5,h6,h7,congrArg (fun x => m*x) r,mul_pos hm (hp.1 3),
    mul_pos (hk 10) (hp.1 7),mul_le_mul_of_nonneg_left pe (hk 4).le,
    mul_le_mul_of_nonneg_right hf ((hp.1 2).trans_le pe).le]

theorem donor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : k 4 ≤ f*m)
    (h : Area.Support k m E R S) (hx : x ∈ S) : (1+f)*x 3 ≤ f*E := by
  obtain ⟨y,hy,peak,eq⟩ := h.peak (fun z => z 3+z 5) (by fun_prop)
    (fun _ _ hd => (hasDerivAt_pi.mp hd 3).add (hasDerivAt_pi.mp hd 5))
  have e : y 0+y 1+y 2+y 3+y 5+y 7 = E := congrFun (h.totals _ hy) 0
  have nn : ∀ i, 0 ≤ y i := h.nn _ hy
  have nz : 0 ≤ f := nonneg_of_mul_nonneg_left ((hk 4).le.trans hf) hm
  have u : y 2 ≤ E-(y 3+y 5) := by linarith only [nn 0,nn 1,nn 7,e]
  have p : x 3 ≤ y 3+y 5 := by linarith only [peak x hx,show 0 ≤ x 5 from h.nn _ hx 5]
  norm_num [velocity,envz_field] at eq
  apply le_of_mul_le_mul_left _ hm
  linarith only [eq,mul_le_mul_of_nonneg_right hf (nn 2),mul_nonneg (hk 7).le (nn 5),
    mul_le_mul_of_nonneg_left u (mul_nonneg nz hm.le),
    mul_le_mul_of_nonneg_left p (show 0 ≤ m*(1+f) by positivity)]

theorem reserve (hk : ∀ i, 0 < k i) (hm : 0 < m) (hf : k 4 ≤ f*m) (le : f ≤ M)
    (supply : f*E*(k 10/m-M) ≤ (M-f)*(R-f*E)) (fast : M ≤ k 10/m)
    (hp : Growth.PositiveSteady k m E R p) (h : Area.Support k m E R S) (hx : x ∈ S) :
    Reserve M (k 10/m) ((f-M)/(1+f)) M p x := by
  have nz : 0 ≤ f := nonneg_of_mul_nonneg_left ((hk 4).le.trans hf) hm
  have a := mul_le_mul_of_nonneg_left (free hk hm hf hp) (sub_nonneg.mpr le)
  have b := mul_le_mul_of_nonneg_right (donor hk hm hf h hx) (sub_nonneg.mpr fast)
  unfold Reserve
  apply le_of_mul_le_mul_left _ (show 0 < 1+f by positivity)
  linarith only [a,b,supply,congrArg (fun z => z*p 4)
    (div_mul_cancel₀ (f-M) (show 1+f ≠ 0 by positivity))]

#print axioms free
#print axioms donor
#print axioms reserve
end
end GlobalEnvZ.Width.Radii
