import RadiiExcess
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem serial_le (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    serial k m ≤ min (delivery k m) (k 7) := by
  have p := delivery_pos hk hm
  have j := hk 7
  unfold serial
  apply le_min <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith

theorem serial_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (a : serial k m ≤ 9/5*m) :
    delivery k m/m ≤ 9/5*(1+(1+delivery k m/m)*(m/k 7)) := by
  have pf := delivery_pos hk hm
  have j := hk 7
  rw [serial,div_le_iff₀ (by positivity)] at a
  field_simp
  linarith only [a]

theorem transfer_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : Area.Support k m E R S) (hx : x ∈ S) : R-(1+k 7/m)*E ≤ x 4 := by
  obtain ⟨z,hz,peak,eq⟩ := h.peak (fun z => z 6+z 7) (by fun_prop)
    (fun _ _ hd => (hasDerivAt_pi.mp hd 6).add (hasDerivAt_pi.mp hd 7))
  have r : x 4+x 5+x 6+x 7 = R := congrFun (h.totals _ hx) 1
  have c (y) (hy : y ∈ S) : y 5 ≤ E := by
    have e : y 0+y 1+y 2+y 3+y 5+y 7 = E := congrFun (h.totals _ hy) 0
    have nn : ∀ i, 0 ≤ y i := h.nn _ hy
    linarith only [nn 0,nn 1,nn 2,nn 3,nn 7,e]
  have q : R-E-x 4 ≤ z 6+z 7 := by linarith only [peak x hx,c _ hx,r]
  norm_num [velocity,envz_field] at eq
  apply le_of_mul_le_mul_left _ hm
  linarith only [eq,mul_le_mul_of_nonneg_left q hm.le,
    mul_le_mul_of_nonneg_left (c _ hz) (hk 7).le,
    mul_nonneg (hk 10).le (show 0 ≤ z 7 from h.nn _ hz 7),
    congrArg (fun r => r*E) (div_mul_cancel₀ (k 7) hm.ne')]

theorem envelope {f t : ℝ} (pt : 0 < t) (a : f ≤ 9/5*(1+(1+f)*t)) :
    f ≤ 21/10+9*t ∨ 1+1/t ≤ 21/10+9*t := by
  rcases le_total t (5/18) with u|u
  · left
    by_contra! hi
    linarith only [a,mul_pos (sub_pos.mpr hi) (show 0 < 1-9/5*t by linarith),
      mul_nonneg pt.le (sub_nonneg.mpr u),u]
  right
  have b := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5/18) u
  linarith only [u,b]

theorem retained (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (ab : 35*E ≤ R)
    (a : serial k m ≤ 9/5*m) (h : Area.Support k m E R S) (hx : x ∈ S) :
    (329/10-9*(m/k 7))*E ≤ x 4 := by
  rcases envelope (div_pos hm (hk 7)) (serial_bound hk hm a) with l|l
  · have hf := free hk hm (f := delivery k m/m) (div_mul_cancel₀ _ hm.ne').ge h hx
    linarith only [hf,ab,mul_le_mul_of_nonneg_right l he.le]
  rw [one_div,inv_div] at l
  linarith only [transfer_peak hk hm h hx,ab,mul_le_mul_of_nonneg_right l he.le]

#print axioms serial_le
#print axioms retained
end
end GlobalEnvZ.Width.Radii
