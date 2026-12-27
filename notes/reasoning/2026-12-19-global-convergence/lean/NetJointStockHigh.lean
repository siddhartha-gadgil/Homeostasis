import NetJointStockOutput
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

def floor (k : Nine.Rates) :=
  min 1 (min (k 7) (k 1*lowRate k/((k 1+k 2+1)*(k 0+1+loss k))))

def rate (k : Nine.Rates) :=
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  let l := b+g+(b+g+d+f+1)+1
  min (lowRate k) (floor k/(l+(1+k 9/k 10)*(2*f+1)))

theorem level (hk : ∀ i, 0 < k i) : 0 < floor k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pr := low_pos hk
  unfold floor loss
  dsimp only
  positivity

theorem positive (hk : ∀ i, 0 < k i) : 0 < rate k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pr := low_pos hk
  have pq := level hk
  unfold rate
  dsimp only
  positivity

theorem high {q : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9) (hl : l=b+g+(b+g+d+f+1)+1)
    (pq : 0 < q) (one : q ≤ 1) (tr : q ≤ k 7)
    (pay : q*((k 1+k 2+1)*(k 0+1+loss k)) ≤ k 1*(k 8*(m*E)))
    (small : k 5*(R+E) < q/(l+(1+k 9/k 10)*(2*f+1)))
    (slow : k 8*(k 5*E*R) < q/(l+(1+k 9/k 10)*(2*f+1))) :
    ClassGlobal k m E R := by
  have h9 := hk 9
  have h10 := hk 10
  have h8 := hk 8
  have h5 := hk 5
  have h1 := hk 1
  have h2 := hk 2
  have pm : 0 < loss k := by unfold loss; dsimp only; positivity
  have pc : 0 < (1+k 9/k 10)*(2*f+1) := by positivity
  have v := (lt_div_iff₀ (add_pos pl pc)).mp small
  have w := (lt_div_iff₀ (add_pos pl pc)).mp slow
  have gap : l*k 5*(R+E) < q := by
    linarith only [v,mul_pos pc (mul_pos h5 (add_pos hr he))]
  have bound : (1+k 9/k 10)*(2*f+1)*(k 8*(k 5*E*R)) ≤ q := by
    linarith only [w,mul_pos pl (mul_pos h8 (mul_pos (mul_pos h5 he) hr))]
  have p1 : 1 ≤ (1+k 9/k 10)*(2*f+1) := by
    nlinarith [div_pos h9 h10,mul_pos pf (div_pos h9 h10)]
  have sm : k 8*(k 5*E*R) ≤ q := by
    linarith only [bound,mul_le_mul_of_nonneg_right p1 (mul_pos h8 (mul_pos (mul_pos h5 he) hr)).le]
  have cap : (k 1+k 2+1)*((k 0+1)*q+loss k*(k 8*(k 5*E*R))) ≤ k 8*k 1*(m*E) := by
    linarith only [pay,mul_le_mul_of_nonneg_left sm
      (mul_pos (add_pos (add_pos h1 h2) zero_lt_one) pm).le]
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk hm he hr
  apply AllCapture.test hk hm he hr pb pg pd pf pl hd hg hb hf hl hp
    (output hk hm (P := k 5*E*R) (fun _ hs _ hx => flux hk hm.le hs hx) pf pq one cap hp bound) gap one tr
  exact fun _ hs _ hx => JointStock.supply hk hm one cap hs (fun _ hz => flux hk hm.le hs hz) hx

#print axioms positive
#print axioms high
end JointStock
end
end GlobalEnvZ.Crossing.Net
