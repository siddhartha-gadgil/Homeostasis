import NetAllCaptureOutput
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def floorRate (k : Nine.Rates) (R : ℝ) :=
  min 1 (min (k 7) (k 8*k 1*(R*WeakCapture.radius k R)/cost k R))

def threshold (k : Nine.Rates) (R : ℝ) :=
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  let l := b+g+(b+g+d+f+1)+1
  min (WeakCapture.radius k R) (floorRate k R/(l+fee k R f))

theorem positive (hk : ∀ i, 0 < k i) (hr : 0 < R) : 0 < threshold k R := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have r := WeakCapture.radius_pos hk hr
  unfold threshold
  dsimp only
  unfold floorRate cost fee
  positivity

theorem unchanged (v : ℝ) : threshold (Function.update k 5 v) R = threshold k R := by
  simp [threshold,floorRate,fee,cost,WeakCapture.unchanged,Function.update]

theorem above {q : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9) (hl : l=b+g+(b+g+d+f+1)+1)
    (pq : 0 < q) (one : q ≤ 1) (tr : q ≤ k 7) (cap : q*cost k R ≤ k 8*k 1*(m*E))
    (small : k 5*(R+E) < q/(l+fee k R f)) : ClassGlobal k m E R := by
  have h9 := hk 9
  have h10 := hk 10
  have h8 := hk 8
  have pp : 0 < fee k R f := by unfold fee; positivity
  have z := (lt_div_iff₀ (add_pos pl pp)).mp small
  have gap : l*k 5*(R+E) < q := by
    linarith only [z,mul_pos pp (mul_pos (hk 5) (add_pos hr he))]
  have bound : fee k R f*(k 5*E) ≤ q := by
    linarith only [z,mul_pos pl (mul_pos (hk 5) (add_pos hr he)),mul_pos pp (mul_pos (hk 5) hr)]
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk hm he hr
  apply test hk hm he hr pb pg pd pf pl hd hg hb hf hl hp
    (output hk hr hm pf pq one cap hp bound) gap one tr
  exact fun _ hs _ hx => supply hk hr hm one cap hs hx

#print axioms positive
#print axioms unchanged
#print axioms above
end AllCapture
end
end GlobalEnvZ.Crossing.Net
