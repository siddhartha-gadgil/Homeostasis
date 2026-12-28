import NetSlowCoreAbundantDelayMargin
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace Delay
variable {G C F R m B O A l τ k p h w H n b c U V : ℝ}
variable {X Y : Fin 6 → ℝ}

/-- Coordinates j,j',j'',T,T',U with T=Ft and U=CF times the total z+t+p+c. -/
def form (R B O k p h w H n b c : ℝ) (X : Fin 6 → ℝ) :=
  (n*H+B*(H+b*n)/2+O*B*(b+c)/2)*(X 3*X 3)+
  (2*H+B*b)*(X 3*X 4)+
  (n+B/2)*(X 4*X 4)+
  (O/2)*(X 5*X 5)+
  (-R)*(X 0*X 4)+
  (R+O*B*R*k)*(X 1*X 3)+
  (-R*n+O*B*R*w)*(X 0*X 3)+
  (R*(n*p-H*h)/2+O*B*R*(-p*w+b*(p*k+h*w))/2+c₀ H B b O c*p*h)*(X 0*X 0)+
  (-R*(p+H*k)+O*B*R*(-p*k+b*k*w)+2*c₀ H B b O c*p*k)*(X 0*X 1)+
  (R*(n*k-h)/2+O*B*R*(-k*(h+w)+b*k^2)/2+c₀ H B b O c*h*k+c₁ H n B b O*p*h)*(X 1*X 1)+
  (2*c₁ H n B b O*p*k)*(X 1*X 2)+
  (c₁ H n B b O*h*k)*(X 2*X 2)

def changeForm (R B O k p h w H n b c : ℝ) (X Y : Fin 6 → ℝ) :=
  (n*H+B*(H+b*n)/2+O*B*(b+c)/2)*(Y 3*X 3+X 3*Y 3)+
  (2*H+B*b)*(Y 3*X 4+X 3*Y 4)+
  (n+B/2)*(Y 4*X 4+X 4*Y 4)+
  (O/2)*(Y 5*X 5+X 5*Y 5)+
  (-R)*(Y 0*X 4+X 0*Y 4)+
  (R+O*B*R*k)*(Y 1*X 3+X 1*Y 3)+
  (-R*n+O*B*R*w)*(Y 0*X 3+X 0*Y 3)+
  (R*(n*p-H*h)/2+O*B*R*(-p*w+b*(p*k+h*w))/2+c₀ H B b O c*p*h)*(Y 0*X 0+X 0*Y 0)+
  (-R*(p+H*k)+O*B*R*(-p*k+b*k*w)+2*c₀ H B b O c*p*k)*(Y 0*X 1+X 0*Y 1)+
  (R*(n*k-h)/2+O*B*R*(-k*(h+w)+b*k^2)/2+c₀ H B b O c*h*k+c₁ H n B b O*p*h)*(Y 1*X 1+X 1*Y 1)+
  (2*c₁ H n B b O*p*k)*(Y 1*X 2+X 1*Y 2)+
  (c₁ H n B b O*h*k)*(Y 2*X 2+X 2*Y 2)

set_option maxHeartbeats 1200000 in
theorem form_deriv {x : ℝ → Fin 6 → ℝ} (d : ∀ i, HasDerivAt (fun t => x t i) (Y i) s) :
    HasDerivAt (fun t => form R B O k p h w H n b c (x t)) (changeForm R B O k p h w H n b c (x s) Y) s := by
  unfold form changeForm
  have h0 := ((d 3).mul (d 3)).const_mul (n*H+B*(H+b*n)/2+O*B*(b+c)/2)
  have h1 := ((d 3).mul (d 4)).const_mul (2*H+B*b)
  have h2 := ((d 4).mul (d 4)).const_mul (n+B/2)
  have h3 := ((d 5).mul (d 5)).const_mul (O/2)
  have h4 := ((d 0).mul (d 4)).const_mul (-R)
  have h5 := ((d 1).mul (d 3)).const_mul (R+O*B*R*k)
  have h6 := ((d 0).mul (d 3)).const_mul (-R*n+O*B*R*w)
  have h7 := ((d 0).mul (d 0)).const_mul (R*(n*p-H*h)/2+O*B*R*(-p*w+b*(p*k+h*w))/2+c₀ H B b O c*p*h)
  have h8 := ((d 0).mul (d 1)).const_mul (-R*(p+H*k)+O*B*R*(-p*k+b*k*w)+2*c₀ H B b O c*p*k)
  have h9 := ((d 1).mul (d 1)).const_mul (R*(n*k-h)/2+O*B*R*(-k*(h+w)+b*k^2)/2+c₀ H B b O c*h*k+c₁ H n B b O*p*h)
  have h10 := ((d 1).mul (d 2)).const_mul (2*c₁ H n B b O*p*k)
  have h11 := ((d 2).mul (d 2)).const_mul (c₁ H n B b O*h*k)
  exact (((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11)

#print axioms form_deriv
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore
