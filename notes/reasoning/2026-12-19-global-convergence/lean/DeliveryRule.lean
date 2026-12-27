import AffineCapture
namespace GlobalEnvZ.Priced.Delivery
open Nine
noncomputable section

/-- Integer multipliers of the first-order drift, catalytic transfer,
capture, dissociation, partner binding, output binding and excess output. -/
structure Rule where
  d : ℕ
  j : ℕ
  g : ℕ
  i : ℕ
  q : ℕ
  h : ℕ
  e : ℕ

def Rule.image (r : Rule) (s : Bool) (x : Row) : Row :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let n := 100-2*(r.e:ℤ)
  let d : ℤ := r.d
  let binding := (if s then d*a else 0) - r.h*(h+w) + r.e*a
  let release : ℤ := r.j*c
  let transfer := r.g*(-a-z-t-h-c)+r.q*(w-c)-r.i*c
  ![n*a+d*(z-a+2*h)-binding,n*z+d*(a+t-2*z)+release,n*t+d*(z-2*t),
    n*h+binding-2*d*h,n*w+d*h-release,n*c+transfer-release]

def Checked (d : Data) (r : Rule) : Prop :=
  ∀ i, i < d.n → ∃ p, d.good i 100 (r.image false (d.v i)) (r.image true (d.v i)) p = true

structure Family where
  data : Data
  ok : data.priceOK = true
  pos : 0 < data.n
  axes : ∀ i : Fin 6, ∃ a w, data.axis i a w = true

end
end GlobalEnvZ.Priced.Delivery
