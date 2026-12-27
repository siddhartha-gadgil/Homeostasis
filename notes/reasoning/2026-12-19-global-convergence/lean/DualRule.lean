import DeliveryRule
namespace GlobalEnvZ.Priced.Dual
open Delivery

def image (r : Rule) (x : Row) : Row :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let d : ℤ := r.d
  let b := -(r.g:ℤ)*c
  let u := (r.h:ℤ)*(a-h)
  ![800*a+d*(-2*a+z+h)+b,800*z+d*(a-2*z+t)+b,800*t+d*(z-2*t)+b,
    800*h+d*(2*a-2*h+w)+b+u,800*w+u+r.q*c,
    800*c+r.j*(z-w-c)+b-r.i*c-r.q*c]

def Valid (p : Data) (r : Rule) : Prop :=
  ∀ i, i < p.n → ∃ w, p.good i 800 (image r (p.v i)) (image r (p.v i)) w = true

end GlobalEnvZ.Priced.Dual
