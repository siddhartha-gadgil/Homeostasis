import FaceData
namespace GlobalEnvZ.Priced.Face

def Map.direct (r : Map) (x : Row) : Row :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let d : ℤ := r.d
  let b := r.l*a-r.h*(h+w)
  let y := r.j*c
  ![80000*a+d*(z-a+2*h)-b,80000*z+d*(a+t-2*z)+y,80000*t+d*(z-2*t),
    80000*h+b-2*d*h,80000*w+d*h-y,
    80000*c-y-r.g*(a+z+t+h+c)+r.q*(w-c)-r.u*c]

def Direct (p : Data) (a b : Map) := ∀ i, i < p.n → ∃ r,
  p.good i 80000 (a.direct (p.v i)) (b.direct (p.v i)) r = true

end GlobalEnvZ.Priced.Face
