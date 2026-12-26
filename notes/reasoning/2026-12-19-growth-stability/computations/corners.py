"""Exact external checks of EnvZGrowthCorners.cornerTests using the Jacobian."""
from certify import (A, B, C, D, F, G, H, I, J, L, M, N, O, U, V, W, m,
                     row, minors, strict)


def verify():
    _, a, b, c, d, e, f = row
    Z = G + I + J
    K = A*C*F*G*J*M*L**2 * (
        (F+Z)*((B+C)**3 + A*B**2 + L*(B+C)**2)
        + C*L*(D*F + F**2 + F*(G+J) + (G+I)*Z + J*(I+J)))
    r = (C*F*(G+H+I+J) + J*G*(C+D+F))*(B*U*L*V*(M+m) - A*C*F*G*J*M)
    s = (2*K*(C*W-B*L*O) + G*J*L**2*(C*F*G+C*F*J+C*G*J+F*G*J)
         * (A*N+A*O+2*L*m+M*O)*(A*M*O-C*F*L)**2)
    upper_e = e + H*J*B*L*O
    upper_f = f + H*J*B*U*L*O
    for x_label, x in [("lower", upper_e-H*J*C*W), ("upper", upper_e)]:
        for y_label, y in [("lower", upper_f-H*J*C*F*W), ("upper", upper_f)]:
            _, _, third, _, fifth = minors([1, a, b, c, d, x, y])
            strict(2*(fifth-r*third)-s, f"linear {x_label}, constant {y_label}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    verify()
