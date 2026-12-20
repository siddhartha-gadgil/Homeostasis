"""Numerical illustration of 155. Requires NumPy and SciPy. No interval bounds."""
import numpy as np
from scipy.integrate import solve_ivp


def compare(epsilon, frequency):
    """Unit rates and totals with k = 1 + 5 epsilon cos(2 pi frequency epsilon t)."""
    m = epsilon**2

    def rhs(phase, state):
        a, z, t, h, c, r, reduced = state
        p = 1 - a - z - t - h - c
        y = 1 - h - c - r
        wave = 5 * np.cos(2 * np.pi * phase)
        binding = (1 + epsilon * wave) * y
        # Phase counts cycles. The last coordinate solves the slow scalar ODE.
        return np.array([
            z - (1 + binding + m) * a + 2 * h,
            a + t + c - 2 * z + m * (1 - z),
            z - (2 + m) * t,
            binding * a - (2 + m) * h,
            p * r - (2 + m) * c,
            h + c - p * r + m * (1 - r),
            epsilon * 2 / 21 * (8 + reduced * (wave - reduced)),
        ]) / (frequency * epsilon)

    initial = np.sqrt(2) * np.array([epsilon * x for x in (1, 1, .5, .5, .5, 1)] + [2])
    cycles = max(3, int(47 * frequency))
    result = solve_ivp(rhs, (0, cycles), initial, method="Radau", rtol=1e-9,
                       atol=1e-12, t_eval=np.linspace(cycles - 1, cycles, 401))
    if not result.success:
        raise RuntimeError(result.message)
    defect = np.max(np.abs(result.y[:, 0] - result.y[:, -1]))
    # With R=1 the free deficit is h+c+r. Omit the duplicated phase endpoint.
    deficit = result.y[3:6, :-1].sum(axis=0)
    predicted = epsilon * result.y[6, :-1]
    return deficit.mean(), predicted.mean(), max(abs(deficit - predicted)), defect


if __name__ == "__main__":
    print("frequency epsilon mean_loss reduced_mean_loss max_error endpoint_defect")
    for frequency in (.05, .2, 1.):
        for epsilon in (.01, .005, .0025):
            print(frequency, epsilon, *(f"{v:.9g}" for v in compare(epsilon, frequency)))
