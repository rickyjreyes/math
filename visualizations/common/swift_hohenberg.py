"""Complex Swift–Hohenberg amplitude equation on a flat torus T^d_L (d = 1, 2).

    ∂_t A = (r − aΔ − bΔ²) A − β|A|² A,
    E[A]  = ∫ ( −r|A|² − a|∇A|² + b|ΔA|² + (β/2)|A|⁴ ) dx     (Lebesgue measure, |Ω| = L^d).

Fourier coefficients use A(x) = Σ_n Â_n e^{i k_n·x}, k_n = 2πn/L, i.e. Â = fftn(A)/N^d.
"""
from __future__ import annotations

import numpy as np

from .spectral import etdrk4, wavenumbers


class SH:
    def __init__(self, L, N, r, a, b, beta, d=1):
        self.L, self.N, self.r, self.a, self.b, self.beta, self.d = L, N, r, a, b, beta, d
        k = wavenumbers(N, L)
        if d == 1:
            self.k2 = k**2
        else:
            KX, KY = np.meshgrid(k, k, indexing="ij")
            self.k2 = KX**2 + KY**2
        self.lam = r + a * self.k2 - b * self.k2**2          # linear symbol λ(k)
        self.vol = L**d
        self.Nd = N**d

    # transforms between grid values and coefficients Â
    def to_coef(self, A):
        return np.fft.fftn(A) / self.Nd

    def to_grid(self, c):
        return np.fft.ifftn(c) * self.Nd

    def nonlinear(self, c):
        A = self.to_grid(c)
        return self.to_coef(-self.beta * np.abs(A) ** 2 * A)

    def rhs(self, c):
        return self.lam * c + self.nonlinear(c)

    def energy(self, c):
        p = np.abs(c) ** 2
        quad = self.vol * np.sum((-self.r - self.a * self.k2 + self.b * self.k2**2) * p)
        A = self.to_grid(c)
        quart = self.vol * np.mean(np.abs(A) ** 4)
        return float(quad + self.beta / 2 * quart)

    def l2sq(self, c):
        return float(self.vol * np.sum(np.abs(c) ** 2))

    def run(self, c0, h, nsteps, every=1, callback=None):
        return etdrk4(c0, self.lam.astype(float), self.nonlinear, h, nsteps, every, callback)
