"""Fourier pseudo-spectral ETDRK4 integrator (Cox–Matthews; Kassam–Trefethen contour form).

Used only for numerical illustrations of stated results on periodic domains.
The linear part must be diagonal in the Fourier basis (symbol ``Lsym``); the
nonlinear part is evaluated pseudo-spectrally with 2/3-rule dealiasing off by
default (the illustrations use resolved, smooth data).
"""
from __future__ import annotations

import numpy as np


def etdrk4_coeffs(Lsym, h, M=32):
    Lh = h * Lsym
    real = np.isrealobj(Lsym)
    # Real symbols: upper half circle + real part (Kassam-Trefethen).  Complex symbols: the
    # full circle is required, since the real-part trick is then invalid.
    if real:
        r = np.exp(1j * np.pi * (np.arange(1, M + 1) - 0.5) / M)
    else:
        r = np.exp(2j * np.pi * (np.arange(1, 2 * M + 1) - 0.5) / (2 * M))
    LR = Lh[..., None] + r
    E = np.exp(Lh)
    E2 = np.exp(Lh / 2)
    Q = h * np.mean((np.exp(LR / 2) - 1) / LR, axis=-1)
    f1 = h * np.mean((-4 - LR + np.exp(LR) * (4 - 3 * LR + LR**2)) / LR**3, axis=-1)
    f2 = h * np.mean((2 + LR + np.exp(LR) * (-2 + LR)) / LR**3, axis=-1)
    f3 = h * np.mean((-4 - 3 * LR - LR**2 + np.exp(LR) * (4 - LR)) / LR**3, axis=-1)
    if real:
        Q, f1, f2, f3 = Q.real, f1.real, f2.real, f3.real
    return E, E2, Q, f1, f2, f3


def etdrk4(v, Lsym, Nfun, h, nsteps, every=1, callback=None):
    """Advance Fourier coefficients v under v' = Lsym*v + Nfun(v). Returns final v.

    callback(step, v) is called at step 0 and every ``every`` steps."""
    E, E2, Q, f1, f2, f3 = etdrk4_coeffs(Lsym, h)
    if callback:
        callback(0, v)
    for n in range(1, nsteps + 1):
        Nv = Nfun(v)
        a = E2 * v + Q * Nv
        Na = Nfun(a)
        b = E2 * v + Q * Na
        Nb = Nfun(b)
        c = E2 * a + Q * (2 * Nb - Nv)
        Nc = Nfun(c)
        v = E * v + Nv * f1 + 2 * (Na + Nb) * f2 + Nc * f3
        if callback and n % every == 0:
            callback(n, v)
    return v


def wavenumbers(N, L):
    return 2 * np.pi * np.fft.fftfreq(N, d=L / N)
