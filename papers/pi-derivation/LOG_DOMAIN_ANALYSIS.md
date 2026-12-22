# Log-domain analysis: the R16 logarithmic curvature flow

Mechanism C of the request (high priority). Source: Reyes (2026), *Logarithmic Curvature Flow, Filament Localization …* (R16), Eqs. 3–25 and 45–62. Calculations: [log_domain.py](calc/log_domain.py) (5 checks) and the filament parts of [geometry.py](calc/geometry.py). Output: [log_domain.json](results/log_domain.json).

## 1. The question

R16 writes $u=\ln\psi$, so the field is already in log form. Could a log increment of u along an angle or a curve supply the factor π between $P_A=\ln\sqrt{3/2}$ and $P_G$? Two separate issues arise:

1. Does the flow produce a log increment proportional to an angle?
2. If it does, is the log **amplitude** u connected to the log **mass**? Mass is the quantity whose recurrence the data measure.

## 2. Correction to the transform (documented, original preserved)

R16 Eqs. 6–8, 10, 12, 13, 15 and 18 write

$$
\nabla^2\psi=e^u\left(\nabla^2u+\lvert\nabla u\rvert^2\right).
$$

The exact identity is $\nabla^2e^u=e^u(\nabla^2u+\nabla u\cdot\nabla u)$, with no complex conjugate. The two agree for real u. The filament ansatz, Eq. 21, makes u complex: $u=f(r)+im\phi+iks$. Then

$$
\nabla u\cdot\nabla u=f'^2-\frac{m^2}{r^2}-k^2,\qquad \lvert\nabla u\rvert^2=f'^2+\frac{m^2}{r^2}+k^2 .
$$

The angular and axial terms change sign. The Cole–Hopf linearization of R16 Eqs. 15–19 is exact with $(\nabla u)^2$ (log_domain.py, symbolic check). With $g=e^f$, the corrected stationary filament equation, keeping R16's Frenet expansion Eq. 20, is

$$
g''+\frac{g'}{r}-\kappa\cos\phi\,g'-\left(\frac{m^2}{r^2}+k^2\right)g=0 .
$$

For $\kappa\to0$ its solutions are the modified Bessel functions $I_m(kr)$ and $K_m(kr)$. Their radial exponential rate is k, an axial wavenumber. This rate is algebraic in the mode data. It is not an angle-to-log conversion.

The printed Eq. 22, $f''+f'/r-\kappa f'+f'^2=0$, has the first integral $d(e^f)/dr=Ce^{\kappa r}/r$ (verified by substitution in geometry.py). Its log rate is $\kappa-1/r$. A log increment of π across the filament would need $\kappa(r_1-r_0)-\ln(r_1/r_0)=\pi$, roughly a radial extent of $\pi/\kappa=\pi R$. That violates the thin-filament assumption $r\ll R$ under which Eq. 20 holds.

## 3. Stationary states cannot turn an angle into a log increment

Stationary configurations are harmonic (R16 Eq. 14). In the plane transverse to the filament:

| Field | $\ln\lvert\psi\rvert$ | Single-valued? |
|---|---|---|
| $r^{\pm n}e^{\pm in\theta}$, n integer | $\pm n\ln r$ | yes |
| $\ln r$ | $\ln\ln r$ | yes |
| $z^{s+i\nu}=e^{(s+i\nu)(\ln r+i\theta)}$ | $s\ln r-\nu\theta$ | only if $\nu=0$ and s is an integer |

A single-valued harmonic field has integer scaling exponents (log_domain.py: $r^p\cos n\theta$ is harmonic iff $p=\pm n$). Its log amplitude depends on angle only through $\ln\lvert\cos n\theta\rvert$, which is periodic with zero net increment around a loop.

The analytic power $z^{s+i\nu}$ (harmonic, symbolic check) is the unique local mechanism by which a log amplitude advances linearly with angle:

$$
\frac{\partial\ln\lvert\psi\rvert}{\partial\theta}=-\nu,\qquad \Delta_{\text{half turn}}\ln\lvert\psi\rvert=-\pi\nu,\qquad \Delta_{\text{full turn}}=-2\pi\nu .
$$

So a log spiral does produce π times a log pitch, the mixed type of [PI_DERIVATION.md](PI_DERIVATION.md) §2. Two conditions block it in WCT:

- **Multivaluedness.** $\nu\ne0$ makes ψ multivalued, so it needs a branch cut, a covering space or a seam. R16 imposes none. The toroidal closure of its §3.1 enforces single-valuedness.
- **Required value.** A half-turn log increment equal to π times the atomic log step means $\pi\nu=\pi\ln\sqrt{3/2}$, that is $\nu=\tfrac12\ln(3/2)=0.2027326$. A full turn gives $\nu=\tfrac14\ln(3/2)=0.1013663$. These are logarithms of the atomic ratio. They are transcendental (Hermite–Lindemann), so no polynomial equation with algebraic coefficients selects them. The condition is the same as the open requirement of the monodromy route ([MONODROMY_ANALYSIS.md](MONODROMY_ANALYSIS.md)).

## 4. Log amplitude is not log mass

R16 assigns mass through the curvature scale of the core curve, $\sigma=\sqrt{\kappa^2+\tau^2}=mc/\hbar$ (Eqs. 24–25). It does not use the field amplitude. A log-periodic structure in $u=\ln\psi$ (in space or angle) therefore says nothing about the log spacing of masses unless a separate law maps amplitude to mass. R16 contains no such map. Following the request's instruction, this analysis does not identify $\ln\psi$ with $\ln m$.

With mass tied to σ, the mass recurrence of a helix family is a recurrence of $1/\sqrt{R^2+p^2}$. That quantity is algebraic in R and p for any family fixed by algebraic closure conditions ([NORMALIZATION_AUDIT.md](NORMALIZATION_AUDIT.md) §2: steps √2, √(3/2), √5 and √11/2 under the different readings). A log spiral in u would not change any of these steps.

## 5. The R16 Koide sector (Eqs. 45–62)

| Equation | Finding |
|---|---|
| 45–51 | $\sigma=e\cos\phi-e^2\cos^2\phi+O(e^3)$, consistent |
| 53 with + sign | requires $b^2=-e^2$: no real solution |
| 53 with − sign | $\sigma_*=1/4$, $(a,b)=(\mp\tfrac12,\pm e)$ |
| 54 | absorbing the offset $\sigma_*$ changes Koide Q, which is not shift-invariant |
| 61 | $b/a=\sqrt2$ is the Koide condition itself, imposed by "suitable normalization" |
| 62 | $\sqrt2^2=2$ and $\sqrt3$ appear as algebraic numbers |

None of these introduces π into a log period. Details: [NORMALIZATION_AUDIT.md](NORMALIZATION_AUDIT.md) §4.

## 6. Result

| Question | Answer |
|---|---|
| Does the R16 flow give a log increment proportional to angle? | Only through $z^{s+i\nu}$ with $\nu\ne0$, which is multivalued and excluded by the topological closure R16 invokes. |
| Would that increment equal π times the atomic step? | Only for $\nu=\tfrac12\ln(3/2)$ or $\tfrac14\ln(3/2)$, which is transcendental and not selected. |
| Does the filament reduction give it? | The printed Eq. 22 needs a radial extent near πR, outside its regime. The corrected equation gives Bessel growth at an axial rate. |
| Can log amplitude stand in for log mass? | No. R16 ties mass to σ, not to ψ. |

The log domain explains why π would naturally appear if WCT fields were log spirals. In that case π times a log pitch is the half-turn log increment. The same analysis shows that the current flow's single-valued, harmonic stationary states exclude that structure, and that nothing fixes the required pitch.
