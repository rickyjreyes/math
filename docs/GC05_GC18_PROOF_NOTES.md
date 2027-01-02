# GC05 and GC18 research notes

These results leave the original registry questions open. Throughout, the spatial domain is the plane and the cubic and quintic strengths are positive. The Fourier transform here uses angular frequencies.

## GC05. Two necessary conditions

Let $u$ be a continuous periodic $H^2$ solution of

$$
i u_t=(\Delta+k^2)^2u+F,\qquad F=-\beta |u|^2u+\gamma |u|^4u.
$$

Write $u_n,F_n$ for its temporal coefficients with convention $e^{-in\omega t}$, $\omega=2\pi/T>0$. All arguments apply for every real $k$. Continuity into $H^2$ on one period gives uniform $L^2$ and $L^\infty$ bounds by Sobolev embedding. Thus $F$ is continuous into $L^1$ by the product estimate with two factors in $L^2$ and the others in $L^\infty$. The compact time orbit also gives uniform spatial tail control in $H^2$ by finite approximation. No weighted moment assumption is needed.

### Every resonant frequency cancels

Testing the distributional equation in time and transforming in space gives

$$
\widehat F_n(\xi) = [n\omega-(|\xi|^2-k^2)^2]\widehat u_n(\xi)
$$

almost everywhere, since both sides are locally integrable. The left side is continuous. It vanishes at **every** zero of the bracket. Indeed, otherwise its norm exceeds some $a>0$ on small balls centered at that zero. The bracket has magnitude at most $Cr$ there by differentiability, so integration over a ball of radius $r$ yields

$$
\pi a^2 \le C^2 \int_{B_r}|\widehat u_n|^2.
$$

The right side tends to zero. The Lean theorem `ReyesMath.GC05.resonance` proves this modal implication from continuity, square integrability and the almost-everywhere identity. The derivation of these hypotheses from the PDE is analytical.

Negative indices have no resonances. At zero index the squared radius is $k^2$, a double root in that variable. For positive indices the squared radii are $k^2\pm\sqrt{n\omega}$, retaining both nonnegative values. Radius zero is included, even when $k=0$ and the symbol has a quartic zero. Mere pointwise cancellation need not give an $L^2$ quotient.

### Finite temporal support forces a standing wave

Here is a direct analytical argument for this fourth-order equation. Take a nonzero solution with finite temporal support $S$. First each temporal coefficient is spatially real analytic. To see this put

$$
A_N(t)=\sum_{n\in S}\int e^{t\min(|\xi|,N)} |\widehat u_n(\xi)|\,d\xi,
\qquad A=A_N(0).
$$

We have $0<A<\infty$ by Cauchy-Schwarz with the $H^2$ weight in two dimensions. The weights are submultiplicative by the triangle inequality and unchanged by reflection. Expanding the finite temporal products, applying convolution and summing over output indices bounds the analogous weighted norm of $F$ by $C(A_N^3+A_N^5)$, with a constant independent of $N,t$. For any $\epsilon>0$ choose $R>0$ so that the inverse bracket is bounded by $\epsilon$ beyond $R$ for all $n\in S$. Splitting the spatial integral gives

$$
A_N(t)\le e^{tR} A + \epsilon C(A_N(t)^3+A_N(t)^5).
$$

Choose $\epsilon$ so the last term at $2A$ is less than $A/2$, then $t_0>0$ with $e^{t_0R}<3/2$. Continuity precludes a first crossing of $2A$ on $[0,t_0]$. Monotone convergence in $N$ gives exponential Fourier integrability, hence analytic representatives by Fourier inversion in a complex strip.

If $b=\max S>a=\min S$, the coefficient at $3b-2a$ is outside the linear support and above the cubic maximum $2b-a$. Only the quintic term $\gamma u_b^3\overline{u_a}^2$ contributes. It must vanish identically. On the nonempty open set where $u_b$ is nonzero this forces $u_a=0$, contradicting analytic continuation. Thus $S$ is a singleton. This excludes all finite-harmonic genuine breathers, including the zero-frequency edge case. It does not assume that time periodicity implies finite support.

The finite-support argument is analytical only. Compare [Comech, compact temporal spectra](https://doi.org/10.1137/21M1411330) and [On the nonexistence of NLS breathers](https://www.sciencedirect.com/science/article/pii/S0167278925000594). No priority claim is made. Infinite temporal support has no pair of extreme indices in general. Neither the cancellation conditions nor this argument settle existence or classification in that case.

## GC18. Multiplicity without excluding vortices

Use the original energy and the phase-translation equivalence $v(x)=c u(x+y)$, $|c|=1$. Rotations, reflections and conjugation are not included in this equivalence. Suppose there is only one such class at a positive mass. Take its continuous representative vanishing at infinity. Rotation through $\pi$ gives $u(-x)=c u(x+y)$. Hence $f(x)=u(x+y/2)$ has even modulus.

The modulus of a nonzero continuous function vanishing at infinity has no nonzero period. For example, translating a point of nonzero modulus by integer multiples of a nonzero period contradicts decay. For every rotation $R$ we have $f(Rx)=a f(x+t)$ by the one-class hypothesis. Comparing moduli at opposite points gives $|f(x+t)|=|f(x-t)|$, hence $2t=0$. Conjugation preserves energy and mass as well, so $\bar f=b f(\cdot+z)$, and comparison of moduli gives $z=0$. Conjugating the rotation relation now gives $\bar a=a$, so $a^2=1$. Every planar rotation is a square of a rotation, hence $f$ is invariant under every rotation.

Consequently whenever a minimizer fails to be radial about any point, there are at least two phase-translation classes. The Lean theorem `ReyesMath.GC18.strong_shell_two` applies `strong_shell` and attainment to give this conclusion at every positive mass in the strong-shell regime. Even if a vortex minimizes, a single class cannot account for it. This does not exclude vortices, distinguish classes modulo reflection, determine symmetry for moderate shell strength at larger masses or settle the zero-shell case. The existing small-mass theorem already rules out a radial phase extending down to zero for nonzero $k$.

Compare [symmetry breaking via Fourier extension](https://doi.org/10.1007/s11854-023-0311-2) and [block-radial symmetry breaking](https://arxiv.org/abs/2306.03720). The orbit argument is an implication for this energy and equivalence, not a new general bifurcation classification.
