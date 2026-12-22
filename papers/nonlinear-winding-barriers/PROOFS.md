# Proof supplement and independent checks

[The manuscript](main.pdf) contains the proofs of Theorems 1–3, Proposition 4 and Theorems 5–7. This supplement gives additional derivations and the precise connections to the formal reductions. All Fourier averages use normalized Haar measure. Energy and mass themselves use unnormalized measure.

## 1. Balance law without a comparison theorem

Set $T=b\|(\Delta+k_0^2)A\|_2^2$ and $P=\int |A|^4$. Differentiating $\int A\bar A$ gives the factor two. Integrating the self-adjoint square gives $T$. The derivative of $\beta |A|^4/2$ in a real direction $h$ is $2\beta |A|^2\Re(\bar A h)$. Thus the real gradient is $-2A_t$. In particular

$$
2\delta M-2\beta M^2/V-M'
=2(T-\mu_c M)+2\beta\int(|A|^2-M/V)^2.
$$

Both losses vanish exactly for zero or a single minimizing wave, by the extreme Fourier difference argument in Theorem 1. On an interval of positive mass put $Y=e^{2\delta t}/M$. Then $Y'\ge 2\beta e^{2\delta t}/V$. Integrating gives the displayed envelope of Theorem 1, including negative detuning. If the solution ever reaches zero, uniqueness keeps it there. Equality at a later positive time requires zero total loss up to that time. A pure wave has fixed phase and scalar modulus satisfying $\dot r=\delta r-\beta r^3$.

For low-dimensional decay one can strengthen mass convergence. A uniform $H^2$ bound and $L^2$ decay give uniform decay by interpolation with $d/2<s<2$. On $[t-1,t]$ the semigroup gains two derivatives on $L^2$ at integrable cost. The cubic has $L^2$ norm bounded by $\|A\|_\infty^2\|A\|_2$. Consequently for $t\ge1$ the $H^2$ norm is bounded by a constant times the supremum of the mass square root on that interval. This gives $O(e^{\delta t})$ for $\delta<0$ and $O(t^{-1/2})$ at criticality. Pure minimizing waves show sharpness in norm.

## 2. Coercivity, compactness and a usable margin

For any sign of $\mu$,

$$
E\ge T +\tfrac{\beta}{4}\|A\|_4^4 - V(\max(\mu,0))^2/\beta .
$$

This follows by minimizing the remaining quadratic polynomial in $|A|^2$. The symbol comparison $(1+|j|^2)^2\le C(1+b(|j|^2-k_0^2)^2)$ and the mass bound from $L^4$ give $H^2$ coercivity. The sublevels are weakly compact in $X$ on a fixed torus. The negative mass term passes to the limit by compact $L^2$ convergence. In low dimension sublevels are compact in the uniform topology. For minimizing sequences the spectral tail tends to zero in $H^2$ and the finite projection converges along a subsequence. The defect also forces convergence of fourth norms, hence strong $L^4$ convergence by uniform convexity.

With the notation of Theorem 2 and $f=\mathcal F_\delta(u)\le1/2$, the pointwise estimate before discarding information is

$$
\inf|A|\ \ge\ \rho\left(\sqrt{(1-H\sqrt f)_+}-\sqrt{K\delta f}\right)_+ .
$$

This follows by bounding the trigonometric polynomial $|p|^2-1$ coefficient by coefficient and applying the reverse triangle inequality. Both terms improve as the energy decreases. This gives an explicit GC268 sampling criterion in the regime where this expression is positive. If a coordinate mesh edge has length $\ell$, take any $0<\alpha<2-d/2$ with $\alpha<1$. Let $C$ denote the $H^2$ to $C^{0,\alpha}$ embedding constant. Require $C\|A\|_{H^2}\ell^\alpha<\inf |A|$. The image of each edge is then in a disk avoiding zero, centered at its initial value. Its phase increment is the principal increment. Summing gives the exact degree at every time for which the uniform bounds apply.

To use the Lean compact lemma, consider pairs $(u,t)$ with a point zero, $\mathcal F_\delta(u)\le t\le1/2$. They form a nonempty compact set in $C^0\times\mathbb R$ for $d\le3$ by lower semicontinuity and the compactness just proved. The coordinate $t$ is continuous and positive there. Its minimum bounds all nodal costs, including those above $1/2$. This avoids claiming uniform-topology continuity of a fourth-order energy.

## 3. Exact leading point constant for any shell

For a shell polynomial $p$ with $p(0)=0$ and $|p|_2=1$, minimize $W(rp)$ over $r\ge0$. The minimum is $(1-|p|_4^{-4})/2$ at $r^2=|p|_4^{-4}$. Therefore when the shell has at least two modes the limit of $\mathcal B$ is

$$
\frac12\left(1-\frac{1}{\min\{\langle|p|^4\rangle:p(0)=0,\ \langle |p|^2\rangle=1,\ p\in\operatorname{ran}P\}}\right).
$$

The denominator exceeds one by compactness and rigidity. For a pair it is $3/2$. For a singleton the only admissible shell field is zero and the leading cost is $1/2$. In the singleton case there is also exact equality $\mathcal B=1/2$ for $0<\delta\le1/(K+1/g)$ in low dimension. Indeed at a zero the squared shell amplitude is bounded by $K\mathcal Q(h)$ and $|h|_2^2\le\mathcal Q(h)/g$. Drop the nonnegative quartic from $W(u)=1/2-|u|_2^2+|u|_4^4/2$ and use the zero field for the converse.

## 4. Why the small-parameter equality is stronger than its asymptotic series

Both costs tending to $1/6$ would allow a gap smaller than every power of $\delta$. The decisive estimate in Theorem 5 is instead a comparison at fixed $\delta$. A zero of a competitor with nearly equal shell moduli $a,c$ requires a deviation from the tail minimizer of sup norm at least $|a-c|/4$. Tail convexity charges $(1/\delta-1/g)(a-c)^2/(16K)$. The best possible reduction in the smooth, symmetric effective energy is at most $C(a-c)^2$. The first coefficient dominates for sufficiently small $\delta$. This proves exact equality, without an estimate of the largest permitted $\delta$.

When $d\ge4$, the tail equation is still solved in a high Sobolev space. Its optimality extends to every competing tail in $X$ by the tangent inequality. The resulting path proof does not evaluate an arbitrary $X$ field at a point.

## 5. Integer certificate for strict separation

For the short witness in Section 7, set $B_0=10^{20}$ and $r=i+13j+65k$. Encode the real Fourier numerators as $P_\pm=\sum c_{ijk} B_0^{81\pm r}$. The exponents are nonnegative. The central coefficient of $(P_+P_- - 10^8 B_0^{162})^2$ as a base polynomial is at exponent 324. A zero encoded displacement satisfies $i+13j+65k=0$ with $|i|\le12$ and $|j|,|k|\le4$. Reduction modulo 13 forces $i=0$, then $j+5k=0$ forces $j=k=0$. Thus precisely the zero frequency contributes. Symmetry of the autocorrelation identifies that coefficient with the sum of squares of the potential numerators.

The sum of absolute polynomial coefficients is bounded by $( (\sum|c|)^2+10^8)^2<B_0/2$. After division by $B_0^{324}$, lower terms contribute less than $1/2$ in absolute value. Rounding to the nearest integer and reducing modulo $B_0$ isolates the central nonnegative coefficient. Lean checks the integer identities. Python independently expands the convolution without packing. The larger 729-term witness uses ordinary exact integer convolution and rational division.

The crossing proof uses no numerical minimization. A path crosses equal resonant moduli by continuity. At this crossing the only forced off-shell coefficients are at $\pm3q$. Their effective lower quadratic weight is $64-1=63$. The polynomial lower bound of Theorem 6 is therefore valid even for an infinite Fourier tail.

## 6. A slice argument for zero-free endpoints in high dimension

Choose lattice coordinates of period $2\pi$. For $H\sqrt f<1/2$ the projected modulus is above $1/\sqrt2$. For generator $j$, let $v_j$ be its physical tangent per coordinate radian. The mean over transverse slices of the normalized $H^1$ slice norm squared of $h$ is at most $(1+|v_j|^2)J\delta f$. For a continuous endpoint, almost every Sobolev slice agrees with its continuous representative. Choose one slice no worse than the mean. Its sup norm is bounded by the square root of the preceding expression times $(\sum_{n\in\mathbb Z}(1+n^2)^{-1})^{1/2}$. If this is less than $1/\sqrt2$ the straight-line homotopy on that loop preserves degree. Use a different slice for each generator if needed. The projected path is continuous in a finite-dimensional space and stays nonzero. Parallel loops at each zero-free endpoint have the same degree, proving the claim for every generator. This does not assign a degree to a field at a time when it has zeros.
