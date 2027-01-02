# GC01–GC65: what is proved, and where

This document matches each original statement in [FORMAL_PROBLEMS.md](../reyes-problem-repository/FORMAL_PROBLEMS.md) with the Lean theorems that bear on it. It does not change the problem statements, the registry or the completion records. The repository's acceptance rule needs an identifiable independent reviewer for each correspondence, and none has signed off yet; "answered" below means that the author of this document found a kernel-checked theorem for every clause of the original statement.

Terms used:

- **Answered**: every clause of the original statement is proved or refuted in Lean.
- **Partial**: a nontrivial part of the statement is settled; the rest is listed.
- **Open**: no clause is settled here.

Every theorem named below builds under Lean 4.23.0 with Mathlib v4.23.0 and depends only on `propext`, `Classical.choice` and `Quot.sound`. Reproduce with

```text
cd lean
lake build
lake env lean scripts_audit/ProblemCapstoneAudit.lean > audit.txt
python scripts_audit/check_problem_capstones.py audit.txt
```

## 1. Answered problems

The energy of GC06 is $E(u)=\int_{\mathbb R^2}|(\Delta+k^2)u|^2-\frac\beta2|u|^4+\frac\gamma3|u|^6$ on $H^2(\mathbb R^2)$, with $I(m)$ its infimum at mass $m=\|u\|_2^2$. All results about it hold for every $\beta,\gamma>0$ and every real $k$ unless stated otherwise.

### GC16, strict binding

*Asked:* all masses $m>0$ with $I(m)<I(a)+I(m-a)$ for every $0<a<m$.

*Answer:* every $m>0$. `ReyesMath.GC06Classification.strict_binding_masses` states that the set of such masses is $(0,\infty)$.

*Proof idea:* if equality held for one split, both pieces would have minimizers with the same multiplier. That multiplier is negative, so the two profiles decay exponentially, and the decay comes with an explicit oscillating tail. Placing the profiles far apart with a suitable relative phase, and using a second-variation argument when the leading interaction vanishes, lowers the energy below $I(a)+I(m-a)$.

### GC06, self-confinement

*Asked:* which $(k,\beta,\gamma,m)$ admit an attained infimum, and a characterization of loss of compactness.

*Answer:* all of them (`GC06Classification.attained_masses`). Modulo translations nothing is ever lost (`minimizing_precompact`). Without translations, a minimizing sequence has no convergent subsequence exactly when its mass leaves every ball (`no_convergent_subsequence_iff`), and such sequences exist at every mass (`escaping_minimizing_sequence`).

### GC19, critical compactness failures

*Answer:* the set of masses at which every minimizing sequence is precompact modulo translations is $(0,\infty)$ (`GC06Classification.compact_masses`). There are no failures, so there is no dichotomizing sequence to construct.

### GC49, checked counterexample or compactness theorem

*Answer:* the counterexample does not exist. `GC06Classification.minimizing_precompact` is the compactness theorem, for all $\beta,\gamma,m>0$ and real $k$.

### GC53, universal thresholds

*Answer:* for $k,\beta,\gamma,m>0$ the sets in (i) and (ii) are the whole parameter space and the set in (iii) is empty (`GC06Classification.parameter_classification`). `Imin_normal_form` is the dimensionless reduction to $\beta=\gamma=1$. Two tuples with different outcomes cannot exist (`outcomes_constant`), so the separation by a threshold is vacuous. Orbital stability in (ii) is stability of the whole minimizer set, as the question asks.

### GC37, discrete masses or frequencies

*Answer:* not discrete. The masses of minimizers fill $(0,\infty)$ (`GC37.minimizer_masses`). Every minimizer gives a standing wave (`standing_wave`) with negative multiplier (`multiplier_neg_all`), and the frequencies form an infinite set that accumulates at $0$, which is not one of them (`frequencies_infinite`, `frequencies_accumulate`). The set is uncountable and not discrete (`frequencies_not_discrete`).

### GC17, uniqueness of minimizers

*Answer:* uniqueness up to phase and translation fails. For every $\beta,\gamma>0$ and $k\ne0$ there is $m_0>0$ such that at **every** mass $0<m<m_0$ there are two minimizers that are not related by a phase and a translation (`GC17.two_inequivalent_minimizers`, `uniqueness_fails`). They are rotations of a nonradial minimizer.

### GC46, verified evolution

*Answer:* `GC46.verified_evolution` is one theorem containing global existence and uniqueness in $H^2(\mathbb R^2)$, conservation of mass and energy, and continuous dependence uniformly on compact time intervals, for $\gamma>0$ and all real $\beta,k$.

### GC13, interband transfer

*Answer:* refuted. For every pair of disjoint finite sets $A,B$ of modes with $B\neq\emptyset$ on $\mathbb T^2$ and $\gamma\ne0$, no function $F$ with $F(T,M,0)=0$ bounds the energy in $B$ (`GC13.no_universal_bound_T2`). `no_universal_bound` is the same statement on $\mathbb T^d$.

### GC14, spectral concentration versus localization

*Answer:* the only such function is $0$ (`GC14.annulus_classification`, for $d\ge1$; `eq_zero_of_bounded_spectrum` covers any bounded spectral set). "Exponentially localized" means $e^{a|x|}u\in L^2$ for some $a>0$.

### GC15, finite-mode invariant subspaces

*Answer:* a span of finitely many Fourier modes is invariant exactly when it contains at most one mode (`FourierLeakage.classification`, for $\gamma\neq0$). This theorem was in the repository before.

### GC38, winding

*Answer:* the winding along each fundamental cycle is conserved as long as the solution does not vanish (`GC38.winding_conserved`), and it does change at zeros: for all $\kappa,\beta,\gamma$ and each cycle there is a classical solution whose winding is nonzero at time $0$ and zero at a later time, with a zero in between (`winding_changes`).

### GC26, local versus global identifiability

*Answer, first question:* for the fixed clipped spectral model and every open $\Theta\subset\mathbb R^{31}$ the set of points of local injectivity is empty (`GC26.gc26_model`).

*Answer, second question:* no. For every nonempty open $\Theta$ and $N\ge31$ there is an analytic map with injective Jacobian at every point, locally injective everywhere, and not injective on $\Theta$ (`GC26.gc26_rank`).

*Scope note:* the original statement fixes neither $\Theta$ nor $N$. The first theorem is for all open $\Theta$. Sets that are not open are covered only on the historical rectangle (`V18Forward.historical_complete_classification`, earlier work). The clipped model is not analytic where the clipping switches; both facts are recorded in the [earlier audit](GC26_CORRESPONDENCE_AUDIT_2026-11-24.md).

### GC27, minimal observations

*Answer:* $N=31$ (`GC27.gc27_minimal`). The eleven model outputs never suffice, no $30$ coordinates of the admissible class `GenC1` suffice, and an explicit choice of eleven outputs plus twenty parameters works. `GenC1` is the class of functions that are $C^1$ on some nonempty open part of every nonempty open set of parameters; it contains the clipped outputs.

*Scope note:* without a regularity class the question is trivial, because there are injective maps $\mathbb R^{31}\to\mathbb R$ that are not continuous. The class has to be read off the word "observation coordinates", and a reviewer should confirm this reading. Invariance of domain would give the same bound for continuous coordinates; that version is not formalized.

### GC08, admissible curvature closures

*Answer:* the admissible operators are exactly $C(u)=K_\varepsilon(u)+F(j^2u)$, where $F$ is a smooth phase- and rotation-invariant function of the 2-jet that vanishes on plane-wave jets (`GC08.Classification.classification`); `vanish_iff` gives the equations of that locus. The closure is therefore not unique (`not_unique`, `family_injective`: one closure for every function of $|u|^2$). It becomes unique under two further conditions, the response to a variable phase and vanishing on real fields (`unique_of_phase_response`), and neither condition can be dropped (`phase_response_irredundant`, `real_normalization_irredundant`).

### GC21, ghost-free higher-derivative dynamics

*Answer:* none. If $\partial^2L/\partial\phi_{tt}^2\not\equiv0$, the canonical energy is unbounded below on smooth fields that vanish outside a compact set of positions; if the energy is bounded below, the Euler–Lagrange equation contains no fourth time derivative (`GC21.gc21`, for all smooth $L$; `gc21_polynomial` for degree $\le4$).

*Not in Lean:* that the energy used is the Noether energy conserved on solutions. This is the standard computation and is done by hand.

### GC23, finite-wavenumber selection

*Answer:* order $4$ for a single-valued dispersion relation (`GC23.minimal_order`), and order $2$ if one allows one of the two branches $\pm$ of a theory with mixed time–space terms (`minimal_order_branch`). Order $1$ never works (`order_one`).

### GC24, Dirac analysis

*Answer:* with an auxiliary field there are no constraints, because the Legendre map is a bijection (`GC24.legendre_bijective`). With a velocity variable and a multiplier, the primary constraints are exactly $p_\phi=\lambda$ and $p_\lambda=0$ (`primary_constraints`); they are second class with bracket $-1$ (`bracket_constraints`), and conserving them fixes both multipliers, so nothing secondary arises (`multipliers_unique`). In both formulations the reduced Hamiltonian is unbounded below for **every** function $V$ (`hamiltonian₁_unbounded`, `hamiltonian₂_unbounded`).

### GC25, parent theories

*Answer:* it depends on the state around which the scalar propagates, and both cases are settled.

- Around a Lorentz-invariant state it is impossible. In any finite theory with a Lorentz-covariant local kernel the invariant masses $\omega^2-q^2$ of the modes form a finite set (`GC25.masses_finite`), so $\omega^2=m^2+cq^2+\lambda q^4$ on infinitely many $q$ forces $\lambda=0$ and $c=1$ (`no_quartic`).
- A Lorentz-invariant Lagrangian with a boost-breaking solution can do it exactly and for all $q$. `parent` is a three-field first-derivative Lagrangian invariant under all Lorentz transformations (`parent_lorentz`); around $\theta=t$ its modes are exactly $\omega^2=q^2$ and $\omega^2=m^2+cq^2+s^2q^4$ (`parent_modes`), with nonnegative energy whenever the relation is nonnegative (`parent_energy`). `unstable_of_negative` shows that nonnegativity is needed.

*Scope note:* the original statement does not say which state is meant. Both halves are in `GC25.gc25`.

### GC29, noise-stable reconstruction

*Answer:* it depends on the prescribed compact set, and every outcome occurs. For each $\alpha\in(0,1]$ there is a compact set on which $F$ is injective and the estimate holds with exactly this optimal $\alpha$; there is also a compact set on which $F$ is injective and no estimate holds for any $\alpha>0$ (`GC29.gc29`).

*Scope note:* the original statement does not prescribe the set. The theorem shows that compactness and injectivity alone do not determine $\alpha$.

### GC30, partial-data spectral uniqueness

*Answer:* eigenvalues do not determine $V$. On the unit ball of $\mathbb R^{d+1}$, for every $k$ and for clamped as well as Navier boundary conditions, two different smooth real potentials have the same eigenvalues with the same multiplicities. Corresponding eigenfunctions also have equal Cauchy data on the equator of the boundary sphere (`GC30.gc30`).

*Scope note:* the counterexample is a reflection, and the equator is a boundary subset with empty interior. If eigenfunction data are measured on an open piece of the boundary, the question is a different one and is not addressed here.

### GC48, spectral semigroups

*Answer:* `GC48.gc48` contains, for $L=\mu-(1+\Delta)^2$ on $L^2(\mathbb R^2)$: the exact Fourier multiplier and the maximal domain, $\sigma(L)=(-\infty,\mu]$, the resolvent norm $\|(z-L)^{-1}\|=1/\mathrm{dist}(z,\sigma(L))$, the strongly continuous semigroup with $\|e^{tL}\|=e^{\mu t}$, the identification of its generator with $L$ on the full domain, and the spectral mapping $\sigma(e^{tL})=\{0\}\cup e^{t\sigma(L)}$ for $t>0$.

### GC47, concentration compactness

*Answer:* `GC47.gc47` is the theorem for every sequence bounded in $H^2(\mathbb R^2)$. A subsequence has masses converging to some $m\ge0$, and one of three alternatives holds:

- **vanishing:** the mass in balls of any fixed radius tends to $0$ uniformly in the centre, and $\|u_n\|_4,\|u_n\|_6\to0$;
- **compactness modulo translation:** suitable translates converge strongly in $L^2$ and weakly in $H^2$ to some $U$ with $\|U\|_2^2=m>0$, and the sequence is tight;
- **dichotomy:** for some $0<a<m$, translates split in $L^2$ into $v_n+z_n$ with $v_n$ supported in $B(0,r_n)$, $z_n$ vanishing on $B(0,2r_n)$, $r_n\to\infty$, masses tending to $a$ and $m-a$, and $\|\Delta v_n\|_2^2+\|\Delta z_n\|_2^2\le\|\Delta u_n\|_2^2+o(1)$.

### GC12, persistence of a Floquet gap

*Asked:* when a spectral gap in a fixed Floquet fiber persists under all sufficiently small periodic perturbations of $u_*$.

*Answer:* always. `GC12.gc12` covers every lattice in $\mathbb R^d$, every Bloch momentum and every continuous periodic $u_*$ (stationarity is not needed). If $(\alpha,\beta)$ misses the spectrum of the fiber at $u_*$, then $(\alpha+\delta,\beta-\delta)$ misses the spectrum at $v$ as soon as the two potentials differ by at most $\delta$ in the sup norm. Explicitly, for $\|u_*\|_\infty,\|v\|_\infty\le M$ a nonempty gap remains inside $(\alpha,\beta)$ if $(6M+20M^3)\|v-u_*\|_\infty<(\beta-\alpha)/2$. `bloch_wave` checks that the fiber operator is the one the differential operator induces on Bloch waves. Perturbations keep the period lattice; a change of lattice changes the fiber itself and is not covered.

### GC41, decidability of PDE stability

*Asked:* fix a computable encoding of rational-coefficient semilinear polynomial equations on $\mathbb T^d$; decide whether an algorithm determines orbital stability of a specified stationary solution in $H^s$.

*Answer:* no algorithm exists. `GC41.gc41` states that there is $d_0$ such that, for every dimension $d\ge d_0$ and every real $s>d/2$, the set of codes whose stationary solution $0$ is orbitally stable in $H^s(\mathbb T^d)$ is not computable, and is not even recursively enumerable. Inputs are exact finite codes, not approximations.

- *Encoding* (`GC41.PDE`): a finite list of linear terms $a\,\partial^e$ and a finite list of nonlinear terms $b\,u^p\bar u^q$, with rational $a,b$ given as $(x-y)/(z+1)$, $x,y,z\in\mathbb N$.
- *Solutions* (`GC41.IsSol`): continuous curves in $H^s$ on $[0,\infty)$ for which every Fourier coefficient satisfies the equation.
- *Stability* (`GC41.OrbStable`): every datum close to the translation orbit has a global solution, and every such solution stays close to the orbit.

*Proof idea:* every recursively enumerable set of naturals is $\{c:\exists t\in\mathbb N^m,\ P(c,t)=0\}$ for one integer polynomial $P$ (`MRDP.mrdp`; Mathlib contains only the exponentiation part of this theorem). On $\mathbb T^d$, $d\ge4m$, take
$$\partial_tu=\tfrac12u-P(c,-\Delta_1,\dots,-\Delta_m)^2u-|u|^2u ,$$
where $\Delta_i$ is the Laplacian in the $i$-th block of four variables. The symbol is $\frac12-P(c,|n_1|^2,\dots,|n_m|^2)^2$. By the four-square theorem it equals $\frac12$ at some frequency if the Diophantine equation is solvable, and it is at most $-\frac12$ everywhere otherwise. `GC41.stable_iff` proves that $0$ is stable in $H^s$ exactly in the second case, including global existence for small data and the bound for all solutions.

*Scope note:* the threshold $d_0$ is not computed, and the order of the equation is $4\deg P$. The theorem covers every class that contains this family. It says nothing about dimensions below $d_0$ or restricted classes such as second-order equations.

### GC10, dimension and mass

*Asked:* for which $d$ and $m>0$ the energy $E_d(u)=\int_{\mathbb R^d}|\Delta u|^2+|u|^2-|u|^4+|u|^6$ has a nonzero finite-energy minimizer on $\{\|u\|_2^2=m\}$.

*Answer:* `GC10.gc10` proves, for every $d\ge1$, that there is a threshold $m_c(d)\ge0$ with

| Dimension | Threshold | A minimizer exists exactly when |
|:--|:--|:--|
| $d\le3$ | $m_c=0$ | $m>0$ |
| $d=4$ | $m_c>0$ | $m>m_c$ |
| $d\ge5$ | $m_c>0$ | $m\ge m_c$ |

The threshold is characterized in the same theorem: it is the largest mass up to which $\int|u|^4\le\int|\Delta u|^2+\int|u|^6$. Finite energy means $u\in H^2\cap L^6$, which is a genuine restriction for $d>6$. The proof does not use Sobolev embeddings. A frequency-splitting estimate (`GC10.layer`) and low-frequency pairings (`GC10.nonvanishing`) work in every dimension at once, and `GC10.compactness` is the resulting compactness theorem.

### GC55, scaling universality

*Asked:* for a family of focusing–defocusing energies with a nontrivial critical mass, whether an order parameter obeys a power law at the threshold with a common exponent, and which parameter changes alter it.

*Answer:* take $E_{\beta,\gamma,s}(u)=\int_{\mathbb R^4}|\Delta u|^2-\beta|u|^4+\gamma|u|^s$ with $\beta,\gamma>0$, $s>4$ real, and the binding gap $-I_{\beta,\gamma,s}(m)$ as order parameter. `GC55.gc55` proves, with one absolute constant $\mu>0$:

- the critical mass is $m_c=\mu/\beta$: the gap is $0$ for $m\le m_c$ and positive for $m>m_c$;
- as $m\downarrow m_c$, $-I_{\beta,\gamma,s}(m)\,(m-m_c)^{-\nu}\to\kappa_s(\beta/\gamma)^{2/(s-4)}\beta^{\nu}$ with $\kappa_s>0$ and $\nu=\frac{s-2}{s-4}$, and no other exponent has a positive finite limit;
- $I_{\beta,\gamma,s}(m)=(\beta/\gamma)^{2/(s-4)}I_{1,1,s}(\beta m)$ for every $m$, so the law is uniform for $(\beta,\gamma)$ in compact sets.

So $\nu$ is universal in $(\beta,\gamma)$, and `GC55.exponent_injective` shows that every change of $s$ changes it: for $s=6$ it is $2$, and it decreases to $1$ as $s\to\infty$. A parameter set on which $s$ varies is a counterexample to universality.

*Scope note:* the order parameter is the binding gap. Widths and amplitudes of individual minimizers are not treated. The proof uses the existence of an optimizer for $\int|u|^4\le m_*^{-1}\int|u|^2\int|\Delta u|^2$ on $\mathbb R^4$ (`GC55.exists_optimizer`), which is also proved.

### GC22, which constant-coefficient equations are well posed

*Asked:* for $P(\partial_t,\nabla)u=0$ of temporal and spatial order at most 4, an algebraic necessary and sufficient condition on the symbol for Hadamard well-posedness in a specified Sobolev space.

*Answer:* write the equation as $\sum_{j=0}^{m}P_j(\nabla)\partial_t^ju=0$ with arbitrary complex polynomials $P_j$, $P_m\ne0$, and solve it weakly in $L^2(\mathbb R^d)$ with Cauchy data $\partial_t^ju(0)$, $j<m$, in some $H^{2k}$. `GC22.gc22` proves that existence, uniqueness and the bound $\|\partial_t^ju(t)\|_{L^2}\le Ce^{\omega t}\sum_i\|\partial_t^iu(0)\|_{H^{2k}}$ on $[0,\infty)$ hold if and only if

1. there is $\omega$ with $\operatorname{Re}\tau\le\omega$ for every $\xi$ with $P_m(i\xi)\ne0$ and every root $\tau$ of $\sum_jP_j(i\xi)\tau^j=0$;
2. there are $C,k$ with $|P_j(i\xi)|\le C(1+|\xi|^2)^k\big(|P_m(i\xi)|+|P_{m-1}(i\xi)|\big)$ for all $\xi$ and all $j\le m-2$.

There is no restriction on the temporal order, the spatial order or the dimension, so order at most 4 is a special case. Three further theorems complete the picture:

- `GC22.gc22_on`: on a bounded interval $[0,T]$ the same holds with $\operatorname{Re}\tau\le C(1+\log(1+|\xi|^2))$ in condition 1;
- `GC22.gc22_petrowsky`: if $P_m=1$, condition 2 is automatic and condition 1 alone decides, which is the classical Petrowsky criterion;
- `GC22.gc22_degenerate`: condition 2 cannot be dropped. All characteristic roots of $\partial_x^4\partial_t^2u+u=0$ are purely imaginary, and the problem is ill posed in every $H^{2k}$ and on every time interval.

*Scope note:* both conditions are first-order statements about the coefficients over the reals once the power $(1+|\xi|^2)^k$ is replaced by a bound on each ball, which is equivalent for polynomials because semialgebraic functions of one variable grow at most polynomially. By Tarski–Seidenberg they then reduce to polynomial equalities and inequalities in the coefficients. That remark is classical and is not part of the Lean proof.

### GC09, winding as protection

*Asked:* whether winding of $u/|u|$ on loops can enforce a lower bound on a chosen coercive energy and preclude decay.

*Answer:* the bound yes, protection from decay no. The chosen energy is $\mathcal E(u)=\int_{\mathbb R^3}|\Delta u|^2+|u-A|^2$ with $|A|=a$ the far-field value. `GC09.gc09` proves:

- if a continuous $u$ winds along any loop, then $\mathcal E(u)\ge c\,a^2$ with an absolute constant $c>0$, because winding forces a zero and $H^2(\mathbb R^3)\subset L^\infty$;
- there is a smooth solution of $\partial_tu=i\Delta u$ with $\mathcal E$ finite and conserved and modulus $a$ at infinity that winds at time $0$, yet converges to the constant state uniformly in space; from some time on it winds along no loop;
- for the first-order Ginzburg–Landau energy $\frac12\int|\nabla u|^2+\frac14\int(a^2-|u|^2)^2$ there is no positive lower bound at all: winding configurations have arbitrarily small energy.

*Scope note:* the original statement leaves the energy and the evolution to be chosen. The second item shows that the energy bound alone never implies persistence; it does not say that every other evolution disperses defects.

## 2. Partial results

| Problem | Settled | Remaining |
|:--|:--|:--|
| GC01 | The set of minimizers is stable at every mass, for all $\beta,\gamma>0$ and real $k$ (`GC16AllMass.set_stability_all`). Earlier work gives stability of isolated minimizer orbits and nonminimizing vortex states. | Necessary and sufficient conditions for all standing waves, including excited states |
| GC03 | For all $d$, $p$ and real $1<r<s$: every $H^p$ datum has a global solution bounded in $H^p$ with nonlinearity bounded in some $L^q_{loc}$, $q>1$, if and only if $(d-2p)(s-1)\le4p$; otherwise a comeagre set of data has no such solution on any interval (`GC03.full_classification`). For $p=1$ or $(d-2p)s<2d$ the condition on the nonlinearity is not needed (`GC03.classification_bounded`). Single finite-energy data for which every weak energy solution loses regularity at once (`GC03.single_datum_loss`). See the [audit](GC03_AUDIT_2027-01-02.md) | Formation of a singularity at a positive time in the energy-supercritical range; $p\ge2$, $(d-2p)s\ge2d$ without the condition on the nonlinearity; strong well-posedness at the energy-critical line for $p\ge2$ |
| GC18 | No transition occurs when $k^4\gamma\ge\kappa_0\beta^2$: with an absolute constant $\kappa_0$, no minimizer of any mass is radial about any point (`GC18.strong_shell`). For every $k\ne0$, minimizers of small mass are never radial (`GC17.not_radial`), so no mass separates a radial phase below from a nonradial phase above (`no_radial_phase_below`) | Moderate $k\ne0$ at larger masses, the case $k=0$, vortices $e^{in\theta}f(r)$ with $n\ne0$, and any bifurcation |
| GC28 | Two inequivalent fields and an infinite-dimensional zero fiber, [by hand](GC28_ZERO_FIBER_ANALYTIC_CERTIFICATE_2026-11-04.md) | Classification of all pairs and generic fibers |

## 3. Table

| Problem | Title | State | Main theorem (`ReyesMath.`) |
|:--|:--|:--|:--|
| GC01 | Universal orbital stability | Partial | see section 2 |
| GC02 | Long-time asymptotic stability | Open | — |
| GC03 | Global existence versus blow-up | Partial | see section 2 |
| GC04 | Stable multi-wave interactions | Open | — |
| GC05 | Breather existence and classification | Open | — |
| GC06 | Self-confinement criteria | Answered | `GC06Classification.attained_masses` |
| GC07 | Curvature-induced localization | Open | — |
| GC08 | Admissible curvature closures | Answered | `GC08.Classification.classification` |
| GC09 | Topological confinement protection | Answered | `GC09.gc09` |
| GC10 | Dimensional localized-energy classification | Answered | `GC10.gc10` |
| GC11 | Nonlinear finite-wavelength selection | Open | — |
| GC12 | Nonlinear spectral-gap persistence | Answered | `GC12.gc12` |
| GC13 | Interband nonlinear energy transfer | Answered | `GC13.no_universal_bound_T2` |
| GC14 | Spectral concentration versus localization | Answered | `GC14.annulus_classification` |
| GC15 | Finite-mode invariant manifolds | Answered | `FourierLeakage.classification` |
| GC16 | Strict binding across masses | Answered | `GC06Classification.strict_binding_masses` |
| GC17 | Constrained-minimizer uniqueness | Answered | `GC17.two_inequivalent_minimizers` |
| GC18 | Symmetry-breaking thresholds | Partial | see section 2 |
| GC19 | Critical compactness failures | Answered | `GC06Classification.compact_masses` |
| GC20 | Metastable energy landscapes | Open | — |
| GC21 | Ghost-free higher-derivative dynamics | Answered | `GC21.gc21_polynomial` |
| GC22 | UV well-posedness classification | Answered | `GC22.gc22` |
| GC23 | Physically stable wavelength selection | Answered | `GC23.minimal_order` |
| GC24 | Hamiltonian constraint classification | Answered | `GC24.hamiltonian₁_unbounded` |
| GC25 | Consistent parent theories | Answered | `GC25.gc25` |
| GC26 | Local versus global identifiability | Answered | `GC26.gc26_model` |
| GC27 | Minimal parameter-recovery observations | Answered | `GC27.gc27_minimal` |
| GC28 | Curvature-map noninjectivity | Partial | see section 2 |
| GC29 | Noise-stable reconstruction | Answered | `GC29.gc29` |
| GC30 | Partial-data spectral uniqueness | Answered | `GC30.gc30` |
| GC31 | Nonlinear Swift–Hohenberg attractors | Open | — |
| GC32 | Coarsening versus wavelength locking | Open | — |
| GC33 | Pattern robustness under disorder | Open | — |
| GC34 | Defect nucleation and annihilation | Open | — |
| GC35 | Infinite-domain pattern selection | Open | — |
| GC36 | Stable knotted wave configurations | Open | — |
| GC37 | Discrete particle-like solutions | Answered | `GC37.minimizer_masses` |
| GC38 | Quantized winding conservation | Answered | `GC38.winding_changes` |
| GC39 | Coherent-state interaction laws | Open | — |
| GC40 | Topology-changing singularities | Open | — |
| GC41 | Decidability of PDE stability | Answered | `GC41.gc41` |
| GC42 | Complexity of certified wave evolution | Open | — |
| GC43 | Discrete-wave computational universality | Open | — |
| GC44 | Sequential-work lower bounds | Open | — |
| GC45 | Precision and noise limits | Open | — |
| GC46 | Verified infinite-dimensional evolution | Answered | `GC46.verified_evolution` |
| GC47 | Formal concentration compactness | Answered | `GC47.gc47` |
| GC48 | Certified spectral semigroups | Answered | `GC48.gc48` |
| GC49 | Checked PDE counterexamples | Answered | `GC06Classification.minimizing_precompact` |
| GC50 | Proof-carrying numerical certificates | Open | — |
| GC51 | Soliton resolution and asymptotic completeness | Open | — |
| GC52 | Rigorous emergence of effective wave equations | Open | — |
| GC53 | Universal confinement and stability thresholds | Answered | `GC06Classification.parameter_classification` |
| GC54 | Nonlinear scattering and threshold resonances | Open | — |
| GC55 | Scaling universality and critical phenomena | Answered | `GC55.gc55` |
| GC56 | Global bifurcation of localized states | Partial | `GC56.global_order`, `countable_exceptional` (see addendum) |
| GC57 | Stability under stochastic forcing | Open | — |
| GC58 | Multicomponent and vector confinement | Open | — |
| GC59 | Nonlinear observability and control | Open | — |
| GC60 | Singular limits and multiscale consistency | Open | — |
| GC61 | Formation and breakdown of coherent structures | Open | — |
| GC62 | Chaotic dynamics and transport barriers | Open | — |
| GC63 | Physical information and energy limits of wave computation | Open | — |
| GC64 | Identifiability of competing physical theories | Open | — |
| GC65 | Verified mathematical model reduction | Open | — |

## Addendum: independently scoped PR #144 and #145 results

The later merged PRs provide partial results, not full answers to the original statements. Their own hosted Lean runs passed at their exact PR heads; the capstone audit cited above predates them.

- GC56 ([PR #144](https://github.com/rickyjreyes/math/pull/144)): `ReyesMath.GC56.global_strict_chord`, `global_order`, `countable_exceptional` and `unique_frequency_multiple_orbits` establish strict concavity of the shifted minimum energy, ordered shifted minimizing frequencies, countability of exceptional masses, and a small-mass distinction between frequency and orbit uniqueness. Global branch continuation, excited states, regularity and connected components remain open.
- GC41 ([PR #145](https://github.com/rickyjreyes/math/pull/145)): `ReyesMath.GC41Transport.stable_iff`, `ambiguous_prefix`, and `no_finite_decision` give an explicit transport-flow stability classification and a finite-observation obstruction for fast rational names. No undecidability result for exact symbolic inputs is asserted there; `ReyesMath.GC41.gc41` proves one (see section 1).

## Addendum: large-mass minimizers (GC134 and GC90)

These two problems are outside GC01–GC65. They concern the minimizers of GC06 with $\beta=\gamma=1$; the registry takes $k=1$, and the theorems hold for every real $k$. All bounds are uniform over the whole set of minimizers of a given mass. Write $A(m)$ for the largest $\|u\|_\infty$ and $r_{9/10}(u)$ for the smallest radius of a disc with nine tenths of the mass.

| Statement | Theorem (`ReyesMath.`) |
|:--|:--|
| Minimizers exist at every mass and $c\sqrt m\le I(m)+\frac3{16}m\le C\sqrt m$ for $m\ge12$ | `GC134.excess_bounds`, `GC16AllMass.minimizer_exists_all` |
| $\frac34-Cm^{-1/4}\le\|u\|_\infty^2\le C$ | `GC134.amplitude` |
| The Lagrange multiplier is $-\frac3{16}+O(m^{-1/4})$ | `GC134.multiplier_asymp` |
| A disc with the fraction $\theta$ of the mass has $r^2\ge\frac{4\theta}{3\pi}m-Cm^{3/4}$ | `GC134.radius_lower` |
| Up to a fraction $\varepsilon$, the mass lies in at most $N(\varepsilon)$ discs of radius $C\sqrt m$ | `GC134.concentration` |
| Every interval $[m/\Lambda,m]$ contains a mass at which every minimizer has $r_{9/10}\le C\sqrt m$ | `GC134.confinement` |
| The same results for $A(m)$, $\inf r_{9/10}$ and $\sup r_{9/10}$ | `GC134.growth` |
| For every $m>0$: $c\sqrt m\le\inf r_{9/10}\le\sup r_{9/10}<\infty$ | `GC134.radii_finite` |

- **GC134** asks for matching growth bounds for $A(m)$ and $R(m)=\inf r_{9/10}$. *Partial:* $A(m)\asymp1$ and $R(m)\ge c\sqrt m$ hold for all large masses. The matching bound $R(m)\le C\sqrt m$ is proved on a set of masses that meets every interval $[m/\Lambda,m]$, not for every large mass. It would follow for every large mass if $(I(m)+\frac3{16}m)/\sqrt m$ had a limit. The exact limits of $A(m)$ and $R(m)/\sqrt m$ are open.
- **GC90** asks whether $0<\inf r_{9/10}\le\sup r_{9/10}<\infty$ and for explicit estimates in $m$. *Partial:* the inequalities hold at every mass, and the lower estimate $c\sqrt m$ has an explicit dependence on $m$ (the constant is not computed). An upper estimate of this kind is proved only on the set of masses above.

## Author-review manuscripts

The [GC manuscript collection](../papers/gc-manuscripts/README.md) records draft expositions of eight results from PR #143 and of later results. It does not change the acceptance status of any problem or assert independent review or publication.

| GC scope | Manuscript | Source | PDF |
|---|---|---|---|
| GC16, GC06, GC37 | Strict binding, attainment and orbital stability at every positive mass | [LaTeX](../papers/gc-manuscripts/all-mass-strict-binding/main.tex) | [Draft PDF](../papers/gc-manuscripts/all-mass-strict-binding/main.pdf) |
| GC03 (partial) | Generic nonexistence below the critical regularity and classification of global solvability | [LaTeX](../papers/gc-manuscripts/supercritical-generic-nonexistence/main.tex) | [Draft PDF](../papers/gc-manuscripts/supercritical-generic-nonexistence/main.pdf) |
| GC10 | Dimension-dependent critical mass and endpoint attainment | [LaTeX](../papers/gc-manuscripts/dimensional-existence-classification/main.tex) | [Draft PDF](../papers/gc-manuscripts/dimensional-existence-classification/main.pdf) |
| GC55 | Exact critical exponents of the binding gap | [LaTeX](../papers/gc-manuscripts/critical-exponents/main.tex) | [Draft PDF](../papers/gc-manuscripts/critical-exponents/main.pdf) |
| GC22 | Sobolev well-posedness with degenerate leading symbols | [LaTeX](../papers/gc-manuscripts/degenerate-symbol-wellposedness/main.tex) | [Draft PDF](../papers/gc-manuscripts/degenerate-symbol-wellposedness/main.pdf) |
| GC17 | Small-mass symmetry breaking and nonuniqueness | [LaTeX](../papers/gc-manuscripts/symmetry-breaking/main.tex) | [Draft PDF](../papers/gc-manuscripts/symmetry-breaking/main.pdf) |
| GC18, GC90, GC134 (partial) | Large-mass growth, concentration and absence of radial minimizers | [LaTeX](../papers/gc-manuscripts/large-mass-minimizers/main.tex) | [Draft PDF](../papers/gc-manuscripts/large-mass-minimizers/main.pdf) |
| GC41 | Undecidability of orbital stability for polynomial equations on the torus | [LaTeX](../papers/gc-manuscripts/pde-stability-undecidability/main.tex) | [Draft PDF](../papers/gc-manuscripts/pde-stability-undecidability/main.pdf) |
| GC47 | Lean 4 concentration compactness formalization | [LaTeX](../papers/gc-manuscripts/concentration-compactness/main.tex) | [Draft PDF](../papers/gc-manuscripts/concentration-compactness/main.pdf) |
