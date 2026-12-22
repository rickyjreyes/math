# Numerical validation

**Ten regression tests passed.** Repeating the full local pipeline with the pinned source files reproduced all CSVs and both JSON certificates byte for byte. The timing line in the test log varies. The results support the analysis and expose competing stationary states. The rigorous strict separation rests on a finite polynomial and a crossing inequality.

## Reproduce from this directory

Use a clean copy if the original run data should remain unchanged. Regeneration writes into `results` and `figures`. The run used CPython 3.12.16, NumPy 2.3.5, SciPy 1.17.0 and Matplotlib 3.10.8. Use Bash with curl or set `WCT_SRC` to the absolute parent of local `wct-pde` and `wct-fem` checkouts.

```bash
python -m venv .venv
source .venv/bin/activate
python -m pip install -r scripts/requirements.txt
bash scripts/reproduce.sh
```

For the archived checks alone, `python scripts/test_results.py` uses only the standard library. The hosted regression job runs this latter command. Reproduction was tested with the local dependency layout. The network download fallback depends on source visibility. The four source inputs have normalized SHA-256 checks in the scripts.

- [wct-pde 36b03a7](https://github.com/rickyjreyes/wct-pde/tree/36b03a753811f1cc080b6e8c59c523438e2ac5cf) supplies `spectral_nd.py` for the spectral mesh and a real-scalar energy cross-check.
- [wct-fem 961a302](https://github.com/rickyjreyes/wct-fem/tree/961a3023db3e5b1cf85c35649a44de268f9d34fc) supplies `mesh.py`, `assembly.py` and `tetra.py`. The 3D loader selects the mesh, periodic reduction and assembly definitions through Python's syntax tree to omit unrelated artifact dependencies.
- The complex flow, nodal constraint, strings, Hermite check, quadrature, exact certificates and figures were added here. These are independent spatial discretizations with some shared Python optimization utilities. No claim is made that two independent full time-dependent PDE solvers were deployed.

## Parameters and observables

Use $b=k_0=\beta=1$ on the product of a $2\pi L$ circle and $d-1$ circles of period $\pi$. All $L$ used are integers, so $\mu_c=0$. Unless varied, $L=\delta=1$. The Fourier mesh uses angular frequencies. Most costs are divided by $V\delta^2/\beta$. The `absolute_energy` columns and radial quadrature use total cost.

| Calculation | Evidence |
|---|---|
| [Ground and path](results/spectral.csv) | 1D grids 17, 33, 65. 2D grids 13, 25, 49. 3D grids 9, 15, 23. Ground errors below $1.2\times10^{-26}$. Segment checked at 21 points. Segment and real-normalization errors below $6\times10^{-16}$. |
| [Sharp logistic envelope](results/logistic.csv) | Pure-wave scalar splitting, initial modulus 0.71, time 1, step 0.0005, $\delta=-0.25,0,0.25$. Largest intensity error $5.32\times10^{-10}$ or less. The dimension rows repeat the scalar invariant-mode check with the corresponding Fourier gap. |
| [Perturbed dynamics](results/flow.csv) | Linear half-steps and exact cubic subflow to 0.5 using 8 through 128 steps, compared with 512. Errors decrease by factors above 3.6 on doubling. Across all loops the smallest sampled modulus was 0.791479, largest phase step 0.455486 radians and largest winding error $6.67\times10^{-16}$ or less. No sampled increase in energy. |
| [Hermite 1D](results/hermite.csv) | Periodic cubic values and derivatives, seven-point Gauss rule. At 128 cells the ground excess is $8.06\times10^{-9}$ and the midpoint excess 0.187500006. |
| [Mixed 2D](results/fem.csv) | Periodic triangular P1 mass and stiffness, direct mass solve. At 96 subdivisions the ground excess is $1.27\times10^{-7}$ and optimized two-mode cost 0.166666752. |
| [Mixed 3D](results/tetra.csv) | Tetrahedral P1, periodic condensation, nodal quartic. At 12, 16, 20 subdivisions the node costs decrease from 0.163102 through 0.161907 to 0.161204. The assembled mass solve checks the diagonalized calculation within $10^{-9}$. |
| [Nodal Fourier](results/nodes.csv) and [fine 3D](results/fine3.csv) | Complex L-BFGS in rescaled Fourier coordinates with projection onto $\sum c_j=0$. In 3D at 25, 33, 41 points per axis the hole branch gives 0.159744, 0.159420, 0.159220. The constraints and final gradient residuals are archived. |
| [4D point concentration](results/capacity4.csv) | Exact angular averaging on a unit ball followed by radial quadrature. Smooth logistic step in logarithmic radius, including the inner ball. At $R=256$ the total excess is 0.505317 and $R$ times the excess is 129.361. This tests inverse-logarithmic decay without a four-dimensional mesh. |

The perturbation in lattice coordinates is $u_0=e^{ix_1}(1.06+p)e^{ip}$ with $p=0.09\sum_j\sin\theta_j$. Initial 2D and 3D costs exceed the upper bound on the point barrier. Their observed winding persistence therefore cannot establish the sufficient theorem or its converse.

## Transition calculations

The [1D string](results/string.csv) uses real Fourier coefficients, exact quartic quadrature on $4n+1$ nodes, pinned endpoints, semi-implicit relaxation and arclength redistribution. At $\delta=1$ the [121-image profile](results/path.csv) has peak 0.165518361266. The midpoint residual is below $10^{-9}$. The normal residual along the string is still about 0.00110. At $\delta=1/64$ the first-correction slope 0.001157266 agrees to about 0.013 percent with $1/864$. The step, number of images and cutoff are jointly refined here, so individual error orders cannot be inferred.

The [transverse checks](results/transverse.csv) relax genuinely complex 2D and 3D coefficients including transverse indices $-1,0,1$ on each extra axis. Opposite signs of a seeded complex transverse perturbation of norm 0.06 at the center were used. At 33 images and longitudinal cutoff five both signs return to a transverse norm below $10^{-15}$ and peak 0.16551836127. The normal residual is about 0.00422. The two signs test a local neighborhood only. More distant paths and higher transverse frequencies were not ruled out.

## Negative results, uncertainties and certificates

- At $L=16$ an odd seed stays near a repeated high-cost profile of total cost 16.63972. A hole seed reaches 1.518335. A small residual does not assure a minimum. In the unit 3D box at $\delta=1$ the odd branch also misses the cheaper localized branch.
- The coarsest tetrahedral point cost 0.1710 exceeds the analytic reversal lower bound. Even the finest tested methods differ by about 0.002. The mixed method is not $H^2$ conforming. Fourier nodal collocation can alias quartics. Neither discretization supplies a continuum error bar.
- [Exact searches](results/competitors.csv) keep the coarse and fine cutoffs. The cutoff-one result fails to show separation. The finite candidates are rounded to rationals with the zero enforced exactly. [small.json](results/small.json) and [competitor.json](results/competitor.json) are checked by autocorrelation and independently by expanding $|u^2|^2$. Only the two archived witnesses are needed. The smaller one also has a Lean integer check.
- The full rerun produced no failed optimizer exit flags. Solver flags, nonzero residuals, unfavorable seeds and coarse estimates remain in the tables. This is an exploratory study. Regression thresholds check reproducibility and were not preregistered.

Vector figures are [onset.pdf](figures/onset.pdf), [capacity.pdf](figures/capacity.pdf) and [refinement.pdf](figures/refinement.pdf).
