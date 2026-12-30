# Formalization of `doi:10.1016/j.anihpc.2014.07.001`

> **Source edition** · The [journal article](https://doi.org/10.1016/j.anihpc.2014.07.001) (2015), pp. 1189–1197. All references to the paper follow this edition.

Lean 4 (`v4.37.0`) formalization of *Centro-affine normal flows on curves: Harnack estimates and ancient solutions* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Author** · Mohammad N. Ivaki
- **Source** · *Annales de l’Institut Henri Poincaré C, Analyse non linéaire* **32** (2015), 1189–1197. [DOI 10.1016/j.anihpc.2014.07.001](https://doi.org/10.1016/j.anihpc.2014.07.001)
- **Copyright** · © 2014 Elsevier Masson SAS. All rights reserved.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization uses [gauss-curvature-support-flow](https://github.com/mohammadivaki/gauss-curvature-support-flow/tree/59cce0bd50fe29526219f5116bc9e6b851d17f43) and its dependencies. The [comparison with ellipses](CentroAffine/GeometryConic.lean) and [John’s lemma](CentroAffine/GeometryJohn.lean) draw on [lp-curvature-stability](https://github.com/mohammadivaki/lp-curvature-stability/tree/12fb7f26e1f2edfb9edcbe6e7bfe86b0709ec6d6) ([license](LICENSE-LpStability)) and [blaschke-santalo-plane](https://github.com/mohammadivaki/blaschke-santalo-plane/tree/b720b6aa977228baf70cc638e0f8e20c0353ae60).

## Architecture

[CentroAffine.lean](CentroAffine.lean) imports the project. The [Harnack estimate](CentroAffine/CurveHarnack.lean) and the [main theorem](CentroAffine/Contraction.lean) start with [smooth embeddings satisfying (1.1)](CentroAffine/CurveRegular.lean). As in the identity $\mathfrak{r}=1/\kappa$ on p. 1189, the curves have positive curvature. The [support function](CentroAffine/Base.lean) has period $\pi$ in the outer normal angle by origin symmetry.

## Source Correspondence

<details>
<summary>Statements and proofs</summary>

- **§1.** The [normal velocity](CentroAffine/CurveMotion.lean) determines the evolution of the support function. We also [recover the convex body](CentroAffine/GeometryReconstruction.lean) from its support function.
- **§2.** [Lemmas 2.1](CentroAffine/CurveMotion.lean) and [2.2](CentroAffine/HarnackEvolution.lean) give the evolution of $\mathcal{P}$. We apply the [maximum principle](CentroAffine/HarnackStrip.lean) to $\mathcal{R}$ and let the initial time tend to $-\infty$ in (2.3) to obtain [Proposition 2.3 and Corollary 2.4](CentroAffine/Harnack.lean).
- **§3.** We compute the [affine frame](CentroAffine/CurveFrame.lean) and prove [(3.1) for bodies with centroid at the origin](CentroAffine/Centroid.lean) and [linear invariance of the isoperimetric ratio](CentroAffine/LinearInvariance.lean). The [change of parametrization](CentroAffine/Curve.lean) gives (3.2). We [differentiate along the moving curve](CentroAffine/Transport.lean) in Proposition 3.1 and Lemma 3.2.
  - **Lemmas 3.2–3.7.** We derive the [evolution of area and affine perimeter](CentroAffine/Evolution.lean) and prove monotonicity of the [area product](CentroAffine/Product.lean) and the [isoperimetric ratio](CentroAffine/Ratio.lean). Integrating (3.4) gives the [bound on the ratio of the extrema](CentroAffine/Pinching.lean). Taking $\ell=2$ in (3.3) gives [Lemma 3.7](CentroAffine/DissipationRate.lean).
  - **Corollaries 3.8–3.10.** We [minimize the length](CentroAffine/GeometryLength.lean) under special linear transformations and use [Hölder’s inequality](CentroAffine/Perimeter.lean). The [growth of the area](CentroAffine/AreaGrowth.lean) gives the contradiction in [Corollary 3.9](CentroAffine/Dissipation.lean). The [oscillation estimate](CentroAffine/Oscillation.lean) and [Lemma 10 of Andrews](CentroAffine/GeometryExtrema.lean) [3] give [uniform convergence along a sequence](CentroAffine/Uniform.lean).
- **§4.** After [John’s normalization and Blaschke selection](CentroAffine/GeometryLimit.lean), we pass to the [weak Monge–Ampère equation and apply Petty’s lemma](CentroAffine/GeometryWeak.lean). [Monotonicity and (3.1)](CentroAffine/Ancient.lean) give $\Omega_2=2\pi$ at every time. Equality in Lemma 3.7 gives the [contracting ellipses](CentroAffine/Contraction.lean).

</details>

## Formalization Notes

1. **Proof of the Harnack estimate, pp. 1191–1192.** In the second line of the estimate for $\partial_t\mathcal{R}$ at a maximum, the factors $s^{2+6\alpha}\mathfrak{r}^{2\alpha}$ and $s^{2+9\alpha}\mathfrak{r}^{3\alpha-1}$ should both read $s^{1+6\alpha}\mathfrak{r}^{2\alpha}$. By [(2.1) and (2.2)](CentroAffine/HarnackAlgebra.lean), the coefficient of this common factor is $2(1+3\alpha)/(1-\alpha)\leq 0$ for $p\geq 1$.
2. **Lemma 3.5, p. 1194.** In the first line after (3.4), [integration by parts](CentroAffine/Pinching.lean) gives $3-3p/(p+2)$ in place of $2-3p/(p+2)$. The proof continues with the correct coefficient in (3.5).
3. **Corollaries 3.8 and 3.10, pp. 1195–1196.** Since $\int_{\partial K}\sigma\thinspace d\mathfrak{s}=2A$, [Hölder’s inequality](CentroAffine/Moments.lean) gives $\Omega_1^3\leq 2A\Omega_2^2$. The missing factor of $2$ changes only the constants in the two estimates.
4. **Proof of the main theorem, p. 1197.** The interval preceding the last display should read $(-\infty,0]$.

## Build and Verification

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

[Verify.lean](Verify.lean) checks the source modules, axioms and proof dependencies. [Replay.lean](Replay.lean) rechecks every declaration in `CentroAffine` in the Lean kernel over the imported libraries.
