# Unions of R-bounded families, rank-one operators, and an explicit constant in the operator-valued Mihlin theorem on the circle

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/rboundedness_union_geometry_and_dyadic_mihlin.pdf` by Dmitry Serikov.

## Results

The statements are for arbitrary normed spaces `X`, `Y`, unless a Hilbert space is mentioned. The multiplier theorems
`marcinkiewicz` and `mihlin` depend on parameters: they assume that `h`, `B`, `B'` are constants in the inequalities
`SignBound` (periodic conjugation) and `HaarBound` (randomised dyadic martingale differences). That finite constants
exist for UMD spaces is a theorem of the literature which is not formalised here. For Hilbert spaces and `p = 2` it is
proved that all three constants may be taken to be `1`, so that `mihlin_hilbert` and `mihlin_complex` (`X = Y = ℂ`) have no
such assumption.

* **Unions** (`rBoundBy_iUnion`, `rBoundBy_iUnion_top`, `rBoundBy_iUnion_sup`). Let `(𝒯_k)` be a family of sets of
  operators with an arbitrary, possibly infinite, index set. If `Y` has type `p`, `X` has cotype `q` and
  `1/r = 1/p − 1/q`, `p < q < ∞`, then `R_{p,q}(⋃ 𝒯_k) ≤ τ c (∑ R_p(𝒯_k)^r)^{1/r}`. In the case `q = ∞` no cotype is
  needed and the moments are equal: `R_p(⋃ 𝒯_k) ≤ τ (∑ R_p(𝒯_k)^p)^{1/p}`. For `p = q` the sum is a supremum. The sums are
  taken in `[0, ∞]`. The estimate is due to van Gaans (2006); it has content for `p ≤ 2 ≤ q`. It is quoted here from
  Section 3 of arXiv:2601.04803 (C. Deng, E. Lorist, M. Veraar), which refers to Proposition 8.1.20 of *Analysis in Banach
  Spaces*, Volume II; the results and open problems of that preprint are not treated. For Hilbert spaces the constants of
  type `p ≤ 2` and cotype `q ≥ 2` are at most `1` (`typeBy_hilbert`, `cotypeBy_hilbert`, `rBoundBy_iUnion_hilbert`).
* **Rank-one operators** (`gBound_unitBall`, `gBound_unitBall_lt_top_iff`). The Gaussian bound `γ₂` of the unit ball of
  `L(X, Y)`, and already of its rank-one part, equals the product of the Gaussian type 2 constant of `Y` and the
  Gaussian cotype 2 constant of `X`. The equality is known: it is stated, with the same test vectors, in E. Lorist's
  [roadmap on R-boundedness](https://github.com/TauCetiProject/TauCetiRoadmap/blob/43adffb413d472a7ae18f7a9076932d1fc5f7149/TauCetiRoadmap/RBoundedness/README.md)
  for the library TauCeti (§2.1), which refers to 8.6.3, pp. 236–237, of *Analysis in Banach Spaces*, Volume II, by Hytönen,
  van Neerven, Veraar and Weis. The reference is taken from the roadmap; the monograph was not consulted.
* **Coordinate functionals on `ℓ^∞_n`** (`rBound_coordFamily`, `gBound_gaussCoordFamily`,
  `gBound_gaussCoordFamily_two_sided`). `R₂({a_k e_k*}) = ‖a‖₂`, `γ₂({e_k*}) = √n / (E max g_k²)^{1/2}`, and
  `(3/8) n / log(2n) ≤ γ₂² ≤ 4 n / log n`. The first identity, two-sided estimates of the same order
  and the method of proof are due to Kwapień, Veraar and Weis (2016); the averaging over permutations of the weights is
  indicated in §2.2 of the same roadmap.
* **Variation of the reciprocal symbol** (`eVariationOn_inv_haarSymbol`, `exists_weight_majorant`). For
  `ψ(t) = sin⁴(πt/2)/(πt/2)²` the variation of `1/ψ` on `[1/2, 1]` is `2(π²/4 − 1/ψ(t₀))`, `tan(πt₀/2) = πt₀`; the
  bounded-variation norm of `1/ψ²` is less than `11.1`.
* **Multipliers on the circle** (`marcinkiewicz`, `mihlin`, `rBoundBy_range_of_multiplier`). For `1 < p < ∞` and
  trigonometric polynomials `f`, `‖T_m f‖_p ≤ (22.2 S h B B' M + ‖m(0)‖) ‖f‖_p`; under Mihlin's condition
  `S = 1 + log 2`. Here `M` is an R-bound, `h` bounds the periodic conjugation multiplier on `X` or on `Y`, and `B`, `B'`
  are constants of randomised dyadic martingale differences in `X` and in `Y*`. Conversely, the range of a
  bounded multiplier is R-bounded with the same constant. The scheme of proof is that of *Analysis in Banach Spaces*,
  Volume I, Chapter 5, as described in Lorist's
  [roadmap on the Hilbert transform](https://github.com/TauCetiProject/TauCetiRoadmap/blob/cffadc80/TauCetiRoadmap/HilbertTransformAndLittlewoodPaleyTheory/README.md);
  the paper compares the constants.
* **Hilbert spaces** (`signBound_two`, `haarBound_two`, `haarBound_two_dual`, `mihlin_hilbert`, `mihlin_complex`). For `p = 2`
  the constants `h`, `B`, `B'` are at most `1`. The resulting estimate is weaker than Plancherel's theorem; it shows that
  the hypotheses of the multiplier theorem can be satisfied.

## Scope

* The random signs are uniformly distributed on the complex unit circle and the scalars are complex; exact constants refer
  to this normalisation. In the Gaussian part the scalars and the linear maps are real.
* The constants `h`, `B`, `B'` enter through the predicates `SignBound` and `HaarBound`. That they are finite for UMD
  spaces is shown in the paper with references to the literature, and is not formalised.
* Kwapień's theorem (type 2 and cotype 2 characterise Hilbert spaces), the version of `rBound_coordFamily` for real
  signs, and the extension of `T_m` from trigonometric polynomials to `L^p` are not formalised.
* Limits of families are pointwise limits of sequences; the weak operator topology is not treated.

## Related formalisations

The public library [TauCeti](https://github.com/TauCetiProject/TauCeti) (as of 22 December 2026, revision `a89e8de`)
already contains formal proofs of the rules for sums, products, hulls and limits of R-bounded families, the bound by type
and cotype constants, the union estimate in greater generality (`RBounded/Union.lean`, PR #64937, merged 22 December 2026),
`R₂({a_k e_k*}) = ‖a‖₂` (`RBounded/Coordinate.lean`, PR #65037, merged 22 December 2026), the necessity of R-boundedness
for multipliers on Euclidean space, and bounds for `1/ψ` and its derivative; PR #65096 (rank-one ball identity) and PRs
assembling the multiplier theorem were also open. No priority is claimed over TauCeti for those results. At that revision
we did not find in TauCeti the exact Gaussian bound and two-sided logarithmic estimates on `ℓ^∞_n`, the exact variation of
`1/ψ` and the bound `11.1` for `1/ψ²`, or an assembled multiplier theorem on the circle. This repository is independent
of TauCeti and depends only on Mathlib.

## Modules

| Module | Content |
|---|---|
| `RandomSums` | sums with random unimodular signs |
| `FamilyAlgebraAndHulls` | random bounds; sums, products, convex hulls, limits |
| `UnionGeometry` | the union estimates |
| `GaussianLaws`, `RankOneFactorization` | Gaussian sums and the unit ball of `L(X, Y)` |
| `SupNormCotypeObstruction` | coordinate functionals on `ℓ^∞_n` |
| `SharpHaarVariation` | the functions `ψ`, `1/ψ`, `1/ψ²` on `[1/2, 1]` |
| `HaarAveraging` | averages of Haar projections over translations |
| `PeriodicMultipliers`, `MultiplierTheorem` | the multiplier theorems |
| `HilbertSpaces` | the constants for Hilbert spaces and `p = 2` |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env lean scripts/EnvironmentInventory.lean > environment.txt
python3 scripts/declaration_inventory.py --env environment.txt
```

The last command compares the names in the compiled environment with those in `AxiomAudit.lean` and in the paper.
The numerical checks in `scripts/verify_rbound_mihlin.py` need numpy and scipy; their output is stored next to them.
They are floating-point checks and are not part of any proof.

## License

Apache-2.0.
