# Mathoverflow431591

Lean 4 and Mathlib formalization establishing a chiral structure theory together with positive and negative regimes for coherence, stable coherence, graded coherence, global dimension, and regular coherence of tensor algebras `T_R(M) = bigoplus_{n >= 0} M^{tensor_R n}`, addressing MathOverflow question 431591 ("Regular coherence of tensor algebras", asked by Willie C on October 1, 2022, https://mathoverflow.net/questions/431591).

## Main Results

All definitions and proofs are formalized in `Mathoverflow431591.lean` across universe level `u` within namespace `Mathoverflow431591`:

- **Coherence, regular coherence, and tensor algebra foundations** (`coherent_and_regular_coherent_foundations`, `Mathoverflow431591.lean#L9304`; `tensorRing_universal_and_invariance`, `Mathoverflow431591.lean#L9337`): syzygy and Chase criteria, Gersten--Waldhausen equivalence between coherence plus finite global dimension and regular coherence, universal property and graded decomposition of `TensorRing R M`, and skew-polynomial identification for `EndoBimodule R sigma`.
- **Universal chiral regularity and two-sided projective theorem** (`tensorRing_left_stably_coherent`, `Mathoverflow431591.lean#L9362`; `tensorRing_globalDim_and_left_stably_regular_coherent`, `Mathoverflow431591.lean#L9373`; `tensorRing_two_sided_projective_regular_coherent`, `Mathoverflow431591.lean#L9395`): whenever `M` is right projective over `R` (of arbitrary rank and with unrestricted left `R`-action), both `l.gldim(T_R(M)) <= l.gldim(R) + 1` and `r.gldim(T_R(M)) <= r.gldim(R) + 1`, and over left Noetherian `R` the tensor algebra `T_R(M)` is unconditionally left coherent and left stably coherent (hence left stably regular coherent when `l.gldim(R) < infty`); if `M` is both left and right projective over Noetherian `R`, then `T_R(M)` is two-sided stably coherent and (under finite global dimension) two-sided stably regular coherent.
- **Noncommutative flat theorem and non-Noetherian two-sided separations** (`tensorRing_emerton_two_sided_stably_regular_coherent`, `Mathoverflow431591.lean#L9423`; `non_noetherian_stably_regular_coherent_separations`, `Mathoverflow431591.lean#L9480`): extends Emerton's flat coherence criterion to arbitrary right Noetherian rings and right finitely generated, right projective, left flat bimodules, and constructs characteristic-free (`k[X][t; sigma_e]`, `e >= 2`) and imperfect-Frobenius (`F_p[X][t; phi_p]`, where `M` is left flat but not left finitely generated) integral domains that are two-sided stably regular coherent of exact left and right global dimension `2` yet neither left nor right Noetherian.
- **Disproofs on smooth surfaces and smooth curves, with sharp toric threshold** (`surfaceEndo_disproves_right_regular_coherence`, `Mathoverflow431591.lean#L9509`; `planar_toric_non_right_coherence_and_sharpness`, `Mathoverflow431591.lean#L9606`; `curveRankTwo_disproves_right_regular_coherence`, `Mathoverflow431591.lean#L9649`): over any field `k`, `k[X_0, X_1][t; sigma]` with `sigma(X_0) = X_0^2`, `sigma(X_1) = X_0 X_1` (as well as upper-triangular `sigma_{a,b,c}` with `a > c >= 1`, `b >= 1`, including the sharp `(2, 2, 1)` intersection threshold, and symmetric `(X_0^2 X_1, X_0 X_1^2)`) has exact left and right global dimension `3` and is left stably regular coherent yet fails graded right coherence, right coherence, and regular coherence; on `k[X]`, an indecomposable `k`-central right-free rank-2 bimodule gives exact left and right global dimension `2` while failing graded right coherence and right coherence.
- **Non-flat positive regimes and unconditional Dedekind rank-1 theorem** (`field_image_two_sided_stably_regular_coherent`, `Mathoverflow431591.lean#L9680`; `idempotent_flat_retraction_stably_regular_coherent`, `Mathoverflow431591.lean#L9715`; `dedekind_rank_one_unconditional_regular_coherent`, `Mathoverflow431591.lean#L9749`): proves two-sided stable regular coherence for field-image endomorphisms and idempotent flat retractions of commutative regular Noetherian rings, and unconditionally for every ring endomorphism of any Dedekind domain.
- **UFD gcd-stabilization, monomial flatness, and affine origin blow-up dichotomy** (`ufd_gcd_stabilization_of_right_coherent`, `Mathoverflow431591.lean#L9771`; `monomialEndo_flat_iff_generalized_perm`, `Mathoverflow431591.lean#L9783`; `blowup_graded_right_coherence_dichotomy`, `Mathoverflow431591.lean#L9823`): establishes asymptotic gcd-stabilization necessity on unique factorization domains, characterizes left flatness of monomial endomorphisms by positive generalized permutation matrices, and proves that the affine origin blow-up skew polynomial domain `T_d = k[X_0, ..., X_{d-1}][t; sigma_{bl,d}]` (`d >= 2`) has exact left and right global dimension `d + 1` and is graded right coherent if and only if `d = 2` (failing right coherence and regular coherence for every `d >= 3`).

## Scope

Every exported theorem depends solely on `propext`, `Classical.choice`, and `Quot.sound`. While `blowup_graded_right_coherence_dichotomy` establishes graded right coherence and full asymptotic polynomial gcd-stabilization for the planar blow-up `T_2 = k[X_0, X_1][t; sigma_{bl,2}]` and refutes both graded and ungraded right coherence for all `d >= 3`, full ungraded right coherence of `T_2` (and a complete necessary-and-sufficient characterization of right coherence across all non-flat endomorphisms of regular rings of dimension `>= 2`) remains open.

## Repository Layout

- `Mathoverflow431591.lean` -- complete definitions and proofs (`58` public definitions/structures/inductives/instances and `16` exported theorems; `0` `sorry`, `0` custom axioms).
- `Challenge.lean` -- public definitions and theorem statements with `sorry` placeholders for independent kernel checking.
- `Solution.lean` -- wrapper module importing `Mathoverflow431591` for comparator verification.
- `comparator.json` -- `leanprover/comparator` configuration listing all `16` exported theorems.
- `formalization.yaml` -- Palomar schema `v0.4` metadata and line-level alignment.
- `paper/mathoverflow_431591.tex` and `paper/mathoverflow_431591.pdf` -- companion exposition.

## Build and Verification

Using the pinned Lean toolchain (`leanprover/lean4:v4.35.0-rc2` in `lean-toolchain`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## License

Licensed under Apache-2.0 (`LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
