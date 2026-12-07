module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

namespace Mathoverflow431591
universe u

/-- Commuting polynomial extension `S[X_j : j in J]` over an arbitrary (not necessarily
commutative) ring `S`, realized as the monoid algebra of finitely supported exponent functions
`J ->_0 Nat` with coefficients in `S`. -/
noncomputable abbrev PolyExt (S : Type u) [Semiring S] (J : Type u) : Type u :=
  AddMonoidAlgebra S (J →₀ ℕ)

/-- A ring `S` is left coherent if every finitely generated left ideal of `S` is finitely
presented as a left `S`-module. -/
def IsLeftCoherentRing (S : Type u) [Ring S] : Prop :=
  ∀ I : Ideal S, I.FG → Module.FinitePresentation S I

/-- A ring `S` is right coherent if its opposite ring `S^op` is left coherent, equivalently every
finitely generated right ideal of `S` is finitely presented as a right `S`-module. -/
def IsRightCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftCoherentRing Sᵐᵒᵖ

/-- A ring `S` is (two-sided) coherent if it is both left coherent and right coherent. -/
def IsCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftCoherentRing S ∧ IsRightCoherentRing S

/-- A ring `S` is left stably coherent if every commuting polynomial extension `S[X_j : j in J]`
is left coherent. -/
def IsLeftStablyCoherentRing (S : Type u) [Ring S] : Prop :=
  ∀ J : Type u, IsLeftCoherentRing (PolyExt S J)

/-- A ring `S` is right stably coherent if every commuting polynomial extension `S[X_j : j in J]`
is right coherent. -/
def IsRightStablyCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyCoherentRing Sᵐᵒᵖ

/-- A ring `S` is (two-sided) stably coherent if it is both left stably coherent and right stably
coherent. -/
def IsStablyCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyCoherentRing S ∧ IsRightStablyCoherentRing S

/-- Inductive predicate asserting that a left `S`-module `M` admits a finite resolution of length
at most `n` by finitely generated projective left `S`-modules. -/
inductive HasFGLeftProjRes (S : Type u) [Ring S] :
    ∀ (_ : ℕ) (M : Type u) [AddCommGroup M] [Module S M], Prop
  | zero (M : Type u) [AddCommGroup M] [Module S M] :
      Module.Finite S M → Module.Projective S M → HasFGLeftProjRes S 0 M
  | succ {n : ℕ} (M : Type u) [AddCommGroup M] [Module S M]
      (P : Type u) [AddCommGroup P] [Module S P] (K : Type u) [AddCommGroup K] [Module S K]
      (i : K →ₗ[S] P) (p : P →ₗ[S] M) : Module.Finite S P → Module.Projective S P →
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      HasFGLeftProjRes S n K → HasFGLeftProjRes S (n + 1) M

/-- A ring `S` is left regular coherent (in the sense of Gersten and Waldhausen) if `S` is left
coherent and every finitely presented left `S`-module admits a finite resolution by finitely
generated projective left `S`-modules. -/
def IsLeftRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftCoherentRing S ∧
    ∀ (M : Type u) [AddCommGroup M] [Module S M],
      Module.FinitePresentation S M → ∃ n : ℕ, HasFGLeftProjRes S n M

/-- A ring `S` is right regular coherent if its opposite ring `S^op` is left regular coherent. -/
def IsRightRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftRegularCoherentRing Sᵐᵒᵖ

/-- A ring `S` is (two-sided) regular coherent if it is both left regular coherent and right
regular coherent. -/
def IsRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftRegularCoherentRing S ∧ IsRightRegularCoherentRing S

/-- A ring `S` is left stably regular coherent if it is left stably coherent and every finite-rank
commuting polynomial extension `S[X_1, ..., X_n]` is left regular coherent. -/
def IsLeftStablyRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyCoherentRing S ∧
    ∀ n : ℕ, IsLeftRegularCoherentRing (PolyExt S (ULift.{u} (Fin n)))

/-- A ring `S` is right stably regular coherent if its opposite ring `S^op` is left stably regular
coherent. -/
def IsRightStablyRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyRegularCoherentRing Sᵐᵒᵖ

/-- A ring `S` is (two-sided) stably regular coherent if it is both left stably regular coherent
and right stably regular coherent. -/
def IsStablyRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyRegularCoherentRing S ∧ IsRightStablyRegularCoherentRing S

/-- Inductive predicate asserting that a left `S`-module `M` has projective dimension at most `n`
(`l.pdim_S(M) <= n`). -/
inductive LeftProjDimLE (S : Type u) [Ring S] :
    ∀ (_ : ℕ) (M : Type u) [AddCommGroup M] [Module S M], Prop
  | zero (M : Type u) [AddCommGroup M] [Module S M] :
      Module.Projective S M → LeftProjDimLE S 0 M
  | succ {n : ℕ} (M : Type u) [AddCommGroup M] [Module S M]
      (P : Type u) [AddCommGroup P] [Module S P] (K : Type u) [AddCommGroup K] [Module S K]
      (i : K →ₗ[S] P) (p : P →ₗ[S] M) : Module.Projective S P →
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      LeftProjDimLE S n K → LeftProjDimLE S (n + 1) M

/-- A ring `S` has left global dimension at most `g` if every left `S`-module has projective
dimension at most `g`. -/
def LeftGlobalDimLE (S : Type u) [Ring S] (g : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module S M], LeftProjDimLE S g M

/-- A ring `S` has right global dimension at most `g` if its opposite ring `S^op` has left global
dimension at most `g`. -/
def RightGlobalDimLE (S : Type u) [Ring S] (g : ℕ) : Prop :=
  LeftGlobalDimLE Sᵐᵒᵖ g

/-- A ring `S` has exact left global dimension `g` if `l.gldim(S) <= g` and `l.gldim(S) <= h` fails
for every `h < g`. -/
def ExactLeftGlobalDim (S : Type u) [Ring S] (g : ℕ) : Prop :=
  LeftGlobalDimLE S g ∧ ∀ h : ℕ, h < g → ¬ LeftGlobalDimLE S h

/-- A ring `S` has exact right global dimension `g` if `S^op` has exact left global dimension `g`.
-/
def ExactRightGlobalDim (S : Type u) [Ring S] (g : ℕ) : Prop :=
  ExactLeftGlobalDim Sᵐᵒᵖ g

/-- Principal right ideal `a * S` of a ring `S`, viewed as a left ideal of `S^op`. -/
def principalRightIdeal {S : Type u} [Ring S] (a : S) : Ideal Sᵐᵒᵖ :=
  Ideal.span {MulOpposite.op a}

/-- Right annihilator `{x in S : a * x = 0}` of an element `a` in a ring `S`, viewed as a left
ideal of `S^op`. -/
def rightAnnihilatorIdeal {S : Type u} [Ring S] (a : S) : Ideal Sᵐᵒᵖ where
  carrier := {x : Sᵐᵒᵖ | a * MulOpposite.unop x = 0}
  add_mem' {x y} hx hy :=
    (mul_add a (MulOpposite.unop x) (MulOpposite.unop y)).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))
  zero_mem' := mul_zero a
  smul_mem' c {x} hx :=
    (mul_assoc a (MulOpposite.unop x) (MulOpposite.unop c)).symm.trans
      ((congrArg (· * MulOpposite.unop c) hx).trans (zero_mul (MulOpposite.unop c)))

/-- Defining subgroup of `FreeAbelianGroup (N x M)` for the balanced tensor product `N tensor_R M`
of a right `R`-module `N` and a left `R`-module `M` over an arbitrary ring `R`. -/
def bimodTensorKer (R : Type u) [Ring R] (N : Type u) [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (M : Type u) [AddCommGroup M] [Module R M] : AddSubgroup (FreeAbelianGroup (N × M)) :=
  AddSubgroup.closure
    ({z | ∃ n₁ n₂ m, z = FreeAbelianGroup.of (n₁ + n₂, m) -
        FreeAbelianGroup.of (n₁, m) - FreeAbelianGroup.of (n₂, m)} ∪
     {z | ∃ n m₁ m₂, z = FreeAbelianGroup.of (n, m₁ + m₂) -
        FreeAbelianGroup.of (n, m₁) - FreeAbelianGroup.of (n, m₂)} ∪
     {z | ∃ (r : R) (n : N) (m : M),
        z = FreeAbelianGroup.of (MulOpposite.op r • n, m) - FreeAbelianGroup.of (n, r • m)})

/-- Balanced tensor product `N tensor_R M` of a right `R`-module `N` and a left `R`-module `M`
over an arbitrary (not necessarily commutative) ring `R`. -/
abbrev BimodTensor (R : Type u) [Ring R] (N : Type u) [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  FreeAbelianGroup (N × M) ⧸ bimodTensorKer R N M

/-- Elementary balanced tensor `n tensor_R m` in `BimodTensor R N M`. -/
def bimodTmul (R : Type u) [Ring R] {N : Type u} [AddCommGroup N] [Module Rᵐᵒᵖ N]
    {M : Type u} [AddCommGroup M] [Module R M] (n : N) (m : M) : BimodTensor R N M :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (n, m))

/-- Left flatness of a left `R`-module `M` over an arbitrary ring `R`: for every injective right
`R`-linear map `f : N_1 -> N_2`, the induced map
`f tensor_R id_M : N_1 tensor_R M -> N_2 tensor_R M` has trivial kernel (when `R` is commutative,
this coincides with `Module.Flat R M`). -/
def IsLeftFlatMod (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module Rᵐᵒᵖ N₁] [AddCommGroup N₂] [Module Rᵐᵒᵖ N₂]
    (f : N₁ →ₗ[Rᵐᵒᵖ] N₂), Function.Injective f →
    ∀ (k : ℕ) (n : Fin k → N₁) (m : Fin k → M),
      (∑ i : Fin k, bimodTmul R (f (n i)) (m i)) = 0 →
      (∑ i : Fin k, bimodTmul R (n i) (m i)) = 0

/-- An `(R, R)`-bimodule `M` over a `k`-algebra `R` is `k`-central (equivalently, an
`R tensor_k R^op`-module) if the left and right actions of `algebraMap k R c` agree for every
`c in k`. -/
def IsCentralBimodule (k R : Type u) [CommSemiring k] [Ring R] [Algebra k R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (c : k) (m : M), algebraMap k R c • m = MulOpposite.op (algebraMap k R c) • m

/-- Greatest common divisor relation in a commutative monoid with zero: `g` divides both `a` and
`b`, and every common divisor of `a` and `b` divides `g`. -/
def IsGCD {R : Type u} [CommMonoidWithZero R] (a b g : R) : Prop :=
  g ∣ a ∧ g ∣ b ∧ ∀ c : R, c ∣ a → c ∣ b → c ∣ g

/-- An `(R, R)`-bimodule `M` is indecomposable if `M` is nontrivial and the only idempotent
`(R, R)`-bimodule endomorphisms `e : M -> M` are `0` and `id`. -/
def IsIndecomposableBimodule (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Prop :=
  Nontrivial M ∧
    ∀ e : M →+ M,
      (∀ (r : R) (m : M), e (r • m) = r • e m) →
      (∀ (r : R) (m : M), e (MulOpposite.op r • m) = MulOpposite.op r • e m) →
      (∀ m : M, e (e m) = e m) →
      (∀ m : M, e m = 0) ∨ (∀ m : M, e m = m)

/-- Defining ring-congruence relations on `FreeAlgebra Int (R + M)` presenting the tensor algebra
`T_R(M)` of an `(R, R)`-bimodule `M` over an arbitrary ring `R`. -/
inductive TensorRingRel (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] :
    FreeAlgebra ℤ (R ⊕ M) → FreeAlgebra ℤ (R ⊕ M) → Prop
  | ringZero : TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inl 0)) 0
  | ringOne : TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inl 1)) 1
  | ringAdd (r s : R) :
      TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inl (r + s)))
        (FreeAlgebra.ι ℤ (Sum.inl r) + FreeAlgebra.ι ℤ (Sum.inl s))
  | ringMul (r s : R) :
      TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inl (r * s)))
        (FreeAlgebra.ι ℤ (Sum.inl r) * FreeAlgebra.ι ℤ (Sum.inl s))
  | modZero : TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inr 0)) 0
  | modAdd (m n : M) :
      TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inr (m + n)))
        (FreeAlgebra.ι ℤ (Sum.inr m) + FreeAlgebra.ι ℤ (Sum.inr n))
  | leftSmul (r : R) (m : M) :
      TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inr (r • m)))
        (FreeAlgebra.ι ℤ (Sum.inl r) * FreeAlgebra.ι ℤ (Sum.inr m))
  | rightSmul (r : R) (m : M) :
      TensorRingRel R M (FreeAlgebra.ι ℤ (Sum.inr (MulOpposite.op r • m)))
        (FreeAlgebra.ι ℤ (Sum.inr m) * FreeAlgebra.ι ℤ (Sum.inl r))

/-- The tensor algebra `T_R(M) = bigoplus_{n >= 0} M^{tensor_R n}` of an `(R, R)`-bimodule `M`
over an arbitrary ring `R`. -/
abbrev TensorRing (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Type u :=
  RingQuot (TensorRingRel R M)

/-- Canonical degree-`0` ring homomorphism `iota_0 : R -> T_R(M)`. -/
def tensorRingIota0 (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : R →+* TensorRing R M where
  toFun r := RingQuot.mkRingHom (TensorRingRel R M) (FreeAlgebra.ι ℤ (Sum.inl r))
  map_one' :=
    (RingQuot.mkRingHom_rel TensorRingRel.ringOne).trans
      (RingQuot.mkRingHom (TensorRingRel R M)).map_one
  map_mul' r s :=
    (RingQuot.mkRingHom_rel (TensorRingRel.ringMul r s)).trans
      ((RingQuot.mkRingHom (TensorRingRel R M)).map_mul _ _)
  map_zero' :=
    (RingQuot.mkRingHom_rel TensorRingRel.ringZero).trans
      (RingQuot.mkRingHom (TensorRingRel R M)).map_zero
  map_add' r s :=
    (RingQuot.mkRingHom_rel (TensorRingRel.ringAdd r s)).trans
      ((RingQuot.mkRingHom (TensorRingRel R M)).map_add _ _)

/-- Canonical degree-`1` additive `(R, R)`-bimodule embedding `iota_1 : M -> T_R(M)`. -/
def tensorRingIota1 (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : M →+ TensorRing R M where
  toFun m := RingQuot.mkRingHom (TensorRingRel R M) (FreeAlgebra.ι ℤ (Sum.inr m))
  map_zero' :=
    (RingQuot.mkRingHom_rel TensorRingRel.modZero).trans
      (RingQuot.mkRingHom (TensorRingRel R M)).map_zero
  map_add' m n :=
    (RingQuot.mkRingHom_rel (TensorRingRel.modAdd m n)).trans
      ((RingQuot.mkRingHom (TensorRingRel R M)).map_add _ _)

/-- Universal property characterizing a ring `T` as the tensor algebra `T_R(M)` of an
`(R, R)`-bimodule `M`. -/
def IsTensorRingOf (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    (T : Type u) [Ring T] : Prop :=
  ∃ (ι₀ : R →+* T) (ι₁ : M →+ T),
    (∀ (r : R) (m : M), ι₁ (r • m) = ι₀ r * ι₁ m) ∧
    (∀ (r : R) (m : M), ι₁ (MulOpposite.op r • m) = ι₁ m * ι₀ r) ∧
    ∀ (S : Type u) [Ring S] (f₀ : R →+* S) (f₁ : M →+ S),
      (∀ (r : R) (m : M), f₁ (r • m) = f₀ r * f₁ m) →
      (∀ (r : R) (m : M), f₁ (MulOpposite.op r • m) = f₁ m * f₀ r) →
      ∃! F : T →+* S, F.comp ι₀ = f₀ ∧ F.toAddMonoidHom.comp ι₁ = f₁

/-- Degree-`n` homogeneous additive subgroup `(T_R(M))_n` generated by `n`-fold products of
elements of `M` (with `(T_R(M))_0 = iota_0(R)`). -/
def tensorRingHomog (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : ℕ → AddSubgroup (TensorRing R M)
  | 0 => (tensorRingIota0 R M).range.toAddSubgroup
  | n + 1 =>
      AddSubgroup.closure {z | ∃ m : M, ∃ w ∈ tensorRingHomog R M n, z = tensorRingIota1 R M m * w}

/-- Right syzygy submodule `{g in S^q : sum_j f_j * g_j = 0}` of a finite tuple `f : Fin q -> S`,
viewed as a left `S^op`-submodule of `Fin q -> S^op`. -/
def rightSyzygySubmodule {S : Type u} [Ring S] {q : ℕ} (f : Fin q → S) :
    Submodule Sᵐᵒᵖ (Fin q → Sᵐᵒᵖ) where
  carrier := {g | (∑ j : Fin q, f j * MulOpposite.unop (g j)) = 0}
  add_mem' {g₁ g₂} h₁ h₂ :=
    (Finset.sum_congr rfl fun j _ =>
        mul_add (f j) (MulOpposite.unop (g₁ j)) (MulOpposite.unop (g₂ j))).trans
      (Finset.sum_add_distrib.trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)))
  zero_mem' :=
    (Finset.sum_congr rfl fun j _ => mul_zero (f j)).trans Finset.sum_const_zero
  smul_mem' c {g} hg :=
    (Finset.sum_congr rfl fun j _ =>
        (mul_assoc (f j) (MulOpposite.unop (g j)) (MulOpposite.unop c)).symm).trans
      ((Finset.sum_mul Finset.univ (fun j => f j * MulOpposite.unop (g j))
          (MulOpposite.unop c)).symm.trans
        ((congrArg (· * MulOpposite.unop c) hg).trans (zero_mul (MulOpposite.unop c))))

/-- The tensor algebra `T_R(M)` (with standard grading `deg M = 1`) is graded right coherent if
for every finite family of homogeneous elements `f_j in (T_R(M))_{d_j}`, the right syzygy module
`{g in T_R(M)^q : sum_j f_j * g_j = 0}` is finitely generated as a right `T_R(M)`-module. -/
def IsGradedRightCoherentTensorRing (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (q : ℕ) (d : Fin q → ℕ) (f : Fin q → TensorRing R M),
    (∀ j : Fin q, f j ∈ tensorRingHomog R M (d j)) →
    (rightSyzygySubmodule f).FG

/-- The rank-`1` right-free twisted `(R, R)`-bimodule `{}_sigma R_R` associated to a ring
endomorphism `sigma : R ->+* R`, with left action `r . m = sigma(r) * m` and right action
`m . r = m * r`. -/
structure EndoBimodule (R : Type u) [Ring R] (σ : R →+* R) : Type u where
  /-- Underlying element of `R`. -/
  val : R

/-- Additive commutative group structure on `EndoBimodule R sigma` inherited from `R`. -/
instance instAddCommGroupEndoBimodule (R : Type u) [Ring R] (σ : R →+* R) :
    AddCommGroup (EndoBimodule R σ) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg EndoBimodule.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg EndoBimodule.mk (zero_add a.val)
  add_zero a := congrArg EndoBimodule.mk (add_zero a.val)
  add_comm a b := congrArg EndoBimodule.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg EndoBimodule.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg EndoBimodule.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg EndoBimodule.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg EndoBimodule.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg EndoBimodule.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg EndoBimodule.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg EndoBimodule.mk (SubNegMonoid.zsmul_neg' n a.val)

/-- Twisted left `R`-module structure `r . m = sigma(r) * m` on `EndoBimodule R sigma`. -/
instance instLeftModuleEndoBimodule (R : Type u) [Ring R] (σ : R →+* R) :
    Module R (EndoBimodule R σ) where
  smul r a := ⟨σ r * a.val⟩
  one_smul a := congrArg EndoBimodule.mk ((congrArg (· * a.val) σ.map_one).trans (one_mul a.val))
  mul_smul r s a :=
    congrArg EndoBimodule.mk
      ((congrArg (· * a.val) (σ.map_mul r s)).trans (mul_assoc (σ r) (σ s) a.val))
  smul_zero r := congrArg EndoBimodule.mk (mul_zero (σ r))
  smul_add r a b := congrArg EndoBimodule.mk (mul_add (σ r) a.val b.val)
  add_smul r s a :=
    congrArg EndoBimodule.mk
      ((congrArg (· * a.val) (σ.map_add r s)).trans (add_mul (σ r) (σ s) a.val))
  zero_smul a :=
    congrArg EndoBimodule.mk ((congrArg (· * a.val) σ.map_zero).trans (zero_mul a.val))

/-- Standard rank-`1` free right `R`-module structure `m . r = m * r` on `EndoBimodule R sigma`. -/
instance instRightModuleEndoBimodule (R : Type u) [Ring R] (σ : R →+* R) :
    Module Rᵐᵒᵖ (EndoBimodule R σ) where
  smul r a := ⟨a.val * MulOpposite.unop r⟩
  one_smul a := congrArg EndoBimodule.mk (mul_one a.val)
  mul_smul r s a :=
    congrArg EndoBimodule.mk (mul_assoc a.val (MulOpposite.unop s) (MulOpposite.unop r)).symm
  smul_zero r := congrArg EndoBimodule.mk (zero_mul (MulOpposite.unop r))
  smul_add r a b := congrArg EndoBimodule.mk (add_mul a.val b.val (MulOpposite.unop r))
  add_smul r s a :=
    congrArg EndoBimodule.mk (mul_add a.val (MulOpposite.unop r) (MulOpposite.unop s))
  zero_smul a := congrArg EndoBimodule.mk (mul_zero a.val)

/-- `(R, R)`-bimodule associativity `(r . m) . s = r . (m . s)` on `EndoBimodule R sigma`. -/
instance instSMulCommEndoBimodule (R : Type u) [Ring R] (σ : R →+* R) :
    SMulCommClass R Rᵐᵒᵖ (EndoBimodule R σ) where
  smul_comm r s a := congrArg EndoBimodule.mk (mul_assoc (σ r) a.val (MulOpposite.unop s)).symm

/-- The skew polynomial tensor algebra `R[t; sigma] = T_R({}_sigma R_R)` with commutation law
`r * t = t * sigma(r)` and unique right `R`-normal form `sum_{n >= 0} t^n a_n`. -/
abbrev SkewPoly (R : Type u) [Ring R] (σ : R →+* R) : Type u :=
  TensorRing R (EndoBimodule R σ)

/-- Monomial `k`-algebra endomorphism `sigma_A : k[X_0, ..., X_{d-1}] -> k[X_0, ..., X_{d-1}]`
sending each indeterminate `X_j` to `prod_{i < d} X_i^{A_{i, j}}` for a matrix `A` in `M_d(Nat)`.
-/
noncomputable def monomialEndo (k : Type u) [CommRing k] {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval fun j : Fin d =>
    ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ A i j

/-- Planar injective non-flat monomial endomorphism `sigma(X_0) = X_0^2, sigma(X_1) = X_0 X_1` on
`k[X_0, X_1]`. -/
noncomputable def surfaceEndo (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  monomialEndo k (Matrix.of ![![2, 1], ![0, 1]])

/-- Upper-triangular monomial endomorphism `sigma(X_0) = X_0^a, sigma(X_1) = X_0^b X_1^c` on
`k[X_0, X_1]`. -/
noncomputable def upperTriEndo (k : Type u) [CommRing k] (a b c : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  monomialEndo k (Matrix.of ![![a, b], ![0, c]])

/-- Symmetric toric monomial endomorphism `sigma(X_0) = X_0^2 X_1, sigma(X_1) = X_0 X_1^2` on
`k[X_0, X_1]`. -/
noncomputable def symToricEndo (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  monomialEndo k (Matrix.of ![![2, 1], ![1, 2]])

/-- Affine origin blow-up endomorphism `sigma_{bl, d}` on `k[X_0, ..., X_{d-1}]`, fixing `X_0` and
sending `X_j` to `X_0 X_j` for every `j != 0`. -/
noncomputable def blowupEndo (k : Type u) [CommRing k] (d : ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  monomialEndo k fun i j : Fin d =>
    if i.val = 0 then 1 else if i = j then 1 else 0

/-- Coordinate projection endomorphism on `k[X_0, ..., X_{d-1}]` fixing `X_j` for `j < r` and
sending `X_j` to `0` for `j >= r`. -/
noncomputable def coordProjEndo (k : Type u) [CommRing k] (d r : ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval fun j : Fin d =>
    if j.val < r then MvPolynomial.X j else 0

/-- Univariate monomial endomorphism `sigma_e(X) = X^e` on `k[X]`. -/
noncomputable def polyPowEndo (k : Type u) [CommRing k] (e : ℕ) :
    Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval ((Polynomial.X : Polynomial k) ^ e)

/-- Countably-infinite-transcendence-degree rational function field `F_p(u_0, u_1, ...)` over
`ZMod p`, realized as the fraction field of `MvPolynomial Nat (ZMod p)`. -/
noncomputable abbrev InfRatField (p : ℕ) [Fact (Nat.Prime p)] : Type :=
  FractionRing (MvPolynomial ℕ (ZMod p))

/-- Univariate rational function field `F_p(u)` over `ZMod p`, realized as the fraction field of
`Polynomial (ZMod p)`. -/
noncomputable abbrev UniRatField (p : ℕ) [Fact (Nat.Prime p)] : Type :=
  FractionRing (Polynomial (ZMod p))

/-- Frobenius endomorphism `x |-> x^p` on the polynomial ring `F_p(u_0, u_1, ...)[X]` over
`InfRatField p`. -/
noncomputable def infRatPolyFrobEndo (p : ℕ) [Fact (Nat.Prime p)] :
    Polynomial (InfRatField p) →+* Polynomial (InfRatField p) :=
  @frobenius (Polynomial (InfRatField p)) _ p
    (@ExpChar.prime _ _ p Fact.out (charP_of_injective_algebraMap' (ZMod p) p))

/-- Non-surjective field-image endomorphism on `F_p(u)[X]` sending `X` to `0` and each coefficient
`c in F_p(u)` to `c^p`. -/
noncomputable def frobAugEndo (p : ℕ) [Fact (Nat.Prime p)] :
    Polynomial (UniRatField p) →+* Polynomial (UniRatField p) :=
  Polynomial.C.comp ((@frobenius (UniRatField p) _ p
    (@ExpChar.prime _ _ p Fact.out (charP_of_injective_algebraMap' (ZMod p) p))).comp
    (Polynomial.evalRingHom 0))

/-- Indecomposable rank-`2` right-free `k`-central `(k[X], k[X])`-bimodule
`M = t_1 k[X] + t_2 k[X]` with left action `X . t_1 = 0` and `X . t_2 = t_1 * X` (so
`X^2 . M = 0`). -/
structure CurveRankTwoBimodule (k : Type u) [CommRing k] : Type u where
  /-- Right `k[X]`-coordinate along `t_1`. -/
  fst : Polynomial k
  /-- Right `k[X]`-coordinate along `t_2`. -/
  snd : Polynomial k

/-- Additive commutative group structure on `CurveRankTwoBimodule k`. -/
noncomputable instance instAddCommGroupCurveRankTwo (k : Type u) [CommRing k] :
    AddCommGroup (CurveRankTwoBimodule k) where
  zero := ⟨0, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  add_assoc a b c :=
    congrArg₂ CurveRankTwoBimodule.mk (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := congrArg₂ CurveRankTwoBimodule.mk (zero_add a.fst) (zero_add a.snd)
  add_zero a := congrArg₂ CurveRankTwoBimodule.mk (add_zero a.fst) (add_zero a.snd)
  add_comm a b := congrArg₂ CurveRankTwoBimodule.mk (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  neg_add_cancel a :=
    congrArg₂ CurveRankTwoBimodule.mk (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  sub_eq_add_neg a b :=
    congrArg₂ CurveRankTwoBimodule.mk (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
  nsmul_zero a := congrArg₂ CurveRankTwoBimodule.mk (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := congrArg₂ CurveRankTwoBimodule.mk (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := congrArg₂ CurveRankTwoBimodule.mk (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' n a :=
    congrArg₂ CurveRankTwoBimodule.mk
      (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a :=
    congrArg₂ CurveRankTwoBimodule.mk
      (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)

/-- Left `k[X]`-module action `p(X) . (a, b) = (p(0) a + p'(0) X b, p(0) b)` on
`CurveRankTwoBimodule k`, satisfying `X . t_1 = 0` and `X . t_2 = t_1 * X`. -/
noncomputable instance instLeftModuleCurveRankTwo (k : Type u) [CommRing k] :
    Module (Polynomial k) (CurveRankTwoBimodule k) where
  smul p a :=
    ⟨Polynomial.C (p.coeff 0) * a.fst + Polynomial.C (p.coeff 1) * (Polynomial.X * a.snd),
     Polynomial.C (p.coeff 0) * a.snd⟩
  one_smul a :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·)
          ((congrArg (· * a.fst)
              ((congrArg Polynomial.C Polynomial.coeff_one_zero).trans Polynomial.C_1)).trans
            (one_mul a.fst))
          ((congrArg (· * (Polynomial.X * a.snd))
              ((congrArg Polynomial.C
                  (Polynomial.coeff_one.trans (if_neg Nat.one_ne_zero))).trans
                Polynomial.C_0)).trans
            (zero_mul _))).trans
        (add_zero a.fst))
      ((congrArg (· * a.snd)
          ((congrArg Polynomial.C Polynomial.coeff_one_zero).trans Polynomial.C_1)).trans
        (one_mul a.snd))
  mul_smul p q a :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·)
          ((congrArg (· * a.fst)
              ((congrArg Polynomial.C (Polynomial.mul_coeff_zero p q)).trans
                (Polynomial.C.map_mul _ _))).trans
            (mul_assoc _ _ a.fst))
          ((congrArg (· * (Polynomial.X * a.snd))
              ((congrArg Polynomial.C (Polynomial.mul_coeff_one p q)).trans
                ((Polynomial.C.map_add _ _).trans
                  (congrArg₂ (· + ·)
                    (Polynomial.C.map_mul _ _) (Polynomial.C.map_mul _ _))))).trans
            ((add_mul _ _ (Polynomial.X * a.snd)).trans
              (congrArg₂ (· + ·)
                (mul_assoc _ _ (Polynomial.X * a.snd))
                ((mul_assoc _ _ (Polynomial.X * a.snd)).trans
                  (congrArg (Polynomial.C (p.coeff 1) * ·)
                    (mul_left_comm (Polynomial.C (q.coeff 0)) Polynomial.X a.snd))))))).trans
        ((add_assoc _ _ _).symm.trans
          (congrArg (· + _) (mul_add (Polynomial.C (p.coeff 0)) _ _).symm)))
      ((congrArg (· * a.snd)
          ((congrArg Polynomial.C (Polynomial.mul_coeff_zero p q)).trans
            (Polynomial.C.map_mul _ _))).trans
        (mul_assoc _ _ a.snd))
  smul_zero p :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·) (mul_zero _)
          ((congrArg (Polynomial.C (p.coeff 1) * ·) (mul_zero Polynomial.X)).trans
            (mul_zero _))).trans
        (add_zero 0))
      (mul_zero _)
  smul_add p a b :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·) (mul_add _ a.fst b.fst)
          ((congrArg (Polynomial.C (p.coeff 1) * ·) (mul_add Polynomial.X a.snd b.snd)).trans
            (mul_add _ _ _))).trans
        (add_add_add_comm _ _ _ _))
      (mul_add _ a.snd b.snd)
  add_smul p q a :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·)
          ((congrArg (· * a.fst)
              ((congrArg Polynomial.C (Polynomial.coeff_add p q 0)).trans
                (Polynomial.C.map_add _ _))).trans
            (add_mul _ _ a.fst))
          ((congrArg (· * (Polynomial.X * a.snd))
              ((congrArg Polynomial.C (Polynomial.coeff_add p q 1)).trans
                (Polynomial.C.map_add _ _))).trans
            (add_mul _ _ _))).trans
        (add_add_add_comm _ _ _ _))
      ((congrArg (· * a.snd)
          ((congrArg Polynomial.C (Polynomial.coeff_add p q 0)).trans
            (Polynomial.C.map_add _ _))).trans
        (add_mul _ _ a.snd))
  zero_smul a :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·)
          ((congrArg (· * a.fst)
              ((congrArg Polynomial.C (Polynomial.coeff_zero 0)).trans Polynomial.C_0)).trans
            (zero_mul a.fst))
          ((congrArg (· * (Polynomial.X * a.snd))
              ((congrArg Polynomial.C (Polynomial.coeff_zero 1)).trans Polynomial.C_0)).trans
            (zero_mul _))).trans
        (add_zero 0))
      ((congrArg (· * a.snd)
          ((congrArg Polynomial.C (Polynomial.coeff_zero 0)).trans Polynomial.C_0)).trans
        (zero_mul a.snd))

/-- Standard rank-`2` free right `k[X]`-module structure on `CurveRankTwoBimodule k`. -/
noncomputable instance instRightModuleCurveRankTwo (k : Type u) [CommRing k] :
    Module (Polynomial k)ᵐᵒᵖ (CurveRankTwoBimodule k) where
  smul r a := ⟨a.fst * MulOpposite.unop r, a.snd * MulOpposite.unop r⟩
  one_smul a := congrArg₂ CurveRankTwoBimodule.mk (mul_one a.fst) (mul_one a.snd)
  mul_smul r s a :=
    congrArg₂ CurveRankTwoBimodule.mk
      (mul_assoc a.fst (MulOpposite.unop s) (MulOpposite.unop r)).symm
      (mul_assoc a.snd (MulOpposite.unop s) (MulOpposite.unop r)).symm
  smul_zero r :=
    congrArg₂ CurveRankTwoBimodule.mk
      (zero_mul (MulOpposite.unop r)) (zero_mul (MulOpposite.unop r))
  smul_add r a b :=
    congrArg₂ CurveRankTwoBimodule.mk
      (add_mul a.fst b.fst (MulOpposite.unop r))
      (add_mul a.snd b.snd (MulOpposite.unop r))
  add_smul r s a :=
    congrArg₂ CurveRankTwoBimodule.mk
      (mul_add a.fst (MulOpposite.unop r) (MulOpposite.unop s))
      (mul_add a.snd (MulOpposite.unop r) (MulOpposite.unop s))
  zero_smul a := congrArg₂ CurveRankTwoBimodule.mk (mul_zero a.fst) (mul_zero a.snd)

/-- `(k[X], k[X])`-bimodule associativity on `CurveRankTwoBimodule k`. -/
noncomputable instance instSMulCommCurveRankTwo (k : Type u) [CommRing k] :
    SMulCommClass (Polynomial k) (Polynomial k)ᵐᵒᵖ (CurveRankTwoBimodule k) where
  smul_comm p r a :=
    congrArg₂ CurveRankTwoBimodule.mk
      ((congrArg₂ (· + ·)
          (mul_assoc (Polynomial.C (p.coeff 0)) a.fst (MulOpposite.unop r)).symm
          ((congrArg (Polynomial.C (p.coeff 1) * ·)
              (mul_assoc Polynomial.X a.snd (MulOpposite.unop r)).symm).trans
            (mul_assoc (Polynomial.C (p.coeff 1)) (Polynomial.X * a.snd)
              (MulOpposite.unop r)).symm)).trans
        (add_mul _ _ (MulOpposite.unop r)).symm)
      (mul_assoc (Polynomial.C (p.coeff 0)) a.snd (MulOpposite.unop r)).symm

noncomputable section Priv
open AddEquiv (coe_toAddMonoidHom)
open AddMonoidAlgebra (coeffAddEquiv liftNCRingHom mapDomainRingHom mapRingEquiv mapRingHom
  mapRingHom_single ofCoeff ringHom_ext single singleZeroRingHom single_mul_single)
open AddMonoidHom (comp_apply flip mulLeft mulRight toAddEquiv)
open AddSubgroup (closure_induction subset_closure)
open AddSubmonoid (mem_mk)
open AddSubmonoidClass (coe_finsetSum)
open AlgHom (commutes)
open DFinsupp (lsingle lsum)
open Equiv (Perm sumComm)
open Fin (addCases addCases_left addCases_right castAdd castSucc elim0 last lastCases natAdd snoc
  sum_univ_add sum_univ_two tail)
open Finset (add_sum_erase coe_singleton induction_on le_max' le_sup max'_mem mem_image_of_mem
  mem_insert_self mem_union_left mem_union_right mem_univ min'_le min'_mem mul_sum prod_empty
  prod_insert sum_add_distrib sum_attach sum_coe_sort sum_comm sum_congr sum_const_zero sum_empty
  sum_eq_single sum_eq_zero sum_insert sum_ite_eq sum_ite_eq' sum_mul sum_neg_distrib sum_singleton
  sum_sub_distrib sum_subset sup_le)
open Finsupp (addHom_ext applyAddHom domLCongr equivFunOnFinite induction_linear liftAddHom
  liftAddHom_apply_single linearCombination mapDomain_apply mapRange_add mapRange_single
  mapRange_zero onFinset single_add single_apply single_eq_of_ne single_eq_of_ne' single_eq_same
  single_zero smul_single sum_add sum_add_index' sum_single sum_single_index sum_zero_index)
open FreeAbelianGroup (lift lift_apply_of)
open FreeAlgebra (hom_ext)
open Function (Injective LeftInverse RightInverse Surjective iterate_add_apply iterate_id
  iterate_one iterate_succ_apply iterate_succ_apply' iterate_zero_apply)
open IsFractionRing (injective)
open IsLocalization (surj)
open LinearEquiv (ofBijective)
open LinearMap (id_apply id_comp inl ker lTensor_tmul mem_range proj_apply rTensor rTensor_tmul
  range range_eq_top toAddMonoidHom_coe)
open Matrix (cons_val_zero)
open Module (Basis FinitePresentation Flat Free Projective compHom projective_lifting_property)
open MulEquiv (isField)
open MulOpposite (op op_add op_inj op_mul op_one op_unop op_zero unop unop_add unop_injective
  unop_mul unop_neg unop_op unop_zero)
open MvPolynomial (C_1 aeval_X coeff_X coeff_monomial coeff_mul coeff_one coeff_sum eval
  eval_monomial finSuccEquiv isEmptyAlgEquiv monomial monomial_eq monomial_mul monomial_pow
  monomial_zero support_sum)
open Nat (le_succ lt_succ_of_le lt_succ_self mod_lt pow_pos succ_ne_zero zero_le zero_lt_succ
  zero_ne_add_one)
open Polynomial (C C_mul_X_pow_eq_monomial X X_ne_zero X_pow_eq_monomial coeff_C coeff_C_mul
  coeff_X_mul coeff_X_one coeff_X_zero coeff_add coeff_mul_X_pow' coeff_zero commute_X eval_C eval_X
  eval_add eval_finsetSum eval_mul eval_pow eval_zero finsetSum_coeff induction_on' mapEquiv map_C
  map_X monomial_mul_monomial monomial_zero_left natDegree_pow ringHom_ext' sum_def toFinsuppIso
  toFinsupp_add)
open QuotientAddGroup (eq_zero_iff mk' mk_add mk_neg)
open RingEquiv (apply_symm_apply ofRingHom)
open RingHom (injective_iff_ker_eq_bot)
open RingQuot (mkRingHom mkRingHom_rel)
open Submodule (ker_mkQ liftQ mem_inf mem_map mem_top mkQ mkQ_surjective range_subtype span
  span_induction subset_span subtype_apply)
open Sum (inr)
open TensorProduct (add_tmul smul_tmul sum_tmul tmul tmul_add tmul_zero zero_tmul)
open UniqueFactorizationMonoid (toGCDMonoid)
private abbrev gq := AddCommGroup
private abbrev gr := Module
private abbrev gs := Polynomial
private abbrev gu := tensorRingIota0
private abbrev gv := bimodTmul
private abbrev gw := SMulCommClass
private abbrev gx := tensorRingIota1
private abbrev gy := EndoBimodule
private abbrev gz := TensorRing
private abbrev gA := SkewPoly
private abbrev gB := Projective
private abbrev gC := LeftProjDimLE
private abbrev gD := LeftGlobalDimLE
private abbrev gE := FinitePresentation
private abbrev gF := IsGradedRightCoherentTensorRing
private abbrev gG := PolyExt
private abbrev gH := MvPolynomial
private abbrev gI := Finset
private abbrev gJ := IsLeftStablyRegularCoherentRing
private abbrev gK := RightGlobalDimLE
private abbrev gL := IsRightStablyCoherentRing
private abbrev gM := Submodule
private abbrev gN := ExactRightGlobalDim
private abbrev gO := AddMonoidAlgebra
private abbrev gP := ExactLeftGlobalDim
private abbrev gQ := coordProjEndo
private abbrev gS := CommRing
private abbrev gT := CurveRankTwoBimodule
private abbrev gU := TensorProduct
private abbrev gV := IsLeftStablyCoherentRing
private abbrev gW := nonZeroDivisors
private abbrev gX := IsRightStablyRegularCoherentRing
private abbrev gY := IsRegularCoherentRing
private abbrev gZ := IsDomain
private abbrev h4 := Field
private abbrev h5 := Ideal
private lemma h9 {α : Sort*} {p : α → Prop} (h : ∃ x, p x) : p (Classical.choose h) :=
  Classical.choose_spec h
private lemma hZ {F α β : Sort*} [FunLike F α β] {f g : F} (h : f = g) (x : α) : f x = g x :=
  DFunLike.congr_fun h x
private abbrev i0 {α β : Sort*} {a b : α} (f : α → β) (h : a = b) := congrArg f h
private abbrev i1 {α β γ : Sort*} {a₁ a₂ : α} {b₁ b₂ : β} (f : α → β → γ) (h₁ : a₁ = a₂) (h₂ : b₁ =
  b₂) := congrArg₂ f h₁ h₂
private lemma i2 {α} {x y : αᵐᵒᵖ} (h : unop x = unop y) : x = y := unop_injective h
private lemma i3 {α} {p : α → Prop} {a b : Subtype p} (h : a.1 = b.1) : a = b := Subtype.ext h
private lemma i4 {α} {p : α → Prop} : Injective (@Subtype.val α p) := Subtype.val_injective
private lemma i8 {α M} [Zero M] {f g : α →₀ M} (h : ∀ a, f a = g a) : f = g := Finsupp.ext h
private lemma ia {A B} [AddZeroClass A] [AddZeroClass B] {f g : A →+ B} (h : ∀ x, f x = g x) : f = g
  := AddMonoidHom.ext h
private lemma ib {R S} [NonAssocSemiring R] [NonAssocSemiring S] {f g : R →+* S} (h : ∀ x, f x = g
  x) : f = g := RingHom.ext h
private abbrev ii {R M} [Semiring R] [AddCommMonoid M] [Module R M] : M →ₗ[R] M := LinearMap.id
private lemma io {R M} [Semiring R] [AddCommMonoid M] [Module R M] {s : Set M} : s ⊆ Submodule.span
  R s := subset_span
private abbrev ip (R M) [Semiring R] [AddCommMonoid M] [Module R M] := Module.Finite R M
private abbrev iq := Finset.range
private lemma iu {α β} [AddCommMonoid β] [DecidableEq α] {a : α} {s : Finset α} {f : α → β} (h : a ∉
  s) : ∑ x ∈ insert a s, f x = f a + ∑ x ∈ s, f x := sum_insert h
private lemma iv {α β} [AddCommMonoid β] {s : Finset α} {f g : α → β} : ∑ x ∈ s, (f x + g x) = ∑ x ∈
  s, f x + ∑ x ∈ s, g x := sum_add_distrib
private abbrev iE (R A) [CommSemiring R] [Semiring A] [Algebra R A] := algebraMap R A
variable {a0 a1 a2 a3 a4 a6 a7 a8 a9 aa : Type u} [Ring a0] [AddCommGroup a1]
  [Module a0 a1] [Module a0ᵐᵒᵖ a1] [SMulCommClass a0 a0ᵐᵒᵖ a1] [Ring a2] [AddCommGroup a3]
  [Module a2 a3] [Module a2ᵐᵒᵖ a3] [Ring a4]
  [CommRing a6] [Field a7] [Ring a8] [Ring a9] [AddCommGroup aa] [Module a0ᵐᵒᵖ aa]
  {a5 : Type u} [CommRing a5] [IsNoetherianRing a5] {ab : a0 →+* a0} {ac : a5 →+* a5}
  (ad ae af ah ai ak : Type u) [Ring ad] [AddCommGroup ae] [Module ad ae]
  [Module adᵐᵒᵖ ae] [SMulCommClass ad adᵐᵒᵖ ae] [Ring af] [AddCommGroup ah]
  [Module af ah] [Module afᵐᵒᵖ ah] [Ring ai] [Field ak]
private def bK {q : ℕ} (f : Fin q → a4) :
 gM a4 (Fin q->a4) where
 carrier:={a | (∑ j:Fin q,a j*f j)=0}
 add_mem' {a b} ha hb:=by
  change(∑ j:Fin q,a j*f j)=0 at ha;change(∑ j:Fin q,b j*f j)=0 at hb;simp[add_mul,iv,ha,hb]
 zero_mem':=by simp
 smul_mem' c {a} ha:=by change(∑ j:Fin q,a j*f j)=0 at ha;simp[mul_assoc,←mul_sum,ha]
private def d6 (x : a4) : h5 a4 where
 carrier:={a | a*x=0}
 add_mem' {a b} ha hb:=by change a*x=0 at ha;change b*x=0 at hb;simp[add_mul,ha,hb]
 zero_mem':=zero_mul x
 smul_mem' c {a} ha:=by change a*x=0 at ha;simp[smul_eq_mul,mul_assoc,ha]
private def cK {M : Type u} [gq M] [gr a4 M]
 {q : ℕ} (f : Fin q → M) : (Fin q->a4) →ₗ[a4] M where
 toFun a:=∑ j:Fin q,a j•f j
 map_add' a b:=by simp[add_smul,iv]
 map_smul' c a:=by simp[mul_smul,Finset.smul_sum]
private lemma ch {M : Type u} [gq M] [gr a4 M]
 {q : ℕ} (f : Fin q → M) :
 range (cK f)=span a4 (Set.range f):=by
 apply le_antisymm
 · rintro _ ⟨a,rfl⟩
   change(∑ j:Fin q,a j•f j)∈_;exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (io (Set.mem_range_self j))
 · rw[Submodule.span_le]
   rintro _ ⟨j,rfl⟩
   classical
   exact⟨fun i:Fin q=>if i=j then (1:a4) else 0,by
    change(∑ i:Fin q,(if i=j then (1:a4) else 0)•f i)=f j;simp⟩
private lemma cj {M : Type u} [gq M]
 [gr a4 M] (N : gM a4 M) :
 N.FG↔∃(q:ℕ) (f:Fin q->M),span a4 (Set.range f)=N:=by
 constructor
 · rintro⟨s,rfl⟩
   let e:=s.equivFin;refine⟨s.card,fun j=>(e.symm j).1,?_⟩
   have b:Set.range (fun j:Fin s.card=>(e.symm j).1)=(s:Set M):=by
    ext x
    constructor
    · rintro⟨j,rfl⟩;exact(e.symm j).2
    · intro a;exact⟨e ⟨x,a⟩,by simp⟩
   rw[b]
 · rintro⟨q,f,rfl⟩
   classical
   refine⟨Finset.univ.image f,?_⟩
   simp
private lemma bm :
 IsLeftCoherentRing ai↔∀(q:ℕ) (f:Fin q->ai),(bK f).FG:=by
 constructor
 · intro e q f;let I:h5 ai:=span ai (Set.range f);have g:I.FG:=(cj I).2 ⟨q,f,rfl⟩
   have:gE ai I:=e I g
   let p:(Fin q->ai) →ₗ[ai] I :=(cK f).codRestrict I fun a=>by
     change cK f a∈span ai (Set.range f);rw[←ch f];exact⟨a,rfl⟩
   have d:Surjective p:=by
    rintro⟨x,c⟩
    change x∈span ai (Set.range f) at c;rw[←ch f] at c;rcases c with⟨a,rfl⟩
    exact⟨a,rfl⟩
   have b:ker p=bK f:=by ext a;simp[p,cK,bK,smul_eq_mul]
   rw[←b];exact FinitePresentation.fg_ker p d
 · intro e I g;rcases(cj I).1 g with⟨q,f,h⟩
   let p:(Fin q->ai) →ₗ[ai] I :=(cK f).codRestrict I fun a=>by rw[←h,←ch f];exact⟨a,rfl⟩
   have d:Surjective p:=by
    rintro⟨x,c⟩
    rw[←h,←ch f] at c;rcases c with⟨a,rfl⟩
    exact⟨a,rfl⟩
   have b:ker p=bK f:=by ext a;simp[p,cK,bK,smul_eq_mul]
   refine Module.finitePresentation_of_surjective p d ?_
   rw[b];exact e q f
private lemma dQ {q : ℕ} (f : Fin q → a4) :
 rightSyzygySubmodule f=bK (fun j=>op (f j)):=by
 ext g
 change(∑ j:Fin q,f j*unop (g j))=0 ↔(∑ j:Fin q,g j*op (f j))=0;rw[←op_inj,op_zero]
 change MulOpposite.opAddEquiv (∑ j:Fin q,f j*unop (g j))=0↔_;rw[map_sum];simp[op_mul]
private lemma cd :
 IsRightCoherentRing ai↔∀(q:ℕ) (f:Fin q->ai),(rightSyzygySubmodule f).FG:=by
 rw[IsRightCoherentRing,bm]
 constructor
 · intro h q f;rw[dQ];exact h q _
 · intro h q f;have:=h q (fun j=>unop (f j));rwa[dQ] at this
private lemma dh {S : Type u} [Ring S] (l : IsLeftCoherentRing S) :
 ∀(q:ℕ) (N:gM S (Fin q->S)),N.FG->gE S N
 | 0,N,_=>inferInstance
 | q+1,N,hN=>by
  let π:(Fin (q+1)->S) →ₗ[S] S:=LinearMap.proj (last q);let I:h5 S:=N.map π
  have hI_fg:I.FG:=hN.map π;have:gE S I:=l I hI_fg;have:ip S N:=Module.Finite.iff_fg.2 hN
  let p:N →ₗ[S] I:=(π.comp N.subtype).codRestrict I fun x=>⟨x.1,x.2,rfl⟩
  have hp:Surjective p:=by
   rintro⟨y,x,n,rfl⟩
   exact⟨⟨x,n⟩,rfl⟩
  have g:(ker p).FG:=FinitePresentation.fg_ker p hp
  let m:(Fin q->S) →ₗ[S] (Fin (q+1)->S) :=⟨⟨fun a=>snoc a 0,fun a b=>by
     ext i;refine lastCases ?_ (fun j=>?_) i <;> simp⟩,
    fun c a=>by
     ext i;refine lastCases ?_ (fun j=>?_) i <;> simp⟩
  let h:ker p →ₗ[S] (Fin q->S) :=⟨⟨fun x j=>x.1.1 (castSucc j),fun _ _=>rfl⟩,fun _ _=>rfl⟩
  have f:Injective h:=by
   intro x y k;apply i3;apply i3;ext i
   refine lastCases ?_ (fun j=>congrFun k j) i
   have hx0:x.1.1 (last q)=0:=i0 Subtype.val x.2;have hy0:y.1.1 (last q)=0:=i0 Subtype.val y.2
   exact hx0.trans hy0.symm
  let a7:gM S (Fin q->S):=range h;have:ip S (ker p):=Module.Finite.iff_fg.2 g
  have d:a7.FG:=by change(range h).FG;rw[←Submodule.map_top];exact Module.Finite.fg_top.map h
  have e:gE S a7:=dh l q a7 d;let _:=e
  have:gE S (ker p) :=FinitePresentation.of_equiv (R:=S) (M:=a7) (N:=ker p)
    (LinearEquiv.ofInjective h f).symm
  exact Module.finitePresentation_of_ker p hp
private lemma el {S : Type u} [Ring S] (r : IsLeftCoherentRing S)
 {M : Type u} [gq M] [gr S M] [gE S M] (N : gM S M) (v : N.FG) : gE S N:=by
 rcases(cj (⊤ : gM S M)).1 Module.Finite.fg_top with⟨q,f,t⟩
 let p:(Fin q->S) →ₗ[S] M:=cK f;have j:Surjective p:=by rw[←range_eq_top,ch,t]
 have b:(ker p).FG:=FinitePresentation.fg_ker p j;let P:gM S (Fin q->S):=N.comap p
 have d:P.FG:=by
  apply Submodule.fg_of_fg_map_of_fg_inf_ker p
  · rwa[Submodule.map_comap_eq_of_surjective j]
  · rw[show P⊓ker p=ker p from inf_eq_right.2 fun x i=>by
      change p x∈N;rw[LinearMap.mem_ker.1 i];exact N.zero_mem]
    exact b
 have:gE S P:=dh r q P d;let a:P →ₗ[S] N:=(p.comp P.subtype).codRestrict N fun x=>x.2
 have c:Surjective a:=by
  rintro⟨y,k⟩
  rcases j y with⟨x,rfl⟩
  exact⟨⟨x,k⟩,rfl⟩
 have e:(ker a).FG:=by
  rcases b with⟨s,n⟩
  have o:∀ x∈s,x∈P:=fun x i=>by
   have:x∈ker p:=n▸io i;change p x∈N;rw[LinearMap.mem_ker.1 this];exact N.zero_mem
  let g:ker p →ₗ[S] P :=(ker p).subtype.codRestrict P fun x=>by
    change p x∈N;rw[x.2];exact N.zero_mem
  have l:ker a=range g:=by
   ext ⟨x,i⟩
   constructor
   · intro h;exact⟨⟨x,i0 Subtype.val h⟩,rfl⟩
   · rintro⟨⟨y,k⟩,h⟩
     have m:y=x:=i0 Subtype.val h;exact i3 (m▸k)
  rw[l,←Submodule.map_top];have:ip S (ker p):=Module.Finite.iff_fg.2 ⟨s,n⟩
  exact Module.Finite.fg_top.map g
 exact Module.finitePresentation_of_surjective a c e
private lemma eu :
 IsLeftCoherentRing ai ↔ (∀ I J:h5 ai,I.FG->J.FG->(I⊓J).FG) ∧(∀ x:ai,(d6 x).FG):=by
 constructor
 · intro H;refine⟨fun I J W V=>?_,fun x=>?_⟩
   · have:gE ai I:=H I W;have:gE ai J:=H J V;have:gE ai (I⊔J:h5 ai):=H (I⊔J) (Submodule.FG.sup W V)
     let t:I×J →ₗ[ai] (I⊔J:h5 ai) :=⟨⟨fun p=>⟨p.1.1-p.2.1,
       sub_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩,
       fun p q=>by ext;simp;abel⟩,fun c p=>by ext;simp[mul_sub]⟩
     have M:Surjective t:=by
      rintro⟨z,Y⟩
      rcases Submodule.mem_sup.1 Y with⟨a,o,b,A,rfl⟩
      exact⟨(⟨a,o⟩,⟨-b,neg_mem A⟩),by ext;simp[t]⟩
     have G:(ker t).FG:=FinitePresentation.fg_ker t M;have:ip ai (ker t):=Module.Finite.iff_fg.2 G
     let U:ker t →ₗ[ai] ai:=I.subtype.comp ((LinearMap.fst ai I J).comp (ker t).subtype)
     have L:range U=I⊓J:=by
      ext z
      simp only[mem_range,U,LinearMap.comp_apply,Submodule.coe_subtype,LinearMap.fst_apply,mem_inf]
      constructor
      · rintro⟨⟨⟨⟨a,o⟩,⟨b,A⟩⟩,h⟩,rfl⟩
        have P:a=b:=sub_eq_zero.1 (i0 Subtype.val h);exact⟨o,P▸A⟩
      · rintro⟨O,K⟩
        exact⟨⟨(⟨z,O⟩,⟨z,K⟩),by ext;simp[t]⟩,rfl⟩
     rw[←L,←Submodule.map_top];exact Module.Finite.fg_top.map U
   · have Z:=(bm ai).1 H 1 (fun _=>x);have:ip ai (bK (fun _:Fin 1=>x)):=Module.Finite.iff_fg.2 Z
     let k:bK (fun _:Fin 1=>x) →ₗ[ai] ai :=(LinearMap.proj 0).comp (bK _).subtype
     have N:range k=d6 x:=by
      ext a
      refine⟨?_,?_⟩
      · rintro⟨⟨g,hg⟩,rfl⟩
        change g 0*x=0;simpa[bK] using hg
      · intro o;have n:a*x=0:=o;exact⟨⟨fun _=>a,by change(∑ _:Fin 1,a*x)=0;simpa using n⟩,rfl⟩
     rw[←N,←Submodule.map_top];exact Module.Finite.fg_top.map k
 · rintro⟨B,F⟩
   rw[bm];intro q
   induction q with
   | zero =>
    intro f;have:bK f = ⊤ := by ext a;simp[bK]
    rw[this];exact Module.Finite.fg_top
   | succ q ih =>
    intro f;let x:=f (last q);let d:Fin q->ai:=fun j=>f (castSucc j);let I:h5 ai:=Ideal.span {x}
    let J:h5 ai:=span ai (Set.range d)
    have S:(I⊓J).FG :=B I J (Submodule.fg_span_singleton x) ((cj J).2 ⟨q,d,rfl⟩)
    let k:(Fin (q+1)->ai) →ₗ[ai] ai:=LinearMap.proj (last q)
    let e:ai →ₗ[ai] ai:=LinearMap.mulRight ai x
    have E:((bK f).map k).map e=I⊓J:=by
     ext z
     simp only[mem_map,k,proj_apply,e,LinearMap.mulRight_apply,mem_inf]
     constructor
     · rintro⟨r,⟨a,o,rfl⟩,rfl⟩
       have n:(∑ i:Fin (q+1),a i*f i)=0:=o
       have l:(∑ j:Fin q,a (castSucc j)*d j)+a (last q)*x=0:=by
        simpa[Fin.sum_univ_castSucc,d,x] using n
       refine⟨Ideal.mem_span_singleton'.2 ⟨a (last q),rfl⟩,?_⟩
       have w:a (last q)*x=∑ j:Fin q,(-a (castSucc j))*d j:=by
        have:=eq_neg_of_add_eq_zero_right l;simp[this,sum_neg_distrib]
       change a (last q)*x∈span ai (Set.range d);rw[w];exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (io (Set.mem_range_self j))
     · rintro⟨Q,u⟩
       rcases Ideal.mem_span_singleton'.1 Q with⟨r,rfl⟩
       change r*x∈span ai (Set.range d) at u;rw[←ch d] at u;rcases u with⟨b,A⟩
       refine⟨r,⟨snoc (α:=fun _=>ai) (-b) r,?_,by simp⟩,rfl⟩
       change(∑ i:Fin (q+1),snoc (α:=fun _=>ai) (-b) r i*f i)=0
       rw[Fin.sum_univ_castSucc];have v:(∑ j:Fin q,b j*d j)=r*x:=by simpa[cK,smul_eq_mul] using A
       simp[d,x,←v]
    have s:((bK f).map k).FG:=by
     apply Submodule.fg_of_fg_map_of_fg_inf_ker e
     · rw[E];exact S
     · have m:ker e=d6 x:=rfl
       have T:d6 x≤(bK f).map k:=by
        intro r hr;refine⟨snoc (α:=fun _=>ai) (0:Fin q->ai) r,?_,by simp[k]⟩
        change(∑ i:Fin (q+1),snoc (α:=fun _=>ai) (0:Fin q->ai) r i*f i)=0
        rw[Fin.sum_univ_castSucc];have R:r*x=0:=hr;simpa[x] using R
       rw[m,inf_eq_right.2 T];exact F x
    apply Submodule.fg_of_fg_map_of_fg_inf_ker k
    · exact s
    · let y:(Fin q->ai) →ₗ[ai] (Fin (q+1)->ai) :=⟨⟨fun b=>snoc b 0,fun a b=>by
         ext i;refine lastCases ?_ (fun j=>?_) i <;> simp⟩,
        fun c a=>by
         ext i;refine lastCases ?_ (fun j=>?_) i <;> simp⟩
      have w:bK f⊓ker k=(bK d).map y:=by
       ext a
       simp only[mem_inf,LinearMap.mem_ker,k,proj_apply,mem_map,y,LinearMap.coe_mk,AddHom.coe_mk]
       constructor
       · rintro⟨o,D⟩
         refine⟨fun j=>a (castSucc j),?_,?_⟩
         · change(∑ j:Fin q,a (castSucc j)*d j)=0;have n:(∑ i:Fin (q+1),a i*f i)=0:=o
           have l:(∑ j:Fin q,a (castSucc j)*d j)+a (last q)*x=0:=by
            simpa[Fin.sum_univ_castSucc,d,x] using n
           simpa[D] using l
         · ext i;refine lastCases ?_ (fun j=>?_) i <;> simp[D]
       · rintro⟨b,A,rfl⟩
         refine⟨?_,by simp⟩
         change(∑ i:Fin (q+1),snoc (α:=fun _=>ai) b 0 i*f i)=0
         rw[Fin.sum_univ_castSucc];have v:(∑ j:Fin q,b j*d j)=0:=A;simpa[d] using v
      rw[w];exact(ih d).map y
private lemma dF (S : Type u) [Ring S] [IsNoetherianRing S] :
 IsLeftCoherentRing S :=
 fun I _=>by have:ip S I:=inferInstance;exact Module.finitePresentation_of_finite S I
private lemma bD (R : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] [gr Rᵐᵒᵖ M] (h : IsRightCoherentRing (gz R M)) :
 gF R M :=
 fun q _ f _=>(cd (gz R M)).1 h q f
private lemma fe {S : Type u} [Ring S]
 {M e d m l : Type u} [gq M] [gr S M] [gq e] [gr S e] [gq d] [gr S d]
 [gq m] [gr S m] [gq l] [gr S l] [gB S e] [gB S d]
 (j : m →ₗ[S] e) (p₁ : e →ₗ[S] M) (x : Injective j) (D : Surjective p₁) (n : range j = ker p₁)
 (k : l →ₗ[S] d) (p₂ : d →ₗ[S] M) (F : Injective k) (w : Surjective p₂) (o : range k = ker p₂) :
 Nonempty ((m×d) ≃ₗ[S] (l×e)):=by
 rcases projective_lifting_property p₁ p₂ D with⟨g,O⟩
 have v:∀ i:d,p₁ (g i)=p₂ i:=fun i=>LinearMap.congr_fun O i
 let E:gM S (e×d) :=ker (p₁.comp (LinearMap.fst S e d)-p₂.comp (LinearMap.snd S e d))
 let s:(m×d) →ₗ[S] E :=⟨⟨fun q=>⟨(j q.1+g q.2,q.2),by
   have hi:p₁ (j q.1)=0:=LinearMap.mem_ker.1 (n▸⟨q.1,rfl⟩);simp[E,hi,v]⟩,
   fun a b=>i3 (Prod.ext (by simp;abel) rfl)⟩,fun c a=>i3 (Prod.ext (by simp) rfl)⟩
 have e₁:(m×d) ≃ₗ[S] E :=ofBijective s
   ⟨fun a b h=>by
    have I:a.2=b.2:=i0 (fun z:E=>z.1.2) h;have H:j a.1+g a.2=j b.1+g b.2:=i0 (fun z:E=>z.1.1) h
    rw[I] at H;exact Prod.ext (x (add_right_cancel H)) I,
    fun⟨⟨f,i⟩,N⟩=>by
     have y:p₁ f=p₂ i:=sub_eq_zero.1 N
     have p:f-g i∈range j:=by rw[n,LinearMap.mem_ker,map_sub,y,v,sub_self]
     rcases p with⟨J,A⟩
     exact⟨(J,i),i3 (Prod.ext (by simp[s,A]) rfl)⟩⟩
 rcases projective_lifting_property p₂ p₁ w with⟨G,L⟩
 have r:∀ f:e,p₂ (G f)=p₁ f:=fun f=>LinearMap.congr_fun L f
 let t:(l×e) →ₗ[S] E :=⟨⟨fun q=>⟨(q.2,k q.1+G q.2),by
   have hi:p₂ (k q.1)=0:=LinearMap.mem_ker.1 (o▸⟨q.1,rfl⟩);simp[E,hi,r]⟩,
   fun a b=>i3 (Prod.ext rfl (by simp;abel))⟩,fun c a=>i3 (Prod.ext rfl (by simp))⟩
 have e₂:(l×e) ≃ₗ[S] E :=ofBijective t
   ⟨fun a b h=>by
    have I:a.2=b.2:=i0 (fun z:E=>z.1.1) h;have H:k a.1+G a.2=k b.1+G b.2:=i0 (fun z:E=>z.1.2) h
    rw[I] at H;exact Prod.ext (F (add_right_cancel H)) I,
    fun⟨⟨f,i⟩,N⟩=>by
     have y:p₁ f=p₂ i:=sub_eq_zero.1 N
     have p:i-G f∈range k:=by rw[o,LinearMap.mem_ker,map_sub,←y,r,sub_self]
     rcases p with⟨K,B⟩
     exact⟨(K,f),i3 (Prod.ext rfl (by simp[t,B]))⟩⟩
 exact⟨e₁.trans e₂.symm⟩
private lemma cV (M : Type u) [gq M] [gr ai M] :
 Surjective (linearCombination ai (id:M->M)):=fun m =>
 ⟨Finsupp.single m 1,by simp⟩
private lemma e5 {S : Type u} [Ring S] :
 ∀{n:ℕ} {M N:Type u} [gq M] [gr S M] [gq N] [gr S N], (M ≃ₗ[S] N)->gC S n M->gC S n N
 | 0,M,N,_,_,_,_,e,h=>by
  cases h with
  | zero _ hP=>let _:=hP;exact .zero N (Projective.of_equiv e)
 | n+1,M,N,_,_,_,_,e,h=>by
  cases h with
  | succ _ P K i p hP hi hp hex hK =>
  exact
  .succ N P K i (e.toLinearMap.comp p) hP hi (e.surjective.comp hp) (by rw[hex];ext x;simp) hK
private lemma dT {S : Type u} [Ring S] :
 ∀{n:ℕ} {M:Type u} [gq M] [gr S M], gC S n M->gC S (n+1) M
 | 0,M,_,_,h=>by
  cases h with
  | zero _ hP =>
   exact .succ M M (⊥ : gM S M) (⊥ : gM S M).subtype ii hP
    i4 Function.surjective_id
    (by ext x;simp) (.zero _ (Projective.of_lifting_property fun _ _ _ =>
     ⟨0,by ext x;rw[Subsingleton.elim x 0];simp⟩))
 | n+1,M,_,_,h=>by
  cases h with
  | succ _ P K i p hP hi hp hex hK =>
  exact
  .succ M P K i p hP hi hp hex (dT hK)
private lemma eI {m n : ℕ} (a : m ≤ n)
 {M : Type u} [gq M] [gr a4 M] (h : gC a4 m M) :
 gC a4 n M:=by
 induction a with
 | refl=>exact h
 | step _ ih=>exact dT ih
private lemma dA (n : ℕ)
 (P : Type u) [gq P] [gr a4 P] [hP : gB a4 P] :
 gC a4 n P :=
 eI (zero_le n) (.zero P hP)
private lemma e2 {S : Type u} [Ring S] :
 ∀{n:ℕ} {a b:Type u} [gq a] [gr S a]
  [gq b] [gr S b],
  gC S n a->gC S n b->gC S n (a×b)
 | 0,a,b,_,_,_,_,c,d=>by
  cases c with
  | zero _ hP₁ =>
   cases d with
   | zero _ hP₂ =>let _:=hP₁;let _:=hP₂;exact .zero (a×b) inferInstance
 | n+1,a,b,_,_,_,_,c,d=>by
  cases c with
  | succ _ e f i₁ p₁ hP₁ hi₁ hp₁ hex₁ hK₁ =>
  cases d with
  | succ _ g h i j hP₂ hi₂ hp₂ hex₂ hK₂ =>
  exact
  .succ (a×b) (e×g) (f×h) (i₁.prodMap i) (p₁.prodMap j)
   (by let _:=hP₁;let _:=hP₂;exact inferInstance) (hi₁.prodMap hi₂) (hp₁.prodMap hp₂)
   (by
    ext ⟨k,l⟩
    simp[←hex₁,←hex₂])
   (e2 hK₁ hK₂)
private lemma dU {S : Type u} [Ring S] :
 ∀{n:ℕ} {A B:Type u} [gq A] [gr S A] [gq B] [gr S B]
  (s:A →ₗ[S] B) (r:B →ₗ[S] A),(∀ a,r (s a)=a) ->
  gC S n B->gC S n A
 | 0,A,B,_,_,_,_,s,r,hsr,hB=>by
  cases hB with
  | zero _ hPB =>let _:=hPB;exact .zero A (Projective.of_split s r (LinearMap.ext hsr))
 | n+1,A,B,_,_,_,_,s,r,hsr,hB=>by
  cases hB with
  | succ _ P K i p hP hi hp hex hK =>
  let pA:=linearCombination S (id:A->A);let KA:=ker pA;let C₉:=ker r
  let pC:=linearCombination S (id:C₉->C₉);let KC:=ker pC
  have eB:(A×C₉) ≃ₗ[S] B :=ofBijective
    ⟨⟨fun q=>s q.1+q.2.1,fun x y=>by simp;abel⟩,fun c x=>by simp⟩
    ⟨fun⟨x₁,x₂⟩ ⟨y₁,y₂⟩ h=>by
     have h1:x₁=y₁:=by have:=i0 r h;simpa[hsr,x₂.2,y₂.2] using this
     subst h1;have o:s x₁+x₂.1=s x₁+y₂.1:=h;exact Prod.ext rfl (i3 (add_left_cancel o)),
     fun b=>⟨(r b,⟨b-s (r b),by rw[LinearMap.mem_ker,map_sub,hsr,sub_self]⟩),add_sub_cancel _ _⟩⟩
  let e:((A →₀ S)×(C₉ →₀ S)) →ₗ[S] B:=eB.toLinearMap.comp (pA.prodMap pC)
  let d:(KA×KC) →ₗ[S] ((A →₀ S)×(C₉ →₀ S)):=KA.subtype.prodMap KC.subtype
  have j:Surjective e :=eB.surjective.comp ((cV S A).prodMap (cV S C₉))
  have g:Injective d :=Subtype.val_injective.prodMap i4
  have f:range d=ker e:=by
   ext ⟨u,v⟩
   simp[d,e,KA,KC]
  let _:=hP;rcases @fe S _ B ((A →₀ S)×(C₉ →₀ S)) P (KA×KC) K _ _ _ _ _ _ _ _ _ _
   inferInstance hP d e g j f i p hi hp hex with⟨eS⟩
  have l:gC S n (K×((A →₀ S)×(C₉ →₀ S))) :=e2 hK (dA n _);have k:gC S n ((KA×KC)×P) :=e5 eS.symm l
  have m:gC S n KA :=dU
    ((inl S (KA×KC) P).comp (inl S KA KC))
    ((LinearMap.fst S KA KC).comp (LinearMap.fst S (KA×KC) P))
    (fun _=>rfl) k
  exact .succ A (A →₀ S) KA KA.subtype pA inferInstance i4 (cV S A) (range_subtype KA) m
private lemma ce {S : Type u} [Ring S] {n : ℕ}
 {M P K : Type u} [gq M] [gr S M] [gq P] [gr S P] [gq K] [gr S K] [hP : gB S P]
 (i : K →ₗ[S] P) (p : P →ₗ[S] M) (hi : Injective i) (j : Surjective p) (c : range i = ker p) :
 gC S (n+1) M↔gC S n K:=by
 refine⟨fun h=>?_,fun h => .succ M P K i p hP hi j c h⟩
 cases h with
 | succ _ k o l m d f g b e =>
  let _:=d;rcases fe i p hi j c l m f g b with⟨eS⟩
  have a:gC S n (o×P) :=e2 e (dA n P);exact dU (inl S K k) (LinearMap.fst S K k)
   (fun _=>rfl) (e5 eS.symm a)
private lemma dB {S : Type u} [Ring S] :
 ∀{n:ℕ} {A B c:Type u} [gq A] [gr S A] [gq B] [gr S B]
  [gq c] [gr S c] (i:A →ₗ[S] B) (p:B →ₗ[S] c),
  Injective i->Surjective p->range i=ker p ->
  gC S n A->gC S n B->gC S (n+1) c
 | 0,A,B,c,_,_,_,_,_,_,i,p,hi,hp,hex,hA,hB=>by
  cases hA with
  | zero _ hPA =>
   cases hB with
   | zero _ hPB=>exact .succ c B A i p hPB hi hp hex (.zero A hPA)
 | n+1,A,B,c,_,_,_,_,_,_,i,p,hi,hp,hex,hA,hB=>by
  let pA:=linearCombination S (id:A->A);let pC:=linearCombination S (id:c->c)
  have hpA:Surjective pA:=cV S A;have hpC:Surjective pC:=cV S c
  rcases projective_lifting_property p pC hp with⟨g,hg⟩
  have hpg:∀ z,p (g z)=pC z:=fun z=>LinearMap.congr_fun hg z
  let pB:((A →₀ S)×(c →₀ S)) →ₗ[S] B :=(i.comp pA).coprod g
  have hpB:Surjective pB:=by
   intro b;rcases hpC (p b) with⟨z,e⟩
   have d:b-g z∈range i:=by rw[hex,LinearMap.mem_ker,map_sub,hpg,e,sub_self]
   rcases d with⟨a,k⟩
   rcases hpA a with⟨y,rfl⟩
   exact⟨(y,z),by simp[pB,k]⟩
  let KA:=ker pA;let KB:=ker pB;let KC:=ker pC
  let r:KA →ₗ[S] KB :=((inl S (A →₀ S) (c →₀ S)).comp KA.subtype).codRestrict KB fun y=>by
    change i (pA y.1)+g 0=0;have G:pA y.1=0:=y.2;simp[G]
  let t:KB →ₗ[S] KC :=((LinearMap.snd S (A →₀ S) (c →₀ S)).comp KB.subtype).codRestrict KC fun q=>by
    have o:i (pA q.1.1)+g q.1.2=0:=q.2;have:=i0 p o
    have v:p (i (pA q.1.1))=0:=LinearMap.mem_ker.1 (hex▸⟨pA q.1.1,rfl⟩);change pC q.1.2=0
    simpa[v,hpg] using this
  have s:Injective r:=fun x y h =>i3 (i0 (fun z:KB=>z.1.1) h)
  have F:Surjective t:=by
   intro z;have e:pC z.1=0:=z.2
   have d:-g z.1∈range i:=by rw[hex,LinearMap.mem_ker,map_neg,hpg,e,neg_zero]
   rcases d with⟨a,k⟩
   rcases hpA a with⟨y,rfl⟩
   exact⟨⟨(y,z.1),by change i (pA y)+g z.1=0;rw[k,neg_add_cancel]⟩,i3 rfl⟩
  have f:range r=ker t:=by
   ext ⟨⟨y,z⟩,o⟩
   refine⟨fun⟨x,H⟩=>i3 (i0 (fun w:KB=>w.1.2) H).symm,fun e=>?_⟩
   have l:z=0:=i0 Subtype.val e;subst l;have E:i (pA y)+g 0=0:=o
   exact⟨⟨y,hi (by simpa using E)⟩,i3 (Prod.ext rfl rfl)⟩
  have D:gC S n KA :=(ce KA.subtype pA i4 hpA (range_subtype KA)).1 hA
  have j:gC S n KB :=(ce KB.subtype pB i4 hpB (range_subtype KB)).1 hB
  have m:gC S (n+1) KC :=dB r t s F f D j
  exact .succ c (c →₀ S) KC KC.subtype pC inferInstance i4 hpC (range_subtype KC) m
private lemma cr {S : Type u} [Ring S]
 (d : IsLeftCoherentRing S) :
 ∀{n:ℕ} (M:Type u) [gq M] [gr S M], gE S M->gC S n M->HasFGLeftProjRes S n M
 | 0,M,_,_,hfp,h=>by
  cases h with
  | zero _ hP=>let _:=hfp;exact .zero M inferInstance hP
 | n+1,M,_,_,hfp,hpd=>by
  let _:=hfp;rcases(cj (⊤ : gM S M)).1 Module.Finite.fg_top with⟨q,f,hf⟩
  let p:(Fin q->S) →ₗ[S] M:=cK f;have hp:Surjective p:=by rw[←range_eq_top,ch,hf]
  let K:=ker p;have c:K.FG:=FinitePresentation.fg_ker p hp;have b:gE S K:=dh d q K c
  have a:gC S n K :=(ce K.subtype p i4 hp (range_subtype K)).1 hpd
  exact .succ M (Fin q->S) K K.subtype p inferInstance inferInstance
   i4 hp (range_subtype K)
   (cr d K b a)
private lemma ax {g : ℕ}
 (hS : IsLeftCoherentRing a4) (hg : gD a4 g) :
 IsLeftRegularCoherentRing a4 :=
 ⟨hS,fun M _ _ hfp=>⟨g,cr hS M hfp (hg M)⟩⟩
private lemma ck {g h : ℕ} (hgh : g ≤ h)
 (hg : gD a4 g) : gD a4 h :=
 fun M _ _=>eI hgh (hg M)
private def cp (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] {A : Type u} [gq A] (f : N →+ M →+ A)
 (hbal : ∀ (r : R) (n : N) (m : M), f (op r • n) m = f n (r • m)) :
 BimodTensor R N M →+ A :=
 QuotientAddGroup.lift (bimodTensorKer R N M)
  (lift fun p:N×M=>f p.1 p.2)
  (fun z hz=>by
   refine closure_induction (p:=fun x _=>(lift fun p:N×M=>f p.1 p.2) x=0) ?_ ?_ ?_ ?_ hz
   · rintro _ ((⟨a,b,m,rfl⟩ | ⟨n,c,d,rfl⟩) | ⟨r,n,m,rfl⟩)
     · simp
     · simp
     · simp[hbal]
   · exact map_zero _
   · intro x y _ _ hx hy;rw[map_add,hx,hy,add_zero]
   · intro x _ hx;rw[map_neg,hx,neg_zero])
private lemma b0 (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] {A : Type u} [gq A] (f : N →+ M →+ A)
 (a : ∀ (r : R) (n : N) (m : M), f (op r • n) m = f n (r • m)) (n : N) (m : M) :
 cp R f a (gv R n m)=f n m:=by
 exact lift_apply_of (fun p:N×M=>f p.1 p.2) (n,m)
private lemma aq
 {N : Type u} [gq N] [gr a0ᵐᵒᵖ N] {M : Type u} [gq M] [gr a0 M] {A : Type u} [gq A]
 {g₁ g₂ : BimodTensor a0 N M →+ A} (h : ∀ (n : N) (m : M), g₁ (gv a0 n m) = g₂ (gv a0 n m)) :
 g₁=g₂:=by
 refine ia fun x=>QuotientAddGroup.induction_on x fun z=>?_
 refine @FreeAbelianGroup.induction_on (N×M)
  (fun w=>g₁ (QuotientAddGroup.mk w)=g₂ (QuotientAddGroup.mk w))
  z (by simp) (fun p=>h p.1 p.2)
  (fun p c=>by rw[mk_neg,map_neg,map_neg,c])
  (fun a b e d=>by rw[mk_add,map_add,map_add,e,d])
private lemma aK (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (a b : N) (m : M) :
 gv R (a+b) m=gv R a m+gv R b m:=by
 rw[←sub_eq_zero,sub_add_eq_sub_sub];change QuotientAddGroup.mk
  (FreeAbelianGroup.of (a+b,m)-FreeAbelianGroup.of (a,m) - FreeAbelianGroup.of (b,m))=0
 rw[eq_zero_iff];exact subset_closure (Or.inl (Or.inl ⟨a,b,m,rfl⟩))
private lemma aF (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (n : N) (b a : M) :
 gv R n (b+a)=gv R n b+gv R n a:=by
 rw[←sub_eq_zero,sub_add_eq_sub_sub];change QuotientAddGroup.mk
  (FreeAbelianGroup.of (n,b+a)-FreeAbelianGroup.of (n,b) - FreeAbelianGroup.of (n,a))=0
 rw[eq_zero_iff];exact subset_closure (Or.inl (Or.inr ⟨n,b,a,rfl⟩))
private lemma bu (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (r : R) (n : N) (m : M) :
 gv R (op r•n) m=gv R n (r•m):=by
 rw[←sub_eq_zero];change QuotientAddGroup.mk
  (FreeAbelianGroup.of (op r•n,m)-FreeAbelianGroup.of (n,r•m))=0
 rw[eq_zero_iff];exact subset_closure (Or.inr ⟨r,n,m,rfl⟩)
private lemma aO (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (m : M) :
 gv R (0:N) m=0 :=
 add_left_cancel (a:=gv R (0:N) m) (by rw[←aK,add_zero,add_zero])
private lemma aH (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (n : N) :
 gv R n (0:M)=0 :=
 add_left_cancel (a:=gv R n (0:M)) (by rw[←aF,add_zero,add_zero])
private lemma eJ (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (n : N) (m : M) :
 gv R (-n) m=-gv R n m :=
 eq_neg_of_add_eq_zero_left (by rw[←aK,neg_add_cancel,aO])
private lemma dR (R : Type u) [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (n : N) (m : M) :
 gv R n (-m)=-gv R n m :=
 eq_neg_of_add_eq_zero_left (by rw[←aF,neg_add_cancel,aH])
private def co (R : Type u) [Ring R]
 (N : Type u) [gq N] [gr Rᵐᵒᵖ N] (M : Type u) [gq M] [gr R M] :
 N →+ M →+ BimodTensor R N M where
 toFun n :=⟨⟨fun m=>gv R n m,aH R n⟩,aF R n⟩
 map_zero':=ia fun m=>aO R m
 map_add' a b:=ia fun m=>aK R a b m
private def az
 {c d : Type u} [gq c] [gr a0ᵐᵒᵖ c] [gq d] [gr a0ᵐᵒᵖ d]
 {e h : Type u} [gq e] [gr a0 e] [gq h] [gr a0 h] (f : c →ₗ[a0ᵐᵒᵖ] d) (g : e →ₗ[a0] h) :
 BimodTensor a0 c e →+ BimodTensor a0 d h :=
 cp a0
  ⟨⟨fun n=>(co a0 d h (f n)).comp g.toAddMonoidHom,
   by ext m;simp[co,aO]⟩,fun a b=>by ext m;simp[co,aK]⟩
  (fun r n m=>by simp[co,bu])
private lemma aA
 {a b : Type u} [gq a] [gr a0ᵐᵒᵖ a] [gq b] [gr a0ᵐᵒᵖ b]
 {c d : Type u} [gq c] [gr a0 c] [gq d] [gr a0 d]
 (f : a →ₗ[a0ᵐᵒᵖ] b) (g : c →ₗ[a0] d) (n : a) (m : c) :
 az f g (gv a0 n m)=gv a0 (f n) (g m) :=
 b0 a0 _ _ n m
private lemma eY
 {a b c : Type u} [gq a] [gr a0ᵐᵒᵖ a] [gq b] [gr a0ᵐᵒᵖ b] [gq c] [gr a0ᵐᵒᵖ c]
 {d e f : Type u} [gq d] [gr a0 d] [gq e] [gr a0 e] [gq f] [gr a0 f]
 (f₂ : b →ₗ[a0ᵐᵒᵖ] c) (g : a →ₗ[a0ᵐᵒᵖ] b) (g₂ : e →ₗ[a0] f) (g₁ : d →ₗ[a0] e) :
 (az f₂ g₂).comp (az g g₁)=az (f₂.comp g) (g₂.comp g₁) :=
 aq fun n m=>by simp[aA]
private lemma fU
 (N : Type u) [gq N] [gr a0ᵐᵒᵖ N] (M : Type u) [gq M] [gr a0 M] :
 az (ii:N →ₗ[a0ᵐᵒᵖ] N) (ii:M →ₗ[a0] M)=AddMonoidHom.id _ :=
 aq fun n m=>by simp[aA]
private lemma bT {R : Type u} [Ring R]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (x : BimodTensor R N M) :
 ∃(k:ℕ) (n:Fin k->N) (m:Fin k->M), x=∑ i:Fin k,gv R (n i) (m i):=by
 induction x using QuotientAddGroup.induction_on with
 | H z =>
  refine @FreeAbelianGroup.induction_on (N×M)
   (fun w=>∃(k:ℕ) (n:Fin k->N) (m:Fin k->M),
    (QuotientAddGroup.mk w:BimodTensor R N M)=∑ i:Fin k,gv R (n i) (m i))
   z ⟨0,elim0,elim0,by simp⟩
   (fun p=>⟨1,fun _=>p.1,fun _=>p.2,by simp;rfl⟩)
   (fun p _=>⟨1,fun _=>-p.1,fun _=>p.2,by
    rw[mk_neg,Finset.univ_unique,sum_singleton,eJ];rfl⟩)
   (fun a b ⟨c,e,j,l⟩ ⟨g,h,f,d⟩ =>
    ⟨c+g,Fin.append e h,Fin.append j f,by
     rw[mk_add,l,d,sum_univ_add];simp[Fin.append_left,Fin.append_right]⟩)
private lemma bk (R : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] :
 IsLeftFlatMod R M ↔ ∀(a b:Type u) [gq a] [gr Rᵐᵒᵖ a] [gq b] [gr Rᵐᵒᵖ b]
   (f:a →ₗ[Rᵐᵒᵖ] b),Injective f ->
   Injective (az f (ii:M →ₗ[R] M)):=by
 constructor
 · intro e a b _ _ _ _ f g x y c;rw[←sub_eq_zero,←map_sub] at c;rcases bT (x-y) with⟨k,n,m,hsum⟩
   rw[hsum,map_sum] at c;have d:(∑ i:Fin k,gv R (f (n i)) (m i))=0:=by simpa[aA] using c
   exact sub_eq_zero.1 (hsum.trans (e a b f g k n m d))
 · intro e a b _ _ _ _ f g k n m hsum;apply e a b f g
   rw[map_sum,map_zero];simpa[aA] using hsum
private def aI (R S : Type u) [Ring R] [Ring S]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] [gr S N] [gw S Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] (s : S) :
 BimodTensor R N M →+ BimodTensor R N M :=
 az
  ⟨⟨fun n=>s•n,smul_add s⟩,fun r n=>smul_comm s r n⟩
  ii
private def aU (R T : Type u) [Ring R] [Ring T]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] {M : Type u} [gq M] [gr R M] [gr Tᵐᵒᵖ M] [gw R Tᵐᵒᵖ M]
 (t : Tᵐᵒᵖ) : BimodTensor R N M →+ BimodTensor R N M :=
 az ii ⟨⟨fun m=>t•m,smul_add t⟩,fun r m=>(smul_comm r t m).symm⟩
private abbrev bz (R S : Type u) [Ring R] [Ring S]
 (N : Type u) [gq N] [gr Rᵐᵒᵖ N] [gr S N] [gw S Rᵐᵒᵖ N] (M : Type u) [gq M] [gr R M] :
 gr S (BimodTensor R N M) where
 smul s x:=aI R S s x
 one_smul x:=hZ (aq (g₁:=aI R S 1) (g₂:=AddMonoidHom.id _) fun n m=>by simp[aI,aA]) x
 mul_smul s₁ s₂ x:=hZ
  (aq (g₁:=aI R S (s₁*s₂)) (g₂:=(aI R S s₁).comp (aI R S s₂)) fun n m=>by simp[aI,aA,mul_smul]) x
 smul_zero s:=map_zero (aI R S s)
 smul_add s x y:=map_add (aI R S s) x y
 add_smul s₁ s₂ x:=hZ
  (aq (g₁:=aI R S (s₁+s₂)) (g₂:=aI R S s₁+aI R S s₂) fun n m=>by simp[aI,aA,add_smul,aK]) x
 zero_smul x:=hZ (aq (g₁:=aI R S 0) (g₂:=0) fun n m=>by simp[aI,aA,aO]) x
private abbrev bC (R T : Type u) [Ring R] [Ring T]
 (N : Type u) [gq N] [gr Rᵐᵒᵖ N] (M : Type u) [gq M] [gr R M] [gr Tᵐᵒᵖ M] [gw R Tᵐᵒᵖ M] :
 gr Tᵐᵒᵖ (BimodTensor R N M) where
 smul t x:=aU R T t x
 one_smul x:=hZ (aq (g₁:=aU R T 1) (g₂:=AddMonoidHom.id _) fun n m=>by simp[aU,aA]) x
 mul_smul t₁ t₂ x:=hZ
  (aq (g₁:=aU R T (t₁*t₂)) (g₂:=(aU R T t₁).comp (aU R T t₂)) fun n m=>by simp[aU,aA,mul_smul]) x
 smul_zero t:=map_zero (aU R T t)
 smul_add t x y:=map_add (aU R T t) x y
 add_smul t₁ t₂ x:=hZ
  (aq (g₁:=aU R T (t₁+t₂)) (g₂:=aU R T t₁+aU R T t₂) fun n m=>by simp[aU,aA,add_smul,aF]) x
 zero_smul x:=hZ (aq (g₁:=aU R T 0) (g₂:=0) fun n m=>by simp[aU,aA,aH]) x
private lemma fr (R S T : Type u) [Ring R] [Ring S] [Ring T]
 {N : Type u} [gq N] [gr Rᵐᵒᵖ N] [gr S N] [gw S Rᵐᵒᵖ N]
 {M : Type u} [gq M] [gr R M] [gr Tᵐᵒᵖ M] [gw R Tᵐᵒᵖ M] (s : S) (t : Tᵐᵒᵖ) (x : BimodTensor R N M) :
 aI R S s (aU R T t x) =
  aU R T t (aI R S s x):=by
 refine QuotientAddGroup.induction_on x fun z=>?_
 refine @FreeAbelianGroup.induction_on (N×M)
  (fun w=>aI R S s (aU R T t (QuotientAddGroup.mk w)) =aU R T t (aI R S s (QuotientAddGroup.mk w)))
  z (by simp)
  (fun⟨n,m⟩=>by
   change aI R S s (aU R T t (gv R n m)) =aU R T t (aI R S s (gv R n m));simp[aI,aU,aA])
  (fun _ a=>by rw[mk_neg,map_neg,map_neg,map_neg,map_neg,a])
  (fun _ _ c b=>by
   rw[mk_add,map_add,map_add,map_add,map_add,c,b])
private def dV (R : Type u) [Ring R] (M : Type u) [gq M] [gr R M] :
 BimodTensor R R M ≃+ M :=
 toAddEquiv
  (cp R ⟨⟨fun r =>
    ⟨⟨fun m=>r•m,smul_zero r⟩,smul_add r⟩,
    by ext m;simp⟩,fun a b=>by ext m;simp[add_smul]⟩
   (fun r s m=>by
    change(s*r)•m=s•(r•m);rw[mul_smul]))
  ⟨⟨fun m=>gv R 1 m,aH R 1⟩,aF R 1⟩
  (aq fun r m=>by
   simp only[comp_apply,b0,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.id_apply]
   rw[←bu];congr 1;exact one_mul r)
  (ia fun m=>by simp[b0])
private def di (R : Type u) [Ring R] (N : Type u) [gq N] [gr Rᵐᵒᵖ N] :
 BimodTensor R N R ≃+ N :=
 toAddEquiv
  (cp R ⟨⟨fun n =>
    ⟨⟨fun r=>op r•n,zero_smul _ n⟩,fun a b=>add_smul _ _ n⟩,
    by ext r;simp⟩,fun c d=>by ext r;simp[smul_add]⟩
   (fun r n s=>by
    change op s•(op r•n)=op (r*s)•n;rw[←mul_smul];rfl))
  ⟨⟨fun n=>gv R n 1,aO R 1⟩,fun c d=>aK R c d 1⟩
  (aq fun n r=>by
   simp only[comp_apply,b0,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    AddMonoidHom.id_apply,bu,smul_eq_mul,mul_one])
  (ia fun n=>by simp[b0])
private def cD (R S : Type u) [Ring R] [Ring S]
 (L : Type u) [gq L] [gr Rᵐᵒᵖ L] (N : Type u) [gq N] [gr R N] [gr Sᵐᵒᵖ N] [gw R Sᵐᵒᵖ N]
 (M : Type u) [gq M] [gr S M] :
 @BimodTensor S _ (BimodTensor R L N) _ (bC R S L N) M _ _ ≃+
  @BimodTensor R _ L _ _ (BimodTensor S N M) _ (bz S R N M):=by
 let _:gr Sᵐᵒᵖ (BimodTensor R L N):=bC R S L N;let _:gr R (BimodTensor S N M):=bz S R N M
 let a:M →+ BimodTensor R L N →+ BimodTensor R L (BimodTensor S N M) :=⟨⟨fun m =>
   cp R
    ⟨⟨fun l =>
     {
      toFun:=fun n=>gv R l (gv S n m),
      map_zero':=by rw[aO,aH],
      map_add':=fun c d=>by
       change gv R l (gv S (c+d) m)=_;rw[aK,aF]},
     by ext n;exact aO R _⟩,fun e f=>by ext n;exact aK R e f _⟩
    (fun r l n=>by
     change gv R (op r•l) (gv S n m) =gv R l (gv S (r•n) m);rw[bu];rfl),
   ia fun x=>hZ
    (aq (g₂:=0) fun l n=>by
     simp[b0,aH]) x⟩,
   fun g h=>ia fun x=>hZ
    (aq fun l n=>by
     simp[b0,aF]) x⟩
 let fwd:BimodTensor S (BimodTensor R L N) M →+ BimodTensor R L (BimodTensor S N M) :=
  cp S (flip a) (fun s x m =>
   hZ
    (aq (g₁:=(a m).comp (aU R S (op s))) (g₂:=a (s•m)) fun l n=>by
      simp[a,aU,aA,b0,bu]) x)
 let b:L →+ BimodTensor S N M →+ BimodTensor S (BimodTensor R L N) M :=⟨⟨fun l =>
   cp S
    ⟨⟨fun n =>
     ⟨⟨fun m=>gv S (gv R l n) m,aH S _⟩,aF S _⟩,
     by
      ext m
      change gv S (gv R l 0) m=0;rw[aH,aO]⟩,
     fun c d=>by
      ext m
      change gv S (gv R l (c+d)) m =gv S (gv R l c) m+gv S (gv R l d) m;rw[aF,aK]⟩
    (fun s n m=>by
     change gv S (gv R l (op s•n)) m =gv S (gv R l n) (s•m);rw[←bu];rfl),
   ia fun y=>hZ
    (aq (g₂:=0) fun n m=>by
     simp[b0,aO]) y⟩,
   fun e f=>ia fun y=>hZ
    (aq fun n m=>by
     simp[b0,aK]) y⟩
 let bwd:BimodTensor R L (BimodTensor S N M) →+ BimodTensor S (BimodTensor R L N) M :=
  cp R b (fun r l y =>
   hZ
    (aq (g₁:=b (op r•l)) (g₂:=(b l).comp (aI S R r)) fun n m=>by
      simp[b,aI,aA,b0,bu]) y)
 exact toAddEquiv fwd bwd
  (aq fun x m =>
   hZ
    (aq (g₁:=(bwd.comp fwd).comp (flip (co S _ M) m)) (g₂:=flip (co S _ M) m) fun l n=>by
      change bwd (fwd (gv S (gv R l n) m))=gv S (gv R l n) m;exact lift_apply_of _ _) x)
  (aq fun l y =>
   hZ
    (aq (g₁:=(fwd.comp bwd).comp (co R L _ l)) (g₂:=co R L _ l) fun n m=>by
      change fwd (bwd (gv R l (gv S n m)))=gv R l (gv S n m);exact lift_apply_of _ _) y)
private def cU (R n : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] :
 BimodTensor R (n →₀ Rᵐᵒᵖ) M ≃+ (n →₀ M):=by
 let d:BimodTensor R (n →₀ Rᵐᵒᵖ) M →+ (n →₀ M) :=cp R
   (liftAddHom fun i =>
    {
     toFun:=fun r =>
      ⟨⟨fun m=>Finsupp.single i (unop r•m),
       by simp⟩,fun k j=>by simp[smul_add,single_add]⟩,
     map_zero':=by ext m;simp,
     map_add':=fun l h=>ia fun m=>by
      change Finsupp.single i ((unop (l+h))•m) =Finsupp.single i (unop l•m) +
        Finsupp.single i (unop h•m)
      rw[unop_add,add_smul,single_add]})
   (fun r g m=>by
    induction g using induction_linear with
    | zero=>simp
    | add e f b a =>simp only[smul_add,map_add,AddMonoidHom.add_apply] at b a ⊢;rw[b,a]
    | single i s =>
     simp only[smul_single,smul_eq_mul,liftAddHom_apply_single,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,unop_mul,unop_op,
      mul_smul])
 let c:(n →₀ M) →+ BimodTensor R (n →₀ Rᵐᵒᵖ) M :=liftAddHom fun i =>
   ⟨⟨fun m=>gv R (Finsupp.single i 1) m,aH R _⟩,fun k j=>aF R _ k j⟩
 exact toAddEquiv d c
  (aq fun g m=>by
   induction g using induction_linear with
   | zero=>simp[aO]
   | add e f b a =>
    change c (d (gv R (e+f) m))=gv R (e+f) m;rw[aK,map_add,map_add];exact i1 (· + ·) b a
   | single i r =>
    change c (d (gv R (Finsupp.single i r) m)) =gv R (Finsupp.single i r) m
    simp only[d,b0,liftAddHom_apply_single,AddMonoidHom.coe_mk,
     ZeroHom.coe_mk,c,←bu,smul_single,smul_eq_mul,
     op_unop,mul_one])
  (addHom_ext fun i m=>by
   change d (c (Finsupp.single i m))=Finsupp.single i m
   simp only[c,liftAddHom_apply_single,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    d,b0,MulOpposite.unop_one,one_smul])
private lemma ft (R : Type u) [Ring R] : IsLeftFlatMod R R:=by
 rw[bk];intro a c _ _ _ _ f e x y d;apply(di R a).injective
 apply e
 have b:∀ z:BimodTensor R a R,f (di R a z)=di R c (az f ii z) :=fun z=>hZ
   (aq (g₁:=f.toAddMonoidHom.comp (di R a).toAddMonoidHom)
    (g₂:=(di R c).toAddMonoidHom.comp (az f ii))
    fun n r=>by simp[di,aA,b0]) z
 rw[b x,b y,d]
private lemma ev (R N : Type u) [Ring R] [gq N]
 [gr Rᵐᵒᵖ N] [gB Rᵐᵒᵖ N] {a b : Type u} [gq a] [gr R a] [gq b] [gr R b]
 (g : a →ₗ[R] b) (A : Injective g) :
 Injective (az (ii:N →ₗ[Rᵐᵒᵖ] N) g):=by
 classical
 let p:(N →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] N:=linearCombination Rᵐᵒᵖ id
 rcases projective_lifting_property p ii (cV Rᵐᵒᵖ N) with⟨s,B⟩
 have k:Injective
  (az (ii:(N →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (N →₀ Rᵐᵒᵖ)) g):=by
  intro u v q;apply(cU R N a).injective
  ext i
  apply A
  let ev₁:(N →₀ a) →+ a:=applyAddHom i;let ev₂:(N →₀ b) →+ b:=applyAddHom i
  have e:∀ z:BimodTensor R (N →₀ Rᵐᵒᵖ) a,g (cU R N a z i) =
    cU R N b (az ii g z) i :=
   fun z=>hZ
    (aq (g₁:=g.toAddMonoidHom.comp (ev₁.comp (cU R N a).toAddMonoidHom))
     (g₂:=ev₂.comp ((cU R N b).toAddMonoidHom.comp (az ii g)))
     fun D m=>by
      induction D using induction_linear with
      | zero=>simp[aO]
      | add φ₁ φ₂ f d =>simp only[aK,map_add] at f d ⊢;rw[f,d]
      | single j r =>
       classical
       simp[ev₁,ev₂,cU,aA,b0,single_apply,apply_ite g]) z
  rw[e u,e v,q]
 intro x y o;have h:(az p (ii:a →ₗ[R] a)).comp (az s ii) =AddMonoidHom.id _:=by rw[eY,B,id_comp,fU]
 have c:(az (ii:(N →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (N →₀ Rᵐᵒᵖ)) g).comp
  (az s ii)=(az s ii).comp (az ii g) :=
  aq fun n m=>by simp[aA]
 have l:az s ii x=az s ii y :=k (by
   have t:=hZ c x;have w:=hZ c y;simp only[comp_apply] at t w;rw[t,w,o])
 exact(hZ h x).symm.trans ((i0 (az p ii) l).trans (hZ h y))
private lemma eQ (R M P : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq P] [gr R P]
 (l : IsLeftFlatMod R M) (k : IsLeftFlatMod R P) :
 @IsLeftFlatMod R _ (BimodTensor R M P) _ (bz R R M P):=by
 let _:gr R (BimodTensor R M P):=bz R R M P;rw[bk];intro a b _ _ _ _ f o x y g
 let _:gr Rᵐᵒᵖ (BimodTensor R a M):=bC R R a M;let _:gr Rᵐᵒᵖ (BimodTensor R b M):=bC R R b M
 let d:BimodTensor R a M →ₗ[Rᵐᵒᵖ] BimodTensor R b M :=⟨⟨az f ii,
   map_add _⟩,fun r z=>hZ (aq (g₁:=(az f ii).comp (aU R R r)) (g₂:=(aU R R r).comp (az f ii))
     fun n m=>by simp[aU,aA]) z⟩
 have h:Injective d :=(bk R M).1 l a b f o
 have e:Injective (az d (ii:P →ₗ[R] P)) :=(bk R P).1 k _ _ d h
 have c:(cD R R b M P).toAddMonoidHom.comp (az d ii) =
  (az f (ii:BimodTensor R M P →ₗ[R] BimodTensor R M P)).comp (cD R R a M P).toAddMonoidHom :=
  aq fun u p =>
   hZ
    (aq (g₁:=((cD R R b M P).toAddMonoidHom.comp (az d ii)).comp (flip (co R _ P) p))
     (g₂:=((az f ii).comp (cD R R a M P).toAddMonoidHom).comp (flip (co R _ P) p))
     fun n m=>by
      simp only[comp_apply,AddMonoidHom.flip_apply,co,AddMonoidHom.coe_mk,ZeroHom.coe_mk,aA,d,
       LinearMap.coe_mk,AddHom.coe_mk,id_apply]
      rfl) u
 apply(cD R R a M P).symm.injective
 apply e
 apply(cD R R b M P).injective
 have i:=hZ c ((cD R R a M P).symm x);have j:=hZ c ((cD R R a M P).symm y)
 simp only[comp_apply,coe_toAddMonoidHom,AddEquiv.apply_symm_apply] at i j;rw[i,j,g]
private lemma ff
 (N : Type u) [gq N] [gr a0ᵐᵒᵖ N] {A B e : Type u} [gq A] [gr a0 A] [gq B] [gr a0 B]
 [gq e] [gr a0 e] (i : A →ₗ[a0] B) (p : B →ₗ[a0] e) (g : Surjective p) (y : range i = ker p) :
 Surjective (az (ii:N →ₗ[a0ᵐᵒᵖ] N) p) ∧ (az (ii:N →ₗ[a0ᵐᵒᵖ] N) i).range =
   (az (ii:N →ₗ[a0ᵐᵒᵖ] N) p).ker:=by
 let iN:=az (ii:N →ₗ[a0ᵐᵒᵖ] N) i;let pN:=az (ii:N →ₗ[a0ᵐᵒᵖ] N) p
 have q:Surjective pN:=by
  intro z;rcases bT z with⟨k,n,c,rfl⟩
  refine⟨∑ j:Fin k,gv a0 (n j) (Classical.choose (g (c j))),?_⟩
  rw[map_sum];exact sum_congr rfl fun j _=>by simp[pN,aA,h9 (g (c j))]
 have s:pN.comp iN=0:=by
  rw[eY,id_comp];refine aq fun n a=>?_
  have:p (i a)=0:=LinearMap.mem_ker.1 (y▸⟨a,rfl⟩);simp[aA,this,aH]
 have E:iN.range≤pN.ker:=by
  rintro _ ⟨u,rfl⟩
  exact hZ s u
 refine⟨q,le_antisymm E ?_⟩
 let Q:=BimodTensor a0 N B ⧸ iN.range
 have o:∀(n:N) (d f:B),p d=p f ->
  (QuotientAddGroup.mk (gv a0 n d):Q)=QuotientAddGroup.mk (gv a0 n f):=by
  intro n d f h;apply QuotientAddGroup.eq.2
  have D:f-d∈range i:=by rw[y,LinearMap.mem_ker,map_sub,h,sub_self]
  rcases D with⟨a,G⟩
  refine⟨gv a0 n a,?_⟩
  simp[iN,aA,G,aF,sub_eq_neg_add,dR]
 let ψ:BimodTensor a0 N e →+ Q :=cp a0
   ⟨⟨fun n =>
    {
     toFun:=fun c=>QuotientAddGroup.mk (gv a0 n (Classical.choose (g c))),
     map_zero' :=(o n _ 0 (by rw[h9 (g 0),map_zero])).trans (by rw[aH];rfl),
     map_add':=fun l m =>
      (o n _ (Classical.choose (g l)+Classical.choose (g m)) (by rw[h9 (g (l+m)),map_add,
        h9 (g l),h9 (g m)])).trans
       (by rw[aF,mk_add])},
    by ext c;simp[aO]⟩,
    fun t v=>by
     ext c;change QuotientAddGroup.mk (gv a0 (t+v) _)=_;rw[aK,mk_add];rfl⟩
   (fun r n c=>by
    change QuotientAddGroup.mk (gv a0 (op r•n) _)=_
    exact(i0 QuotientAddGroup.mk (bu a0 r n _)).trans <| o n _ _ (by
     rw[map_smul,h9 (g c),h9 (g (r•c))]))
 have w:ψ.comp pN=mk' iN.range :=aq fun n b=>by
   simp only[comp_apply,pN,aA,ψ,b0,AddMonoidHom.coe_mk,ZeroHom.coe_mk];exact o n _ b (h9 (g (p b)))
 intro x H;have F:mk' iN.range x=0:=by rw[←hZ w x,comp_apply,H,map_zero]
 exact(eq_zero_iff x).1 F
private lemma b3 (R : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] [gr Rᵐᵒᵖ M] (r : R) (m : M) :
 gx R M (r•m)=gu R M r*gx R M m :=
 (mkRingHom_rel (TensorRingRel.leftSmul r m)).trans ((mkRingHom (TensorRingRel R M)).map_mul _ _)
private lemma aS (R : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] [gr Rᵐᵒᵖ M] (r : R) (m : M) :
 gx R M (op r•m)=gx R M m*gu R M r :=
 (mkRingHom_rel (TensorRingRel.rightSmul r m)).trans ((mkRingHom (TensorRingRel R M)).map_mul _ _)
private def bI
 {S : Type u} [Ring S] (a : a2 →+* S) (b : a3 →+ S)
 (hl : ∀ (r : a2) (m : a3), b (r • m) = a r * b m)
 (hr : ∀ (r : a2) (m : a3), b (op r • m) = b m * a r) :
 gz a2 a3 →+* S :=
 RingQuot.lift
  ⟨(FreeAlgebra.lift ℤ (Sum.elim (a:a2->S) (b:a3->S))).toRingHom,by
   intro x y hxy;cases hxy <;> simp[hl,hr]⟩
private lemma aD
 {S : Type u} [Ring S] (b : a2 →+* S) (a : a3 →+ S) (d : ∀ r m, a (r • m) = b r * a m)
 (c : ∀ r m, a (op r • m) = a m * b r) (r : a2) :
 bI b a d c (gu a2 a3 r)=b r:=by
 simp[bI,tensorRingIota0]
private lemma aL
 {S : Type u} [Ring S] (b : a2 →+* S) (a : a3 →+ S) (d : ∀ r m, a (r • m) = b r * a m)
 (c : ∀ r m, a (op r • m) = a m * b r) (m : a3) :
 bI b a d c (gx a2 a3 m)=a m:=by
 simp[bI,tensorRingIota1]
private lemma bL {R : Type u} [Ring R]
 {M : Type u} [gq M] [gr R M] [gr Rᵐᵒᵖ M] {S : Type u} [Ring S] {F G : gz R M →+* S}
 (a : F.comp (gu R M) = G.comp (gu R M)) (b : F.toAddMonoidHom.comp (gx R M) =
  G.toAddMonoidHom.comp (gx R M)) : F=G:=by
 suffices h:(F.comp (mkRingHom (TensorRingRel R M))).toIntAlgHom =
  (G.comp (mkRingHom (TensorRingRel R M))).toIntAlgHom from
  ib fun x=>by
   rcases RingQuot.mkRingHom_surjective (TensorRingRel R M) x with⟨y,rfl⟩
   exact hZ h y
 apply hom_ext
 funext s
 rcases s with r | m
 · exact RingHom.congr_fun a r
 · exact hZ b m
private lemma eR (R : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] [gr Rᵐᵒᵖ M] :
 IsTensorRingOf R M (gz R M) :=
 ⟨gu R M,gx R M,b3 R M,aS R M,fun _ _ a b hl hr =>
   ⟨bI a b hl hr,⟨ib (aD a b hl hr),ia (aL a b hl hr)⟩,fun _ ⟨h₀,h₁⟩ =>
     bL
      (h₀.trans (ib (aD a b hl hr)).symm)
      (h₁.trans (ia (aL a b hl hr)).symm)⟩⟩
private lemma eH (R : Type u) [Ring R]
 (M : Type u) [gq M] [gr R M] [gr Rᵐᵒᵖ M] (T : Type u) [Ring T] (n : IsTensorRingOf R M T) :
 Nonempty (gz R M ≃+* T):=by
 rcases n with⟨a,b,k,l,d⟩
 let F:gz R M →+* T:=bI a b k l;rcases d (gz R M) (gu R M) (gx R M)
  (b3 R M) (aS R M) with
  ⟨G,⟨e,f⟩,_⟩
 have g:G.comp F=RingHom.id _ :=bL
   (ib fun r=>by
    change G (F (gu R M r))=gu R M r;rw[aD];exact RingHom.congr_fun e r)
   (ia fun m=>by
    change G (F (gx R M m))=gx R M m;rw[aL];exact hZ f m)
 rcases d T a b k l with⟨_,_,c⟩
 have j:F.comp G=RingHom.id T:=by
  have h1:F.comp G=_:=c (F.comp G)
   ⟨ib fun r=>by
    have i:G (a r)=gu R M r:=RingHom.congr_fun e r;change F (G (a r))=a r;rw[i];exact aD _ _ _ _ r,
    ia fun m=>by
     have h:G (b m)=gx R M m:=hZ f m;change F (G (b m))=b m;rw[h];exact aL _ _ _ _ m⟩
  have h2:RingHom.id T=_:=c (RingHom.id T) ⟨rfl,rfl⟩;exact h1.trans h2.symm
 exact⟨ofRingHom F G j g⟩
private structure b6 (R N M : Type u) [Ring R] [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] : Type u where
 raw:BimodTensor R N M
private instance fT (R N M : Type u) [Ring R] [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] : gq (b6 R N M) where
 zero:=⟨0⟩
 add a b:=⟨a.raw+b.raw⟩
 neg a:=⟨-a.raw⟩
 sub a b:=⟨a.raw-b.raw⟩
 nsmul n a:=⟨n•a.raw⟩
 zsmul z a:=⟨z•a.raw⟩
 add_assoc a b c:=i0 b6.mk (add_assoc a.raw b.raw c.raw)
 zero_add a:=i0 b6.mk (zero_add a.raw)
 add_zero a:=i0 b6.mk (add_zero a.raw)
 add_comm a b:=i0 b6.mk (add_comm a.raw b.raw)
 neg_add_cancel a:=i0 b6.mk (neg_add_cancel a.raw)
 sub_eq_add_neg a b:=i0 b6.mk (sub_eq_add_neg a.raw b.raw)
 nsmul_zero a:=i0 b6.mk (zero_nsmul a.raw)
 nsmul_succ n a:=i0 b6.mk (succ_nsmul a.raw n)
 zsmul_zero' a:=i0 b6.mk (zero_zsmul a.raw)
 zsmul_succ' n a:=i0 b6.mk (SubNegMonoid.zsmul_succ' n a.raw)
 zsmul_neg' n a:=i0 b6.mk (SubNegMonoid.zsmul_neg' n a.raw)
private def ap (R : Type u) [Ring R] {N M : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] (n : N) (m : M) : b6 R N M :=
 ⟨gv R n m⟩
private def ej (R : Type u) [Ring R] {N M A : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] [gq A] (f : N →+ M →+ A)
 (hbal : ∀ (r : R) (n : N) (m : M), f (op r • n) m = f n (r • m)) :
 b6 R N M →+ A where
 toFun x:=cp R f hbal x.raw
 map_zero':=map_zero _
 map_add' x y:=map_add _ x.raw y.raw
private lemma bn (R : Type u) [Ring R] {N M A : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] [gq A] (f : N →+ M →+ A)
 (hbal : ∀ (r : R) (n : N) (m : M), f (op r • n) m = f n (r • m))
 (n : N) (m : M) : ej R f hbal (ap R n m)=f n m :=
 b0 R f hbal n m
private lemma aB {R N M A : Type u} [Ring R] [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] [gq A] {g₁ g₂ : b6 R N M →+ A}
 (h : ∀ (n : N) (m : M), g₁ (ap R n m) = g₂ (ap R n m)) : g₁=g₂:=by
 let mkHom:BimodTensor R N M →+ b6 R N M :=⟨⟨b6.mk,
   rfl⟩,fun _ _=>rfl⟩
 have a:g₁.comp mkHom=g₂.comp mkHom:=aq h;exact ia fun x=>hZ a x.raw
private lemma b4 (R : Type u) [Ring R] {N M : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] (a b : N) (m : M) :
 ap R (a+b) m=ap R a m+ap R b m :=
 i0 b6.mk (aK R a b m)
private lemma aY (R : Type u) [Ring R] {N M : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] (n : N) (a b : M) :
 ap R n (a+b)=ap R n a+ap R n b :=
 i0 b6.mk (aF R n a b)
private lemma aZ (R : Type u) [Ring R] {N M : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] (m : M) : ap R (0:N) m=0 :=
 i0 b6.mk (aO R m)
private lemma aR (R : Type u) [Ring R] {N M : Type u} [gq N]
 [gr Rᵐᵒᵖ N] [gq M] [gr R M] (n : N) : ap R n (0:M)=0 :=
 i0 b6.mk (aH R n)
private lemma bW (R : Type u) [Ring R] {N M : Type u} [gq N] [gr Rᵐᵒᵖ N]
 [gq M] [gr R M] (r : R) (n : N) (m : M) :
 ap R (op r•n) m=ap R n (r•m) :=
 i0 b6.mk (bu R r n m)
private instance g0 (R N M : Type u) [Ring R]
 [gq N] [gr R N] [gr Rᵐᵒᵖ N] [gw R Rᵐᵒᵖ N] [gq M] [gr R M] : gr R (b6 R N M) where
 smul r x:=⟨aI R R r x.raw⟩
 one_smul x:=i0 b6.mk ((bz R R N M).one_smul x.raw)
 mul_smul r s x:=i0 b6.mk ((bz R R N M).mul_smul r s x.raw)
 smul_zero _:=i0 b6.mk (map_zero _)
 smul_add _ x y:=i0 b6.mk (map_add _ x.raw y.raw)
 add_smul r s x:=i0 b6.mk ((bz R R N M).add_smul r s x.raw)
 zero_smul x:=i0 b6.mk ((bz R R N M).zero_smul x.raw)
private instance fV (R N M : Type u) [Ring R]
 [gq N] [gr Rᵐᵒᵖ N] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gr Rᵐᵒᵖ (b6 R N M) where
 smul r x:=⟨aU R R r x.raw⟩
 one_smul x:=i0 b6.mk ((bC R R N M).one_smul x.raw)
 mul_smul r s x:=i0 b6.mk ((bC R R N M).mul_smul r s x.raw)
 smul_zero _:=i0 b6.mk (map_zero _)
 smul_add _ x y:=i0 b6.mk (map_add _ x.raw y.raw)
 add_smul r s x:=i0 b6.mk ((bC R R N M).add_smul r s x.raw)
 zero_smul x:=i0 b6.mk ((bC R R N M).zero_smul x.raw)
private instance g3 (R N M : Type u) [Ring R]
 [gq N] [gr R N] [gr Rᵐᵒᵖ N] [gw R Rᵐᵒᵖ N] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gw R Rᵐᵒᵖ (b6 R N M) where
 smul_comm r s x:=i0 b6.mk (fr R R R r s x.raw)
private lemma bU (R : Type u) [Ring R]
 {N M : Type u} [gq N] [gr R N] [gr Rᵐᵒᵖ N] [gw R Rᵐᵒᵖ N] [gq M] [gr R M] (r : R) (n : N) (m : M) :
 r•ap R n m=ap R (r•n) m :=
 i0 b6.mk (aA _ _ n m)
private lemma cE (R : Type u) [Ring R]
 {N M : Type u} [gq N] [gr Rᵐᵒᵖ N] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M]
 (r : Rᵐᵒᵖ) (n : N) (m : M) :
 r•ap R n m=ap R n (r•m) :=
 i0 b6.mk (aA _ _ n m)
private structure go (R : Type u) [Ring R] : Type (u+1) where
 ty:Type u
 ag:gq ty
 lm:gr R ty
 rm:gr Rᵐᵒᵖ ty
 sc : @gw R Rᵐᵒᵖ ty lm.toSMul rm.toSMul
private abbrev fq (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] : ℕ->go R
 | 0=>⟨R,inferInstance,inferInstance,inferInstance,inferInstance⟩
 | n+1 =>
  let P:=fq R M n;let _:=P.ag;let _:=P.lm;let _:=P.rm;let _:=P.sc
  ⟨b6 R M P.ty,inferInstance,inferInstance,inferInstance,inferInstance⟩
private abbrev am (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] (n : ℕ) : Type u :=
 (fq R M n).ty
private instance g7 (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (n : ℕ) : gq (am R M n) :=
 (fq R M n).ag
private instance g8 (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (n : ℕ) : gr R (am R M n) :=
 (fq R M n).lm
private instance g9 (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (n : ℕ) : gr Rᵐᵒᵖ (am R M n) :=
 (fq R M n).rm
private instance ga (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (n : ℕ) : gw R Rᵐᵒᵖ (am R M n) :=
 (fq R M n).sc
private abbrev bH (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] (r : R) : am R M 0:=r
private abbrev b5 (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] {n : ℕ} (m : M) (x : am R M n) : am R M (n+1) :=
 ap R m x
private def al (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] : Type u :=
 DirectSum ℕ (am R M)
private instance ew (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] : gq (al R M) :=
 inferInstanceAs (gq (DirectSum ℕ (am R M)))
private def ay (n : ℕ) : am ad ae n →+ al ad ae := DirectSum.of (am ad ae) n
private def cW {R M A : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] [gq A] (f : ∀ n, am R M n →+ A) :
 al R M →+ A :=
 DirectSum.toAddMonoid f
private lemma bs {R M A : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] [gq A] (f : ∀ n, am R M n →+ A) (n : ℕ) (x : am R M n) : cW f (ay R M n x)=f n x :=
 DirectSum.toAddMonoid_of f n x
private lemma ca {R M A : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] [gq A] {g₁ g₂ : al R M →+ A}
 (h : ∀ n x, g₁ (ay R M n x) = g₂ (ay R M n x)) : g₁=g₂ :=
 DirectSum.addHom_ext h
private def bv (r : a0) : al a0 a1 →+ al a0 a1 := cW fun n =>
  {
   toFun:=fun y=>ay a0 a1 n (r•y),
   map_zero':=by rw[smul_zero,map_zero],
   map_add':=fun a b=>by rw[smul_add,map_add]}
private lemma b9 (r : a0) (n : ℕ) (y : am a0 a1 n) :
 bv r (ay a0 a1 n y)=ay a0 a1 n (r•y) :=
 bs _ n y
private def ci {R M : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] (m : M) : al R M →+ al R M :=
 cW fun n =>
  ⟨⟨fun y=>ay R M (n+1) (b5 R M m y),
   by change ay R M (n+1) (ap R m 0)=0;rw[aR,map_zero]⟩,
   fun a b=>by
    change ay R M (n+1) (ap R m (a+b))=_;rw[aY,map_add]⟩
private lemma bp (m : a1) (n : ℕ) (y : am a0 a1 n) :
 ci m (ay a0 a1 n y)=ay a0 a1 (n+1) (b5 a0 a1 m y) :=
 bs _ n y
private lemma fW {R M : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] : ci (R:=R) (0:M)=0 :=
 ca fun n y=>by rw[bp,AddMonoidHom.zero_apply];change ay R M (n+1) (ap R 0 y)=0;rw[aZ,map_zero]
private lemma g2 {R M : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] (a b : M) :
 ci (R:=R) (a+b)=ci a+ci b :=
 ca fun n y=>by
  rw[bp,AddMonoidHom.add_apply,bp,bp];change ay R M (n+1) (ap R (a+b) y)=_;rw[b4,map_add]
private lemma fC {R M : Type u} [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (r : R) (m : M) :
 ci (R:=R) (op r•m)=(ci m).comp (bv r) :=
 ca fun n y=>by rw[bp,comp_apply,b9,bp];exact i0 (ay R M (n+1)) (bW R r m y)
private lemma fF (r : a0) (m : a1) (z : al a0 a1) :
 bv r (ci m z)=ci (r•m) z :=
 hZ
  (ca (g₁:=(bv r).comp (ci m)) (g₂:=ci (r•m)) fun n y=>by
   rw[comp_apply,bp,b9,bp];exact i0 (ay a0 a1 (n+1)) (bU a0 r m y)) z
private def e3 (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] :
 ∀ k:ℕ,{ f:am R M k →+ (al R M →+ al R M) // ∀(s:R) (w:am R M k),f (s•w)=(bv s).comp (f w)}
 | 0 =>
  ⟨{
   toFun:=fun r:R=>bv r,
   map_zero':=ca fun n y=>by rw[b9,zero_smul,map_zero,AddMonoidHom.zero_apply],
   map_add':=fun a b:R=>ca fun n y=>by
    rw[b9,add_smul,map_add,AddMonoidHom.add_apply,b9,b9]},
   fun s (w:R)=>ca fun n y=>by
    change bv (s*w) (ay R M n y)=bv s (bv w (ay R M n y));rw[b9,b9,b9,mul_smul]⟩
 | k+1 =>
  let prev:=e3 R M k
  let gk:M →+ (am R M k →+ (al R M →+ al R M)) :=⟨⟨fun m =>
    ⟨⟨fun x=>(ci m).comp (prev.1 x),
     by ext z;simp⟩,fun c d=>by ext z;simp⟩,
    by ext x z;simp[fW]⟩,fun e g=>by ext x z;simp[g2]⟩
  have hk:∀ r m x,gk (op r•m) x=gk m (r•x):=fun r m x=>by
   change(ci (op r•m)).comp (prev.1 x)=(ci m).comp (prev.1 (r•x))
   rw[fC,AddMonoidHom.comp_assoc,←prev.2 r x]
  let fk:=ej R gk hk
  ⟨fk,fun s w =>
   hZ
    (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=fk.comp ⟨⟨fun u=>s•u,smul_zero s⟩,smul_add s⟩)
     (g₂:=(AddMonoidHom.compHom (bv s)).comp fk)
     fun h i=>ia fun z=>by
      change fk (s•ap R h i) z=bv s (fk (ap R h i) z);have h1:=hZ (bn R gk hk (s•h) i) z
      have h2:=hZ (bn R gk hk h i) z;exact(i0 (fun u=>fk u z) (bU R s h i)).trans
       (h1.trans ((fF s h (prev.1 i z)).symm.trans (i0 (bv s) h2.symm)))) w⟩
private def aV : al ad ae →+ (al ad ae →+ al ad ae) := cW fun k=>(e3 ad ae k).1
private lemma cP (r : a0) (z : al a0 a1) :
 aV a0 a1 (ay a0 a1 0 (bH a0 a1 r)) z=bv r z:=by
 change(cW (fun k=>(e3 a0 a1 k).1) (ay a0 a1 0 (bH a0 a1 r))) z=_
 rw[bs];rfl
private lemma cv {k : ℕ} (m : a1) (x : am a0 a1 k) (z : al a0 a1) :
 aV a0 a1 (ay a0 a1 (k+1) (b5 a0 a1 m x)) z = ci m (aV a0 a1 (ay a0 a1 k x) z):=by
 change(cW (fun j=>(e3 a0 a1 j).1) (ay a0 a1 (k+1) (b5 a0 a1 m x))) z =
  ci m ((cW (fun j=>(e3 a0 a1 j).1) (ay a0 a1 k x)) z)
 rw[bs,bs];exact hZ (bn a0 _ _ m x) z
private lemma fO (m : a1) (u v : al a0 a1) :
 aV a0 a1 (ci m u) v=ci m (aV a0 a1 u v) :=
 hZ
  (ca (g₁:=(flip (aV a0 a1) v).comp (ci m)) (g₂:=(ci m).comp (flip (aV a0 a1) v)) fun k x=>by
    change aV a0 a1 (ci m (ay a0 a1 k x)) v =ci m (aV a0 a1 (ay a0 a1 k x) v);rw[bp,cv]) u
private lemma fy (r : a0) (u v : al a0 a1) :
 aV a0 a1 (bv r u) v=bv r (aV a0 a1 u v) :=
 hZ
  (ca (g₁:=(flip (aV a0 a1) v).comp (bv r)) (g₂:=(bv r).comp (flip (aV a0 a1) v)) fun k x=>by
    change(aV a0 a1 (bv r (ay a0 a1 k x))) v =bv r ((aV a0 a1 (ay a0 a1 k x)) v)
    rw[b9,aV,bs,bs,(e3 a0 a1 k).2 r x];rfl) u
private lemma fI {R M : Type u} [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] (a b c : al R M) :
 aV R M (aV R M a b) c=aV R M a (aV R M b c) :=
 hZ
  (ca (g₁:=(flip (aV R M) c).comp (flip (aV R M) b)) (g₂:=flip (aV R M) (aV R M b c)) fun k x=>by
    induction k with
    | zero =>
     exact(i0 (fun u=>aV R M u c) (cP x b)).trans ((fy x b c).trans (cP x (aV R M b c)).symm)
    | succ k ih =>
     exact hZ
      (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=((flip (aV R M) c).comp
        (flip (aV R M) b)).comp (ay R M (k+1)))
       (g₂:=(flip (aV R M) (aV R M b c)).comp (ay R M (k+1)))
       fun m w=>by
        change aV R M (aV R M (ay R M (k+1) (b5 R M m w)) b) c =
         aV R M (ay R M (k+1) (b5 R M m w)) (aV R M b c)
        rw[cv,cv,fO];exact i0 (ci m) (ih w)) x) a
private lemma fu {R M : Type u} [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (a : al R M) :
 aV R M a (ay R M 0 (bH R M 1))=a :=
 hZ
  (ca (g₁:=flip (aV R M) (ay R M 0 (bH R M 1))) (g₂:=AddMonoidHom.id _) fun k x=>by
    induction k with
    | zero =>exact(cP x _).trans ((b9 x 0 (bH R M 1)).trans (i0 (ay R M 0) (mul_one (x:R))))
    | succ k ih =>
     exact hZ
      (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(flip (aV R M)
        (ay R M 0 (bH R M 1))).comp (ay R M (k+1)))
       (g₂:=ay R M (k+1))
       fun m w=>by
        change aV R M (ay R M (k+1) (b5 R M m w)) (ay R M 0 (bH R M 1))=ay R M (k+1) (b5 R M m w)
        have ihw:aV R M (ay R M k w) (ay R M 0 (bH R M 1)) =
         ay R M k w:=ih w
        rw[cv,ihw,bp]) x) a
private instance fX (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] : Ring (al R M) :=
 { ew R M with
  one:=ay R M 0 (bH R M 1)
  mul:=fun a b=>aV R M a b
  mul_assoc:=fI
  one_mul:=fun a=>by
   change aV R M (ay R M 0 (bH R M 1)) a=a;rw[cP];exact hZ
    (ca (g₁:=bv (1:R)) (g₂:=AddMonoidHom.id _) fun n y=>by rw[b9,one_smul];rfl) a
  mul_one:=fu
  left_distrib:=fun a b c=>map_add (aV R M a) b c
  right_distrib:=fun a b c=>by change(aV R M (a+b)) c=_;rw[map_add];rfl
  zero_mul:=fun a=>by change(aV R M 0) a=0;rw[map_zero];rfl
  mul_zero:=fun a=>map_zero (aV R M a)}
private def ao (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] : R →+* al R M where
 toFun r:=ay R M 0 (bH R M r)
 map_one':=rfl
 map_mul' r s:=by
  change ay R M 0 (bH R M (r*s)) =aV R M (ay R M 0 (bH R M r)) (ay R M 0 (bH R M s));rw[cP,b9];rfl
 map_zero':=map_zero (ay R M 0)
 map_add' r s:=map_add (ay R M 0) r s
private def ar (R M : Type u) [Ring R] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] : M →+ al R M where
 toFun m:=ay R M 1 (b5 R M m (bH R M 1))
 map_zero':=by change ay R M 1 (ap R 0 (bH R M 1))=0;rw[aZ,map_zero]
 map_add' b a:=by change ay R M 1 (ap R (b+a) (bH R M 1))=_;rw[b4,map_add]
private lemma cf (r : a0) (z : al a0 a1) :
 ao a0 a1 r*z=bv r z :=
 cP r z
private lemma bx (m : a1) (z : al a0 a1) :
 ar a0 a1 m*z=ci m z:=by
 change aV a0 a1 (ay a0 a1 1 (b5 a0 a1 m (bH a0 a1 1))) z=ci m z;rw[cv]
 have a:aV a0 a1 (ay a0 a1 0 (bH a0 a1 1)) z=z:=one_mul z;rw[a]
private lemma bM (r : ad) (m : ae) :
 ar ad ae (r•m)=ao ad ae r*ar ad ae m:=by
 rw[cf];change ay ad ae 1 (b5 ad ae (r•m) (bH ad ae 1)) =bv r (ay ad ae 1 (b5 ad ae m (bH ad ae 1)))
 rw[b9];exact i0 (ay ad ae 1) (bU ad r m (bH ad ae 1)).symm
private lemma bF (r : ad) (m : ae) :
 ar ad ae (op r•m)=ar ad ae m*ao ad ae r:=by
 rw[bx];change ay ad ae 1 (ap ad (op r•m) (bH ad ae 1)) =ci m (ay ad ae 0 (bH ad ae r));rw[bp,bW]
 exact i0 (fun x:ad=>ay ad ae 1 (ap ad m (bH ad ae x))) (mul_one r)
private def dq (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 ∀ k:ℕ,{ f:am R M k →+ gz R M // ∀(s:R) (w:am R M k),f (s•w)=gu R M s*f w}
 | 0=>⟨(gu R M).toAddMonoidHom,fun s (w:R)=>(gu R M).map_mul s w⟩
 | k+1 =>
  let prev:=dq R M k
  let fk:b6 R M (am R M k) →+ gz R M :=ej R
    ⟨⟨fun m=>(mulLeft (gx R M m)).comp prev.1,
     by ext x;simp⟩,fun a b=>by ext x;simp[add_mul]⟩
    (fun r m x=>by
     change gx R M (op r•m)*prev.1 x =gx R M m*prev.1 (r•x);rw[aS,prev.2 r x,mul_assoc])
  ⟨fk,fun s w =>
   hZ
    (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=fk.comp ⟨⟨fun u=>s•u,smul_zero s⟩,smul_add s⟩)
     (g₂:=(mulLeft (gu R M s)).comp fk)
     fun c d=>by
      change fk (s•ap R c d)=gu R M s*fk (ap R c d);rw[bU,bn,bn];change gx R M (s•c)*prev.1 d =
       gu R M s*(gx R M c*prev.1 d)
      rw[b3,mul_assoc]) w⟩
private def bX (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] : gz R M ≃+* al R M:=by
 let F:gz R M →+* al R M :=bI (ao R M) (ar R M) (bM R M) (bF R M)
 let G:al R M →+ gz R M:=cW fun k=>(dq R M k).1
 have c:∀ r:R,G (ay R M 0 (bH R M r))=gu R M r:=fun r =>bs _ 0 (bH R M r)
 have d:∀(k:ℕ) (m:M) (w:am R M k),G (ay R M (k+1) (b5 R M m w)) =
   gx R M m*G (ay R M k w):=fun k m w=>by
  change(cW (fun j=>(dq R M j).1)) (ay R M (k+1) (b5 R M m w)) =
   gx R M m*(cW (fun j=>(dq R M j).1)) (ay R M k w)
  rw[bs,bs];exact bn R _ _ m w
 have n:∀ z,F (G z)=z:=fun z =>
  hZ
   (ca (g₁:=F.toAddMonoidHom.comp G) (g₂:=AddMonoidHom.id _) fun k x=>by
    induction k with
    | zero =>exact(i0 F (c x)).trans (aD _ _ _ _ x)
    | succ k ih =>
     exact hZ
      (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(F.toAddMonoidHom.comp G).comp (ay R M (k+1)))
       (g₂:=ay R M (k+1))
       fun m w=>by
        change F (G (ay R M (k+1) (b5 R M m w))) =ay R M (k+1) (b5 R M m w)
        have f:F (G (ay R M k w))=ay R M k w:=ih w
        have i:F (gx R M m)=ar R M m :=aL _ _ _ _ m;rw[d,map_mul,i,f,bx,bp]) x) z
 have h:∀ r z,G (bv r z)=gu R M r*G z:=fun r z =>
  hZ
   (ca (g₁:=G.comp (bv r)) (g₂:=(mulLeft (gu R M r)).comp G) fun k x=>by
     change G (bv r (ay R M k x))=gu R M r*G (ay R M k x);rw[b9]
     change(cW (fun j=>(dq R M j).1)) (ay R M k (r•x)) =
      gu R M r*(cW (fun j=>(dq R M j).1)) (ay R M k x)
     rw[bs,bs];exact(dq R M k).2 r x) z
 have l:∀ m z,G (ci m z)=gx R M m*G z:=fun m z =>
  hZ
   (ca (g₁:=G.comp (ci m)) (g₂:=(mulLeft (gx R M m)).comp G) fun k x=>by
     change G (ci m (ay R M k x))=gx R M m*G (ay R M k x);rw[bp,d]) z
 have e:∀ a b,G (a*b)=G a*G b:=fun a b =>
  hZ
   (ca (g₁:=G.comp (flip (aV R M) b)) (g₂:=(mulRight (G b)).comp G) fun k x=>by
     induction k with
     | zero =>exact(i0 G (cP x b)).trans ((h x b).trans (i0 (· * G b) (c x).symm))
     | succ k ih =>
      exact hZ
       (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(G.comp (flip (aV R M) b)).comp (ay R M (k+1)))
        (g₂:=((mulRight (G b)).comp G).comp (ay R M (k+1)))
        fun m w=>by
         change G (aV R M (ay R M (k+1) (b5 R M m w)) b) =G (ay R M (k+1) (b5 R M m w))*G b
         have f:G (aV R M (ay R M k w) b)=G (ay R M k w)*G b:=ih w;rw[cv,l,f,d,mul_assoc]) x) a
 let GR:al R M →+* gz R M :={
   toAddMonoidHom:=G,
   map_one':=(c 1).trans (gu R M).map_one,
   map_mul':=e}
 have g:GR.comp F=RingHom.id _ :=bL
   (ib fun r=>by
    have p:F (gu R M r)=ay R M 0 (bH R M r) :=aD _ _ _ _ r;change G (F (gu R M r))=gu R M r;rw[p,c])
   (ia fun m=>by
    have o:F (gx R M m)=ay R M 1 (b5 R M m (bH R M 1)) :=aL _ _ _ _ m
    change G (F (gx R M m))=gx R M m;rw[o,d,c,map_one,mul_one])
 exact ofRingHom F GR (ib n) g
private lemma d4 (r : ad) :
 bX ad ae (gu ad ae r)=ay ad ae 0 (bH ad ae r) :=
 aD _ _ _ _ r
private lemma ex :
 Injective (gu ad ae):=fun r s h=>by
 have:=i0 (bX ad ae) h;rw[d4,d4] at this
 let π0:al ad ae →+ ad :=cW fun k =>
   match k with
   | 0=>AddMonoidHom.id ad
   | _+1=>0
 have h1:=i0 π0 this;rwa[bs,bs] at h1
private abbrev av {S₁ S₂ : Type u} [Ring S₁] [Ring S₂] (f : S₁ →+* S₂)
 (M : Type u) [gq M] [gr S₂ M] : gr S₁ M :=
 compHom M f
private lemma dd
 (e : a8 ≃+* a9) (h : IsLeftCoherentRing a8) : IsLeftCoherentRing a9:=by
 rw[bm] at h ⊢;intro q f;rcases h q (fun j=>e.symm (f j)) with⟨s,u⟩
 classical
 refine⟨s.image (fun a j=>e (a j)),?_⟩
 apply le_antisymm
 · rw[Submodule.span_le]
   rintro _ d
   rcases Finset.mem_image.1 d with⟨a,o,rfl⟩
   have k:a∈bK (fun j=>e.symm (f j)):=u▸io o;have l:(∑ j:Fin q,a j*e.symm (f j))=0:=k
   change(∑ j:Fin q,e (a j)*f j)=0;have:=i0 e l;simpa[map_sum,map_mul] using this
 · intro b w
   have n:(fun j=>e.symm (b j))∈span a8 (s:Set (Fin q->a8)):=by
    rw[u];change(∑ j:Fin q,e.symm (b j)*e.symm (f j))=0;have m:(∑ j:Fin q,b j*f j)=0:=w
    simpa[map_sum,map_mul] using i0 e.symm m
   let c:(Fin q->a8) →+ (Fin q->a9) :=⟨⟨fun a j=>e (a j),
     by ext j;simp⟩,fun t p=>by ext j;simp⟩
   have i:∀ a∈span a8 (s:Set (Fin q->a8)),
    c a∈span a9 (s.image c:Set (Fin q->a9)):=fun a o =>
    span_induction
     (fun x d=>io (Finset.mem_coe.2 (mem_image_of_mem c d)))
     (by rw[map_zero];exact Submodule.zero_mem _)
     (fun x y _ _ d v=>by rw[map_add];exact add_mem d v)
     (fun r x _ d=>by
      have:c (r•x)=e r•c x:=by ext j;simp[c]
      rw[this];exact Submodule.smul_mem _ _ d) o
   have g:c (fun j=>e.symm (b j))=b:=by ext j;simp[c]
   simpa[g,c] using i _ n
private lemma aX (e : a8 ≃+* a9) :
 IsLeftCoherentRing a8↔IsLeftCoherentRing a9 :=
 ⟨dd e,dd e.symm⟩
private def er (e : a8 ≃+* a9) :
 a8ᵐᵒᵖ ≃+* a9ᵐᵒᵖ where
 toFun x:=op (e (unop x))
 invFun y:=op (e.symm (unop y))
 left_inv x:=by simp
 right_inv y:=by simp
 map_mul' x y:=by simp
 map_add' x y:=by simp
private lemma c6 (e : a8 ≃+* a9) :
 IsRightCoherentRing a8↔IsRightCoherentRing a9 :=
 aX (er e)
private def cJ {a b : Type u} [Semiring a] [Semiring b]
 (e : a ≃+* b) (J : Type u) : gG a J ≃+* gG b J :=
 mapRingEquiv (J →₀ ℕ) e
private def bV {b c : Type u}
 [AddMonoid b] [AddMonoid c] (e : b ≃+ c) :
 gO ai b ≃+* gO ai c :=
 ofRingHom
  (mapDomainRingHom ai e.toAddMonoidHom)
  (mapDomainRingHom ai e.symm.toAddMonoidHom)
  (ringHom_ext (fun r=>by simp) (fun a=>by simp))
  (ringHom_ext (fun r=>by simp) (fun a=>by simp))
private def dS {a b : Type u}
 (e : a ≃ b) : gG ai a ≃+* gG ai b :=
 bV ai (domLCongr (R:=ℕ) (M:=ℕ) e).toAddEquiv
private def fg (S J : Type u) [Ring S] :
 (gG S J)ᵐᵒᵖ ≃+* gG Sᵐᵒᵖ J :=
 AddMonoidAlgebra.opRingEquiv.trans
  (bV Sᵐᵒᵖ ⟨⟨AddOpposite.unop,AddOpposite.op,fun _=>rfl,fun _=>rfl⟩,
    fun a b=>add_comm (AddOpposite.unop b) (AddOpposite.unop a)⟩)
private lemma c3
 (e : a8 ≃+* a9) : gV a8↔gV a9 :=
 ⟨fun h J=>(aX (cJ e J)).1 (h J),fun h J=>(aX (cJ e J)).2 (h J)⟩
private lemma de
 (e : a8 ≃+* a9) : gL a8↔gL a9 :=
 c3 (er e)
private lemma cl (e : a8 ≃+* a9)
 (P : Type u) [gq P] [gr a9 P] (k : @gB a8 _ P _ (av e.toRingHom P)) :
 gB a9 P:=by
 let _:gr a8 P:=av e.toRingHom P;refine Projective.of_lifting_property fun{A B} _ _ _ _ f g l=>?_
 let j:gr a8 A:=av e.toRingHom A;let h:gr a8 B:=av e.toRingHom B
 let d : @LinearMap a8 a8 _ _ (RingHom.id a8) A B _ _ j h :=
  @LinearMap.mk a8 a8 _ _ (RingHom.id a8) A B _ _ j h ⟨f,map_add f⟩ (fun r a=>f.map_smul (e r) a)
 let c : @LinearMap a8 a8 _ _ (RingHom.id a8) P B _ _ (av e.toRingHom P) h :=
  @LinearMap.mk a8 a8 _ _ (RingHom.id a8) P B _ _ (av e.toRingHom P) h
   ⟨g,map_add g⟩ (fun r x=>g.map_smul (e r) x)
 let _:=k;rcases projective_lifting_property d c l with⟨l₁,b⟩
 refine⟨⟨⟨l₁,
  map_add l₁⟩,
  fun s x=>by
   have i:=l₁.map_smul (e.symm s) x;change l₁ (e (e.symm s)•x)=e (e.symm s)•l₁ x at i
   simpa using i⟩,
  LinearMap.ext fun x=>hZ b x⟩
private lemma ez {b a : Type u} [Ring b] [Ring a] (e : b ≃+* a)
 (P : Type u) [gq P] [gr a P] (d : @Module.Finite b P _ _ (av e.toRingHom P)) :
 ip a P:=by
 rcases @Module.Finite.fg_top b P _ _ (av e.toRingHom P) d with⟨s,f⟩
 refine⟨⟨s,top_unique fun x (_:x∈(⊤ : gM a P))=>?_⟩⟩
 have g:x ∈ @span b P _ _ (av e.toRingHom P) (s:Set P):=by rw[f];trivial
 exact @span_induction b P _ _ (av e.toRingHom P) (s:Set P)
  (fun y _=>y∈span a (s:Set P))
  (fun y c=>io c) (Submodule.zero_mem _)
  (fun _ _ _ _=>add_mem) (fun r _ _ c=>Submodule.smul_mem _ (e r) c) x g
private lemma df {a b : Type u} [Ring a] [Ring b]
 (e : a ≃+* b) (M : Type u) [gq M] [gr b M] (o : @gE a M _ _ (av e.toRingHom M)) :
 gE b M:=by
 rcases o with⟨s,B,⟨t,q⟩⟩
 refine⟨s,top_unique fun x _=>?_,?_⟩
 · have E:x ∈ @span a M _ _ (av e.toRingHom M) (s:Set M):=by
    rw[B];trivial
   exact @span_induction a M _ _ (av e.toRingHom M) (s:Set M)
    (fun y _=>y∈span b (s:Set M))
    (fun y k=>io k) (Submodule.zero_mem _)
    (fun _ _ _ _=>add_mem) (fun r _ _ k=>Submodule.smul_mem _ (e r) k) x E
 · classical
   let c:(s →₀ a) →+ (s →₀ b) :=Finsupp.mapRange.addMonoidHom e.toAddMonoidHom
   refine⟨t.image c,le_antisymm ?_ ?_⟩
   · rw[Submodule.span_le]
     rintro _ z
     rcases Finset.mem_image.1 z with⟨u,n,rfl⟩
     have l:u∈_:=q▸io n;have h:u.sum (fun i r=>e r•(i:M))=0:=l;change(c u).sum (fun i r=>r•(i:M))=0
     simpa[c,Finsupp.sum_mapRange_index] using h
   · intro v D;let g:(s →₀ b) →+ (s →₀ a) :=Finsupp.mapRange.addMonoidHom e.symm.toAddMonoidHom
     have p:g v∈span a (t:Set (s →₀ a)):=by
      rw[q];have j:v.sum (fun i r=>r•(i:M))=0:=D;change(g v).sum (fun i r=>e r•(i:M))=0
      simpa[g,Finsupp.sum_mapRange_index] using j
     have f:∀ u∈span a (t:Set (s →₀ a)),
      c u∈span b (t.image c:Set (s →₀ b)):=fun u n =>
      span_induction
       (fun w m=>io (Finset.mem_coe.2 (mem_image_of_mem c m)))
       (by rw[map_zero];exact Submodule.zero_mem _)
       (fun _ _ _ _ A F=>by rw[map_add];exact add_mem A F)
       (fun r w _ m=>by
        have:c (r•w)=e r•c w:=by ext i;simp[c]
        rw[this];exact Submodule.smul_mem _ _ m) n
     have d:c (g v)=v:=by ext i;simp[c,g]
     simpa[d] using f _ p
private lemma cX {b a : Type u} [Ring b] [Ring a] (e : b ≃+* a) :
 ∀{n:ℕ} (M:Type u) [gq M] [gr a M], @gC b _ n M _ (av e.toRingHom M)->gC a n M
 | 0,M,_,_,h=>by
  cases h with
  | zero _ hP=>exact .zero M (cl e M hP)
 | n+1,M,_,_,h=>by
  cases h with
  | succ _ P K i p hP hi hp hex hK =>
   let _:gr a P:=av e.symm.toRingHom P;let _:gr a K:=av e.symm.toRingHom K
   have hP':gB a P:=by
    refine cl e P ?_
    convert hP;ext r x;change e.symm (e r)•x=r•x;simp
   let d:K →ₗ[a] P :=⟨⟨i,
  map_add i⟩,fun s k=>i.map_smul (e.symm s) k⟩
   let f:P →ₗ[a] M :={
     toFun:=p,map_add':=map_add p,
     map_smul':=fun s x=>by
      let _:gr b M:=av e.toRingHom M
      exact(p.map_smul (e.symm s) x).trans (by
       change e (e.symm s)•p x=s•p x;rw[e.apply_symm_apply])}
   have c:range d=ker f :=SetLike.ext fun x=>SetLike.ext_iff.1 hex x
   have g : @gC b _ n K _ (av e.toRingHom K):=by convert hK;ext r k;change e.symm (e r)•k=r•k;simp
   exact .succ M P K d f hP' hi hp c (cX e K g)
private lemma br (e : a8 ≃+* a9)
 (g : ℕ) : gD a8 g↔gD a9 g :=
 ⟨fun h M _ _=>cX e M (@h M _ (av e.toRingHom M)),fun h M _ _=>cX e.symm M
   (@h M _ (av e.symm.toRingHom M))⟩
private lemma cL (e : a8 ≃+* a9)
 (g : ℕ) : gK a8 g↔gK a9 g :=
 br (er e) g
private lemma cx {b a : Type u} [Ring b] [Ring a] (e : b ≃+* a) :
 ∀{n:ℕ} (M:Type u) [gq M] [gr a M],
  @HasFGLeftProjRes b _ n M _ (av e.toRingHom M)->HasFGLeftProjRes a n M
 | 0,M,_,_,h=>by
  cases h with
  | zero _ hF hP =>exact .zero M (ez e M hF) (cl e M hP)
 | n+1,M,_,_,h=>by
  cases h with
  | succ _ P K i p hF hP hi hp hex hK =>
   let _:gr a P:=av e.symm.toRingHom P;let _:gr a K:=av e.symm.toRingHom K
   have hmodP:av e.toRingHom P = ‹_› := by ext r x;change e.symm (e r)•x=r•x;simp
   have j:ip a P:=ez e P (by convert hF)
   have f:gB a P:=cl e P (by convert hP)
   let c:K →ₗ[a] P :=⟨⟨i,
  map_add i⟩,fun s k=>i.map_smul (e.symm s) k⟩
   let d:P →ₗ[a] M :={
     toFun:=p,map_add':=map_add p,
     map_smul':=fun s x=>by
      let _:gr b M:=av e.toRingHom M
      exact(p.map_smul (e.symm s) x).trans (by
       change e (e.symm s)•p x=s•p x;rw[e.apply_symm_apply])}
   have g : @HasFGLeftProjRes b _ n K _ (av e.toRingHom K):=by
    convert hK;ext r k;change e.symm (e r)•k=r•k;simp
   exact .succ M P K c d j f hi hp
    (SetLike.ext fun x=>SetLike.ext_iff.1 hex x)
    (cx e K g)
private lemma cs
 (e : a8 ≃+* a9) : IsLeftRegularCoherentRing a8↔IsLeftRegularCoherentRing a9:=by
 refine⟨fun⟨g,d⟩=>⟨(aX e).1 g,fun M _ _ c=>?_⟩,fun⟨g,d⟩=>⟨(aX e).2 g,fun M _ _ c=>?_⟩⟩
 · have b : @gE a8 M _ _ (av e.toRingHom M):=by
    have h := @df a9 a8 _ _ e.symm M _ (av e.toRingHom M)
    apply h;convert c;ext s x;change e (e.symm s)•x=s•x;simp
   rcases @d M _ (av e.toRingHom M) b with⟨n,f⟩
   exact⟨n,cx e M f⟩
 · have a : @gE a9 M _ _ (av e.symm.toRingHom M):=by
    have h := @df a8 a9 _ _ e M _ (av e.symm.toRingHom M)
    apply h;convert c;ext r x;change e.symm (e r)•x=r•x;simp
   rcases @d M _ (av e.symm.toRingHom M) a with⟨n,f⟩
   exact⟨n,cx e.symm M f⟩
private lemma e6
 (e : a8 ≃+* a9) : IsRightRegularCoherentRing a8↔IsRightRegularCoherentRing a9 :=
 cs (er e)
private lemma cy
 (e : a8 ≃+* a9) :
 gJ a8↔gJ a9 :=
 and_congr (c3 e)
  (forall_congr' fun n =>
   cs (cJ e (ULift.{u} (Fin n))))
private lemma dG
 (e : a8 ≃+* a9) :
 gX a8↔gX a9 :=
 cy (er e)
private lemma bd {motive : al a0 a1 → Prop} (z : al a0 a1)
 (h0 : motive 0) (hof : ∀ k x, motive (ay a0 a1 k x))
 (hadd : ∀ a b, motive a → motive b → motive (a + b)) : motive z :=
 @DirectSum.induction_on ℕ (am a0 a1) _ _ motive z h0 hof hadd
private def aw (n : ℕ) : al a0 a1 →+ am a0 a1 n :=
 (DirectSum.component ℤ ℕ (am a0 a1) n).toAddMonoidHom
private lemma aJ (n : ℕ) (x : am a0 a1 n) :
 aw n (ay a0 a1 n x)=x :=
 DirectSum.of_eq_same (β:=am a0 a1) n x
private lemma aC {m n : ℕ} (h : m ≠ n) (x : am a0 a1 m) :
 aw n (ay a0 a1 m x)=0 :=
 DirectSum.of_eq_of_ne (β:=am a0 a1) m n x h.symm
private lemma fh {a b : al a0 a1}
 (h : ∀ n : ℕ, aw n a = aw n b) : a=b :=
 DFinsupp.ext h
private def be (d : ℕ) (z : al a0 a1) : Prop := ∀ n:ℕ,d<n->aw n z=0
private lemma cF (z : al a0 a1) :
 ∃ d:ℕ,be d z:=by
 refine bd (motive:=fun w=>∃ d,be d w) z ⟨0,fun n _=>map_zero _⟩
  (fun m x=>⟨m,fun n c=>aC (Nat.ne_of_lt c) x⟩) ?_
 rintro a b ⟨da,g⟩ ⟨db,f⟩
 refine⟨max da db,fun n e=>?_⟩
 rw[map_add,g n (lt_of_le_of_lt (le_max_left _ _) e),
  f n (lt_of_le_of_lt (le_max_right _ _) e),add_zero]
private lemma dN {a b : ℕ} (h : a ≤ b) {z : al a0 a1}
 (hz : be a z) : be b z :=
 fun n hn=>hz n (lt_of_le_of_lt h hn)
private lemma e7 (d : ℕ) : be d (0:al a0 a1) := fun n _=>map_zero (aw n)
private lemma es {d : ℕ} {a b : al a0 a1}
 (ha : be d a) (hb : be d b) : be d (a+b) :=
 fun n hn=>by rw[map_add,ha n hn,hb n hn,add_zero]
private lemma fZ {d : ℕ} {a b : al a0 a1}
 (ha : be d a) (hb : be d b) : be d (a-b) :=
 fun n hn=>by rw[map_sub,ha n hn,hb n hn,sub_zero]
private lemma cm (r : a0) (n : ℕ) (z : al a0 a1) :
 aw n (ao a0 a1 r*z)=r•aw n z:=by
 rw[cf];refine bd (motive:=fun w=>aw n (bv r w)=r•aw n w) z
  (by simp) (fun m x=>?_)
  (fun a b d c=>by rw[map_add,map_add,d,c,map_add,smul_add])
 rw[b9];by_cases h:m=n
 · subst h;rw[aJ,aJ]
 · rw[aC h,aC h,smul_zero]
private def aW {R M d : Type u} [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (s : M →ₗ[Rᵐᵒᵖ] (d →₀ Rᵐᵒᵖ)) (i : d) : al R M →+ al R M :=
 cW fun k =>
  match k with
  | 0=>0
  | n+1 =>
   ej R
    ⟨⟨fun m =>
     {
      toFun:=fun y=>ao R M (unop (s m i))*ay R M n y,
      map_zero':=by simp,
      map_add':=fun a c=>by rw[map_add,mul_add]},
     by ext y;simp⟩,fun b e=>by ext y;simp[add_mul]⟩
    (fun r m y=>by
     change ao R M (unop (s (op r•m) i))*ay R M n y =ao R M (unop (s m i))*ay R M n (r•y)
     rw[map_smul,Finsupp.smul_apply,smul_eq_mul,unop_mul,unop_op,map_mul,mul_assoc,cf (r:=r),b9])
private lemma eT {R M h : Type u} [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (s : M →ₗ[Rᵐᵒᵖ] (h →₀ Rᵐᵒᵖ)) (i : h) {a : al R M} (l : aw 0 a = 0)
 (b : al R M) :
 aW s i (a*b)=aW s i a*b:=by
 have c:∀(m:M) (z:al R M),aW s i (ci m z)=ao R M (unop (s m i))*z:=fun m z =>
  bd (motive:=fun w=>aW s i (ci m w) =ao R M (unop (s m i))*w) z (by simp)
   (fun n y=>by
    rw[bp];exact(bs _ (n+1) (b5 R M m y)).trans (bn R _ _ m y))
   (fun u v e g=>by rw[map_add,map_add,e,g,mul_add])
 have d:a-ay R M 0 (aw 0 a)=a:=by rw[l,map_zero,sub_zero]
 rw[←d]
 refine bd (motive:=fun w =>
  aW s i ((w-ay R M 0 (aw 0 w))*b) =aW s i (w-ay R M 0 (aw 0 w))*b) a (by simp) (fun k x=>?_)
  (fun u v e g=>by
   have f:u+v-ay R M 0 (aw 0 (u+v)) =(u-ay R M 0 (aw 0 u))+(v-ay R M 0 (aw 0 v)):=by
    simp only[map_add];abel
   rw[f,add_mul,map_add,e,g,map_add,add_mul])
 cases k with
 | zero=>rw[aJ,sub_self,zero_mul,map_zero,zero_mul]
 | succ k =>
  rw[aC (succ_ne_zero k),map_zero,sub_zero];refine hZ
   (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(aW s i).comp ((flip (aV R M) b).comp (ay R M (k+1))))
    (g₂:=(mulRight b).comp ((aW s i).comp (ay R M (k+1))))
    fun m w=>?_) x
  change aW s i (aV R M (ay R M (k+1) (b5 R M m w)) b) =aW s i (ay R M (k+1) (b5 R M m w))*b
  have j:aW s i (ay R M (k+1) (b5 R M m w)) =ao R M (unop (s m i))*ay R M k w :=
   (bs _ (k+1) _).trans (bn R _ _ m w)
  rw[cv,c,j,mul_assoc];rfl
private lemma fz {R M g : Type u} [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (s : M →ₗ[Rᵐᵒᵖ] (g →₀ Rᵐᵒᵖ)) (i : g) {d : ℕ} {a : al R M}
 (p : be (d + 1) a) : be d (aW s i a):=by
 have e:∀ z:al R M,(∀ n,d+1<n->aw n z=0) -> ∀ n,d<n->aw n (aW s i z)=0:=by
  intro z h n f
  have c:aw n (aW s i z) =aw n (aW s i (ay R M (n+1) (aw (n+1) z))):=by
   refine bd (motive:=fun w=>aw n (aW s i w) =aw n (aW s i (ay R M (n+1) (aw (n+1) w)))) z
    (by simp) (fun k x=>?_)
    (fun u v o l=>by simp only[map_add];rw[o,l])
   cases k with
   | zero =>
    rw[aC (zero_ne_add_one n),map_zero,map_zero,map_zero];change aw n (cW _ (ay R M 0 x))=0
    rw[bs];exact map_zero _
   | succ k =>
    by_cases b:k=n
    · subst b;rw[aJ]
    · rw[aC (fun q=>b (Nat.succ.inj q)),map_zero,map_zero,map_zero]
      refine hZ
       (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(aw n).comp ((aW s i).comp (ay R M (k+1)))) (g₂:=0)
        fun m w=>?_) x
      change aw n (aW s i (ay R M (k+1) (b5 R M m w)))=0
      have j:aW s i (ay R M (k+1) (b5 R M m w)) =ao R M (unop (s m i))*ay R M k w :=
       (bs _ (k+1) _).trans (bn R _ _ m w)
      rw[j,cm,aC b,smul_zero]
  rw[c,h (n+1) (Nat.succ_lt_succ f),map_zero,map_zero,map_zero]
 exact e a p
private lemma f0 {R M o : Type u} [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (p : (o →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M) (s : M →ₗ[Rᵐᵒᵖ] (o →₀ Rᵐᵒᵖ))
 (H : p.comp s = ii) (a : al R M) (L : aw 0 a = 0) :
 ∃ F:gI o,(∀ i∉F,aW s i a=0) ∧ a=∑ i∈F,ar R M (p (Finsupp.single i 1))*aW s i a:=by
 classical
 suffices y:∀ z:al R M,∃ F:gI o,(∀ i∉F,aW s i z=0) ∧z-ay R M 0 (aw 0 z) =
    ∑ i∈F,ar R M (p (Finsupp.single i 1))*aW s i z by
  rcases y a with⟨F,D,l⟩
  rw[L,map_zero,sub_zero] at l;exact⟨F,D,l⟩
 intro z
 refine bd (motive:=fun w=>∃ F:gI o,(∀ i∉F,aW s i w=0) ∧w-ay R M 0 (aw 0 w) =
   ∑ i∈F,ar R M (p (Finsupp.single i 1))*aW s i w) z
  ⟨∅,fun _ _=>map_zero _,by simp⟩
  (fun k x=>?_)
  (fun u v ⟨Fu,n,q⟩ ⟨Fv,g,t⟩=>by
   refine⟨Fu ∪ Fv,fun i hi=>by
    rw[map_add,n i (fun h=>hi (mem_union_left _ h)),
     g i (fun h=>hi (mem_union_right _ h)),add_zero],?_⟩
   have J:(∑ i∈Fu ∪ Fv,ar R M (p (Finsupp.single i 1))*aW s i u) =
    ∑ i∈Fu,ar R M (p (Finsupp.single i 1))*aW s i u :=
    (sum_subset Finset.subset_union_left fun i _ hi=>by
     rw[n i hi,mul_zero]).symm
   have I:(∑ i∈Fu ∪ Fv,ar R M (p (Finsupp.single i 1))*aW s i v) =
    ∑ i∈Fv,ar R M (p (Finsupp.single i 1))*aW s i v :=
    (sum_subset Finset.subset_union_right fun i _ hi=>by
     rw[g i hi,mul_zero]).symm
   have e:u+v-ay R M 0 (aw 0 (u+v)) =(u-ay R M 0 (aw 0 u))+(v-ay R M 0 (aw 0 v)):=by
    simp only[map_add];abel
   rw[e,q,t,←J,←I,←iv];exact sum_congr rfl fun i _=>by rw[map_add,mul_add])
 cases k with
 | zero =>exact⟨∅,fun i _=>bs _ 0 x,by rw[aJ,sub_self,sum_empty]⟩
 | succ k =>
  rcases bT (b6.raw (R:=R) (N:=M) (M:=am R M k) x) with
   ⟨r,c,A,B⟩
  have K:x=∑ j:Fin r,b5 R M (c j) (A j):=by
   let mkH:BimodTensor R M (am R M k) →+ am R M (k+1) :=⟨⟨b6.mk,
  rfl⟩,fun _ _=>rfl⟩
   change mkH (b6.raw x)=_;rw[B,map_sum];rfl
  let F:gI o:=Finset.univ.biUnion fun j:Fin r=>(s (c j)).support
  have f:∀(m:M) (w:am R M k) (i:o),aW s i (ay R M (k+1) (b5 R M m w)) =
    ao R M (unop (s m i))*ay R M k w :=
   fun m w i=>(bs _ (k+1) _).trans (bn R _ _ m w)
  refine⟨F,fun i hi=>?_,?_⟩
  · rw[K,map_sum,map_sum];refine sum_eq_zero fun j _=>?_
    have P:s (c j) i=0:=Finsupp.notMem_support_iff.1 fun O =>
     hi (Finset.mem_biUnion.2 ⟨j,mem_univ j,O⟩)
    rw[f,P,unop_zero,map_zero,zero_mul]
  · rw[aC (succ_ne_zero k),map_zero,sub_zero,K,map_sum];simp only[map_sum,mul_sum];rw[sum_comm]
    refine sum_congr rfl fun j _=>?_
    have e:(s (c j)).support⊆F:=fun i hi =>Finset.mem_biUnion.2 ⟨j,mem_univ j,hi⟩
    have b:∀ i:o,ar R M (p (Finsupp.single i 1)) *aW s i (ay R M (k+1) (b5 R M (c j) (A j))) =
      ar R M (p (Finsupp.single i (s (c j) i)))*ay R M k (A j):=fun i=>by
     rw[f,←mul_assoc,←bF,op_unop,←map_smul,smul_single,smul_eq_mul,mul_one]
    have d:(∑ i∈F,ar R M (p (Finsupp.single i 1)) *aW s i (ay R M (k+1) (b5 R M (c j) (A j)))) =
     ∑ i∈(s (c j)).support,ar R M (p (Finsupp.single i (s (c j) i)))*ay R M k (A j):=by
     rw[←sum_subset e]
     · exact sum_congr rfl fun i _=>b i
     · intro i _ hi;rw[b,Finsupp.notMem_support_iff.1 hi,single_zero,map_zero,map_zero,zero_mul]
    rw[d,←sum_mul,←map_sum,←map_sum]
    have G:(∑ i∈(s (c j)).support,Finsupp.single i (s (c j) i))=s (c j) :=sum_single (s (c j))
    have E:p (s (c j))=c j:=LinearMap.congr_fun H (c j);rw[G,E,bx,bp]
private lemma bE (R M : Type u) [Ring R] [IsNoetherianRing R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] :
 IsLeftCoherentRing (gz R M):=by
 classical
 rw[aX (bX R M),bm];intro q f;let T:=al R M;let K:gM T (Fin q->T):=bK f
 let pM:(M →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M:=linearCombination Rᵐᵒᵖ id
 rcases projective_lifting_property pM ii (cV Rᵐᵒᵖ M) with⟨sM,kl⟩
 let L_inf:gM R (Fin q->R) :={
   carrier:={r | ∃ a∈K,∀ j,aw 0 (a j)=r j},
   add_mem':=fun{ke kf} ⟨k5,E,k4⟩ ⟨Y,J,W⟩ =>⟨k5+Y,K.add_mem E J,fun j=>by simp[k4 j,W j]⟩,
   zero_mem':=⟨0,K.zero_mem,fun j=>map_zero _⟩,
   smul_mem':=fun c {r} ⟨a,H,h⟩ =>
    ⟨ao R M c•a,K.smul_mem _ H,fun j=>by
     change aw 0 (ao R M c*a j)=c*r j;rw[cm,h j];rfl⟩}
 let P:ℕ->gM R (Fin q->R):=fun m =>
  {
   carrier:={r | ∃ a∈K,(∀ j,be m (a j))∧∀ j,aw 0 (a j)=r j},
   add_mem':=fun{ke kf} ⟨k5,E,s,k4⟩ ⟨Y,J,o,W⟩ =>
    ⟨k5+Y,K.add_mem E J,fun j=>es (s j) (o j),fun j=>by simp[k4 j,W j]⟩,
   zero_mem':=⟨0,K.zero_mem,fun _=>e7 m,fun _=>map_zero _⟩,
   smul_mem':=fun c {r} ⟨a,H,hd,h⟩ =>
    ⟨ao R M c•a,K.smul_mem _ H,fun j n hn=>by
      change aw n (ao R M c*a j)=0;rw[cm,hd j n hn,smul_zero],
     fun j=>by
      change aw 0 (ao R M c*a j)=c*r j;rw[cm,h j];rfl⟩}
 have V:L_inf.FG:=IsNoetherian.noetherian L_inf;rcases V with⟨g,O⟩
 have k:∀ r:g,∃ a∈K,∀ j,aw 0 (a j)=r.1 j:=fun r=>by have U:r.1∈L_inf:=O▸io r.2;exact U
 let e:g->(Fin q->T):=fun r=>Classical.choose (k r);have v:∀ r:g,e r∈K:=fun r=>(h9 (k r)).1
 have z:∀(r:g) j,aw 0 (e r j)=r.1 j:=fun r =>(h9 (k r)).2
 have b:∀ a:Fin q->T,∃ d:ℕ,∀ j,be d (a j):=fun a =>
  ⟨Finset.univ.sup fun j=>Classical.choose (cF (a j)),fun j =>
   dN (le_sup (f:=fun i=>Classical.choose (cF (a i))) (mem_univ j)) (h9 (cF (a j)))⟩
 let D:ℕ:=Finset.univ.sup fun r:g=>Classical.choose (b (e r))
 have w:∀(r:g) j,be D (e r j):=fun r j =>
  dN (le_sup (f:=fun x:g=>Classical.choose (b (e x))) (mem_univ r)) (h9 (b (e r)) j)
 let S:∀ m:ℕ,gI (Fin q->R):=fun m =>Classical.choose (IsNoetherian.noetherian (P m))
 have k2:∀ m:ℕ,span R (S m:Set (Fin q->R))=P m:=fun m =>h9 (IsNoetherian.noetherian (P m))
 have l:∀(m:ℕ) (r:S m),∃ a∈K,(∀ j,be m (a j))∧∀ j,aw 0 (a j)=r.1 j:=fun m r=>by
  have U:r.1∈P m:=k2 m▸io r.2;exact U
 let k8:∀ m:ℕ,S m->(Fin q->T):=fun m r=>Classical.choose (l m r)
 let G:gI (Fin q->T) :=(Finset.univ.image e) ∪ ((iq (D+1)).biUnion fun m=>Finset.univ.image (k8 m))
 have Q:(G:Set (Fin q->T))⊆K:=by
  intro a H;rcases Finset.mem_union.1 H with h1 | h2
  · rcases Finset.mem_image.1 h1 with⟨r,_,rfl⟩
    exact v r
  · rcases Finset.mem_biUnion.1 h2 with⟨m,_,U⟩
    rcases Finset.mem_image.1 U with⟨r,_,rfl⟩
    exact(h9 (l m r)).1
 refine⟨G,le_antisymm (Submodule.span_le.2 Q) ?_⟩
 have k0:∀(d:ℕ) (a:Fin q->T),a∈K->(∀ j,be d (a j)) -> ∃ u∈span T (G:Set (Fin q->T)),
   (∀ j,be d (u j))∧∀ j,aw 0 (u j)=aw 0 (a j):=by
  intro d a H t;by_cases kj:d≤D
  · have k1:(fun j=>aw 0 (a j))∈span R (S d:Set (Fin q->R)):=by
     rw[k2 d];exact⟨a,H,t,fun _=>rfl⟩
    refine span_induction
     (p:=fun r _=>∃ u∈span T (G:Set (Fin q->T)),(∀ j,be d (u j))∧∀ j,aw 0 (u j)=r j)
     ?_ ⟨0,Submodule.zero_mem _,fun _=>e7 d,fun _=>map_zero _⟩
     (fun _ _ _ _ ⟨Z,L,s,A⟩ ⟨k6,I,o,y⟩ =>
      ⟨Z+k6,add_mem L I,fun j=>es (s j) (o j),fun j=>by simp[A j,y j]⟩)
     (fun c r _ ⟨u,U,B,hc⟩ =>
      ⟨ao R M c•u,Submodule.smul_mem _ _ U,fun j n hn=>by
        change aw n (ao R M c*u j)=0;rw[cm,B j n hn,smul_zero],
       fun j=>by
        change aw 0 (ao R M c*u j)=c*r j;rw[cm,hc j];rfl⟩) k1
    intro r hr;have hsp:=h9 (l d ⟨r,hr⟩)
    refine⟨k8 d ⟨r,hr⟩,io (Finset.mem_coe.2 (mem_union_right _ (Finset.mem_biUnion.2
      ⟨d,Finset.mem_range.2 (lt_succ_of_le kj),mem_image_of_mem _ (mem_univ _)⟩))),hsp.2.1,hsp.2.2⟩
  · have kh:D≤d:=Nat.le_of_not_ge kj
    have k1:(fun j=>aw 0 (a j))∈span R (g:Set (Fin q->R)):=by rw[O];exact⟨a,H,fun _=>rfl⟩
    refine span_induction
     (p:=fun r _=>∃ u∈span T (G:Set (Fin q->T)),(∀ j,be d (u j))∧∀ j,aw 0 (u j)=r j)
     ?_ ⟨0,Submodule.zero_mem _,fun _=>e7 d,fun _=>map_zero _⟩
     (fun _ _ _ _ ⟨Z,L,s,A⟩ ⟨k6,I,o,y⟩ =>
      ⟨Z+k6,add_mem L I,fun j=>es (s j) (o j),fun j=>by simp[A j,y j]⟩)
     (fun c r _ ⟨u,U,B,hc⟩ =>
      ⟨ao R M c•u,Submodule.smul_mem _ _ U,fun j n hn=>by
        change aw n (ao R M c*u j)=0;rw[cm,B j n hn,smul_zero],
       fun j=>by
        change aw 0 (ao R M c*u j)=c*r j;rw[cm,hc j];rfl⟩) k1
    intro r hr
    exact⟨e ⟨r,hr⟩,io (Finset.mem_coe.2 (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))),
     fun j=>dN kh (w ⟨r,hr⟩ j),z ⟨r,hr⟩⟩
 have kd:∀(d:ℕ) (a:Fin q->T),a∈K->(∀ j,be d (a j)) ->a∈span T (G:Set (Fin q->T)):=by
  intro d
  induction d with
  | zero =>
   intro a H t;rcases k0 0 a H t with⟨u,ka,B,kb⟩
   have km:a=u:=by
    ext j;apply fh;intro n
    cases n with
    | zero=>exact(kb j).symm
    | succ n=>rw[t j (n+1) (zero_lt_succ n),B j (n+1) (zero_lt_succ n)]
   rwa[km]
  | succ d ih =>
   intro a H t;rcases k0 (d+1) a H t with⟨u,ka,B,kb⟩
   let N:Fin q->T:=a-u;have kk:N∈K:=K.sub_mem H (Submodule.span_le.2 Q ka)
   have k9:∀ j,aw 0 (N j)=0:=fun j=>by change aw 0 (a j-u j)=0;rw[map_sub,kb j,sub_self]
   have kg:∀ j,be (d+1) (N j):=fun j=>fZ (t j) (B j);have k3:=fun j=>f0 pM sM kl (N j) (k9 j)
   let F:gI M:=Finset.univ.biUnion fun j=>Classical.choose (k3 j)
   have ko:∀ m:M,(fun j=>aW sM m (N j))∈K:=fun m=>by
    change(∑ j:Fin q,aW sM m (N j)*f j)=0;have kc:(∑ j:Fin q,N j*f j)=0:=kk;have:=i0 (aW sM m) kc
    rw[map_zero,map_sum] at this;rw[←this];exact sum_congr rfl fun j _=>(eT sM m (k9 j) (f j)).symm
   have kn:∀(m:M) j,be d (aW sM m (N j)):=fun m j =>fz sM m (kg j)
   have k7:N=∑ m∈F,ar R M (pM (Finsupp.single m 1))•(fun j=>aW sM m (N j)):=by
    ext j
    rw[Finset.sum_apply];change N j=∑ m∈F,ar R M (pM (Finsupp.single m 1))*aW sM m (N j)
    have hsp:=h9 (k3 j)
    rw[←sum_subset (show Classical.choose (k3 j)⊆F from fun m U =>
     Finset.mem_biUnion.2 ⟨j,mem_univ j,U⟩)]
    · exact hsp.2
    · intro m _ U;rw[hsp.1 m U,mul_zero]
   have ki:N∈span T (G:Set (Fin q->T)):=by
    rw[k7];exact Submodule.sum_mem _ fun m _ =>Submodule.smul_mem _ _ (ih _ (ko m) (kn m))
   have:a=N+u:=by simp[N]
   rw[this];exact add_mem ki ka
 intro a H;rcases b a with⟨d,t⟩
 exact kd d a H t
private lemma e8 (R N M : Type u) [Ring R]
 [gq N] [gr Rᵐᵒᵖ N] [gB Rᵐᵒᵖ N] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] :
 gB Rᵐᵒᵖ (b6 R N M):=by
 refine Projective.of_lifting_property fun{A B} _ _ _ _ f g J=>?_
 let d:N →+ (M →ₗ[Rᵐᵒᵖ] B) :=⟨⟨fun n =>
   {
    toFun:=fun m=>g (ap R n m),
    map_add':=fun D z=>by rw[aY,map_add],
    map_smul':=fun r m=>by rw[←cE,map_smul];rfl},
   LinearMap.ext fun m=>(i0 g (aZ R m)).trans (map_zero g)⟩,fun l o=>LinearMap.ext fun m =>
    (i0 g (b4 R l o m)).trans (map_add g _ _)⟩
 have e:∀(r:R) (n:N) (m:M),d (op r•n) m=d n (r•m):=fun r n m =>i0 g (bW R r n m)
 classical
 let E:(N →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] N:=linearCombination Rᵐᵒᵖ id
 rcases projective_lifting_property E ii (cV Rᵐᵒᵖ N) with⟨sN,G⟩
 have k:∀ n:N,∃ K:M →ₗ[Rᵐᵒᵖ] A,f.comp K=d n:=fun n =>projective_lifting_property f (d n) J
 let freeMap:(N →₀ Rᵐᵒᵖ) →+ (M →ₗ[Rᵐᵒᵖ] A) :={
   toFun:=fun u =>
    ⟨⟨fun m=>u.sum fun n r=>Classical.choose (k n) (unop r•m),fun D z=>by
      rw[Finsupp.sum,Finsupp.sum,Finsupp.sum,←iv]
      exact sum_congr rfl fun n _=>by rw[smul_add,map_add]⟩,
     fun c m=>by
      dsimp only;rw[Finsupp.sum,Finsupp.sum,Finset.smul_sum]
      exact sum_congr rfl fun n _=>by
       rw[smul_comm (unop (u n)) c m,(Classical.choose (k n)).map_smul];rfl⟩,
   map_zero':=LinearMap.ext fun m =>
    sum_zero_index (h:=fun n (r:Rᵐᵒᵖ)=>Classical.choose (k n) (unop r•m)),
   map_add':=fun q t=>LinearMap.ext fun m =>
    sum_add_index' (f:=q) (g:=t)
     (h:=fun n r=>Classical.choose (k n) (unop r•m))
     (fun n=>by rw[unop_zero,zero_smul,map_zero])
     (fun n H I=>by rw[unop_add,add_smul,map_add])}
 have i:∀(r:R) (u:N →₀ Rᵐᵒᵖ) (m:M),freeMap (op r•u) m=freeMap u (r•m):=fun r u m=>by
  refine(Finsupp.sum_smul_index' (g:=u) (b:=op r) (h:=fun n c=>Classical.choose (k n) (unop c•m))
   (fun _=>by simp)).trans ?_
  exact sum_congr rfl fun n _=>by change Classical.choose (k n) ((unop (u n)*r)•m)=_;rw[mul_smul]
 let j:N →+ (M →ₗ[Rᵐᵒᵖ] A):=freeMap.comp sN.toAddMonoidHom
 have v:∀ n m,f (j n m)=d n m:=fun n m=>by
  have w:∀ u:N →₀ Rᵐᵒᵖ,f (freeMap u m)=d (E u) m:=fun u=>by
   induction u using induction_linear with
   | zero=>simp[freeMap]
   | add q t s p=>simp only[map_add,LinearMap.add_apply] at s p ⊢;rw[s,p]
   | single y r =>
    have F:∀ x,f (Classical.choose (k y) x)=d y x :=fun x=>LinearMap.congr_fun (h9 (k y)) x
    change f ((Finsupp.single y r).sum fun n c =>
     Classical.choose (k n) (unop c•m))=d (E (Finsupp.single y r)) m
    rw[sum_single_index (by simp),F,Finsupp.linearCombination_single,id_eq]
    exact(e r.unop y m).symm
  exact(w (sN n)).trans (by rw[show E (sN n)=n from LinearMap.congr_fun G n])
 let lAdd:b6 R N M →+ A :=ej R
   ⟨⟨fun n=>(j n).toAddMonoidHom,
    by ext m;simp⟩,fun l o=>by ext m;simp⟩
   (fun r n m=>by
    change freeMap (sN (op r•n)) m=freeMap (sN n) (r•m);rw[sN.map_smul,i])
 refine⟨{
  toFun:=lAdd,
  map_add':=map_add lAdd,
  map_smul':=fun r x =>
   hZ
    (aB (g₁:=lAdd.comp ⟨⟨fun u=>r•u,smul_zero r⟩,smul_add r⟩) (g₂:=(⟨⟨fun a:A=>r•a,smul_zero r⟩,
      smul_add r⟩:A →+ A).comp lAdd)
     fun n m=>by
      change lAdd (r•ap R n m)=r•lAdd (ap R n m);rw[cE,bn,bn];exact(j n).map_smul r m) x},
  LinearMap.ext fun x =>
   hZ
    (aB (g₁:=f.toAddMonoidHom.comp lAdd) (g₂:=g.toAddMonoidHom) fun n m=>by
      change f (lAdd (ap R n m))=g (ap R n m);rw[bn];exact v n m) x⟩
private lemma dH (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] :
 ∀ n:ℕ,gB Rᵐᵒᵖ (am R M n)
 | 0=>Projective.of_lifting_property fun{A B} _ _ _ _ f g hf=>by
  rcases hf (g 1) with⟨a,ha⟩
  refine⟨⟨⟨fun r=>op r•a,fun r s=>by rw[op_add,add_smul]⟩,fun r s=>by
    change op (s*unop r)•a=r•(op s•a);rw[←mul_smul];rfl⟩,
   LinearMap.ext fun r=>by
    have hgr:=g.map_smul (op r) (1:R);change g (1*r)=op r•g 1 at hgr;rw[one_mul] at hgr
    change f (op r•a)=g r;rw[f.map_smul,ha,hgr]⟩
 | n+1=>by let _:=dH R M n;exact e8 R M (am R M n)
private instance bY (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gr Rᵐᵒᵖ (al R M) :=
 compHom (al R M) (opRingEquiv':Rᵐᵒᵖ →+* (al R M)ᵐᵒᵖ)
where
 opRingEquiv':Rᵐᵒᵖ →+* (al R M)ᵐᵒᵖ :=⟨⟨⟨fun r=>op (ao R M (unop r)),
   by simp⟩,fun a b=>by simp⟩,by simp,fun a b=>by simp⟩
private lemma dj {R M : Type u} [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (r : Rᵐᵒᵖ) : ∀(n:ℕ) (x:am R M n),
  ay R M n x*ao R M (unop r)=ay R M n (r•x)
 | 0,x=>by change ao R M x*ao R M (unop r)=_;rw[←map_mul];rfl
 | n+1,x =>
  hZ
   (aB (R:=R) (N:=M) (M:=am R M n) (g₁:=(mulRight (ao R M (unop r))).comp (ay R M (n+1)))
    (g₂:=(ay R M (n+1)).comp ⟨⟨fun u=>r•u,
  smul_zero r⟩,smul_add r⟩) fun m w=>by
    change aV R M (ay R M (n+1) (b5 R M m w))
     (ao R M (unop r)) =
     ay R M (n+1) (r•ap R m w)
    have ih:aV R M (ay R M n w) (ao R M (unop r)) =ay R M n (r•w):=dj r n w;rw[cv,ih,bp,cE]) x
private lemma eC
 [gB adᵐᵒᵖ ae] :
 gB adᵐᵒᵖ (al ad ae):=by
 refine Projective.of_lifting_property fun{A B} _ _ _ _ f g h=>?_
 have b:∀ n:ℕ,∃ l:am ad ae n →ₗ[adᵐᵒᵖ] A,∀ x,f (l x)=g (ay ad ae n x):=fun n=>by
  let _:=dH ad ae n
  let j:am ad ae n →ₗ[adᵐᵒᵖ] B :={
    toFun:=fun x=>g (ay ad ae n x),
    map_add':=fun x y=>by rw[map_add,map_add],
    map_smul':=fun r x=>by
     rw[←dj];exact g.map_smul r (ay ad ae n x)}
  rcases projective_lifting_property f j h with⟨i,e⟩
  exact⟨i,fun x=>LinearMap.congr_fun e x⟩
 let a:al ad ae →+ A:=cW fun n=>(Classical.choose (b n)).toAddMonoidHom
 refine⟨{
  toFun:=a,
  map_add':=map_add a,
  map_smul':=fun r z=>bd (motive:=fun w=>a (r•w)=r•a w)
   z (by simp)
   (fun n x=>by
    change a (ay ad ae n x*ao ad ae (unop r)) =r•a (ay ad ae n x);rw[dj,bs,bs]
    exact(Classical.choose (b n)).map_smul r x)
   (fun u v c d=>by rw[smul_add,map_add,c,d,map_add,smul_add])},
  LinearMap.ext fun z=>bd (motive:=fun w=>f (a w)=g w) z (by simp)
   (fun n x=>by rw[bs];exact(h9 (b n)) x)
   (fun u v c d=>by simp only[map_add] at c d ⊢;rw[c,d])⟩
private lemma e9 (R S l : Type u) [Ring R] [Ring S]
 (k : R →+* S) (q : @gB R _ S _ (av k S)) :
 @gB R _ (l →₀ S) _ (av k (l →₀ S)):=by
 let _:gr R S:=av k S;let _:gr R (l →₀ S):=av k (l →₀ S)
 refine Projective.of_lifting_property fun{A B} _ _ _ _ f g o=>?_
 have hi:∀ i:l,∃ m:S →ₗ[R] A,∀ s,f (m s)=g (Finsupp.single i s):=fun i=>by
  let p:S →ₗ[R] B :={
    toFun:=fun s=>g (Finsupp.single i s),
    map_add':=fun a b=>by rw[single_add,map_add],
    map_smul':=fun r s=>by
     have:Finsupp.single i (k r*s)=r•Finsupp.single i s:=by
      change Finsupp.single i (k r*s)=k r•Finsupp.single i s;rw[smul_single,smul_eq_mul]
     change g (Finsupp.single i (k r*s))=r•g (Finsupp.single i s)
     rw[this];exact g.map_smul r (Finsupp.single i s)}
  rcases projective_lifting_property f p o with⟨m,n⟩
  exact⟨m,fun s=>LinearMap.congr_fun n s⟩
 let c:(l →₀ S) →+ A:=liftAddHom fun i=>(Classical.choose (hi i)).toAddMonoidHom
 refine⟨{
  toFun:=c,
  map_add':=map_add c,
  map_smul':=fun r u=>by
   induction u using induction_linear with
   | zero=>rw[smul_zero,map_zero,smul_zero]
   | add h j e d =>change c (r•(h+j))=r•c (h+j);rw[smul_add,map_add,map_add,smul_add,e,d];rfl
   | single i s =>
    change c (k r•Finsupp.single i s)=r•c (Finsupp.single i s);rw[smul_single,smul_eq_mul]
    simp only[c,liftAddHom_apply_single,toAddMonoidHom_coe]
    exact(Classical.choose (hi i)).map_smul r s},
  LinearMap.ext fun u=>by
   induction u using induction_linear with
   | zero=>simp
   | add h j e d=>simp only[LinearMap.comp_apply,map_add] at e d ⊢;rw[e,d]
   | single i s =>
    change f (c (Finsupp.single i s))=g (Finsupp.single i s)
    simp only[c,liftAddHom_apply_single,toAddMonoidHom_coe];exact h9 (hi i) s⟩
private instance g6 (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gr R (al R M) :=
 av (ao R M) (al R M)
private instance fS (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gw R (al R M)ᵐᵒᵖ (al R M) :=
 ⟨fun r t z=>(mul_assoc (ao R M r) z (unop t)).symm⟩
private instance gg (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gw (al R M) Rᵐᵒᵖ (al R M) :=
 ⟨fun t r z=>(mul_assoc t z (ao R M (unop r))).symm⟩
private abbrev b2 (R M L : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq L] [gr R L] : Type u :=
 b6 R (al R M) L
private instance gh (R M L : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq L] [gr R L] : gr (al R M) (b2 R M L) where
 smul t x:=⟨aI R (al R M) t x.raw⟩
 one_smul x:=i0 b6.mk ((bz R (al R M) _ L).one_smul x.raw)
 mul_smul a b x :=i0 b6.mk ((bz R (al R M) _ L).mul_smul a b x.raw)
 smul_zero _:=i0 b6.mk (map_zero _)
 smul_add _ x y:=i0 b6.mk (map_add _ x.raw y.raw)
 add_smul a b x :=i0 b6.mk ((bz R (al R M) _ L).add_smul a b x.raw)
 zero_smul x:=i0 b6.mk ((bz R (al R M) _ L).zero_smul x.raw)
private lemma eL (R M P : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq P] [gr R P] [gB R P] :
 gB (al R M) (b2 R M P):=by
 let T:=al R M;refine Projective.of_lifting_property fun{A B} _ _ _ _ f g j=>?_
 let _:gr R A:=av (ao R M) A;let _:gr R B:=av (ao R M) B
 let k:A →ₗ[R] B :=⟨⟨f,
   map_add f⟩,fun r a=>f.map_smul (ao R M r) a⟩
 let i:P →ₗ[R] B :={
   toFun:=fun x=>g (ap R (1:T) x),
   map_add':=fun x y=>(i0 g (aY R (1:T) x y)).trans (map_add g _ _),
   map_smul':=fun r x=>by
    rw[←bW R r (1:T) x];change g (ap R (op r•(1:T)) x)=ao R M r•g (ap R (1:T) x);rw[←g.map_smul]
    congr 2
    change(1:T)*ao R M r=ao R M r*(1:T);rw[one_mul,mul_one]}
 rcases projective_lifting_property k i j with⟨lR,d⟩
 obtain⟨lAdd,b⟩:∃ lAdd:b2 R M P →+ A,∀(s:T) (x:P),lAdd (ap R s x)=s•lR x :=⟨ej R ⟨⟨fun t =>
    {
     toFun:=fun x=>t•lR x,
     map_zero':=by rw[map_zero,smul_zero],
     map_add':=fun x y=>by rw[map_add,smul_add]},
    by ext x;simp⟩,fun h e=>by ext x;simp[add_smul]⟩
   (fun r t x=>by
    change(t*ao R M r)•lR x=t•lR (r•x);rw[lR.map_smul];change(t*ao R M r)•lR x=t•(ao R M r•lR x)
    rw[mul_smul]),
   bn R _ _⟩
 refine⟨{
  toFun:=lAdd,
  map_add':=map_add lAdd,
  map_smul':=fun t u =>
   hZ
    (aB (R:=R) (N:=T) (M:=P) (g₁:=lAdd.comp (⟨⟨fun v:b2 R M P=>t•v,smul_zero t⟩,smul_add t⟩ :
       b2 R M P →+ b2 R M P))
     (g₂:=(⟨⟨fun a:A=>t•a,smul_zero t⟩,smul_add t⟩:A →+ A).comp lAdd)
     fun s x=>by
      change lAdd (ap R (t*s) x)=t•lAdd (ap R s x);rw[b,b];exact mul_smul t s (lR x)) u},
  LinearMap.ext fun u =>
   hZ
    (aB (R:=R) (N:=T) (M:=P) (g₁:=f.toAddMonoidHom.comp lAdd) (g₂:=g.toAddMonoidHom) fun s x=>by
      change f (lAdd (ap R s x))=g (ap R s x)
      have c:(ap R s x:b2 R M P)=s•(ap R (1:T) x) :=
       i0 (fun t:T=>(ap R t x:b2 R M P)) (mul_one s).symm
      rw[b,map_smul,c,g.map_smul];exact i0 (s • ·) (LinearMap.congr_fun d x)) u⟩
private lemma dx (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] :
 ∀{n:ℕ} (L:Type u) [gq L] [gr R L], gC R n L->gC (al R M) n (b2 R M L)
 | 0,L,_,_,h=>by
  cases h with
  | zero _ hP =>let _:=hP;exact .zero _ (eL R M L)
 | n+1,L,_,_,h=>by
  cases h with
  | succ _ P K i p hP hi hp hex hK =>
   let _:=hP;let _:=eC R M;let T:=al R M
   let iT:b2 R M K →ₗ[T] b2 R M P :={
     toFun:=fun u=>⟨az ii i u.raw⟩,
     map_add':=fun u v=>i0 b6.mk (map_add _ u.raw v.raw),
     map_smul':=fun t u =>
      hZ
       (aB (R:=R) (N:=T) (M:=K) (g₁:=({
         toFun:=fun v:b2 R M K =>(⟨az ii i (t•v).raw⟩:b2 R M P),
         map_zero':=by rw[smul_zero];exact i0 b6.mk (map_zero _),
         map_add':=fun a b=>by
          rw[smul_add];exact i0 b6.mk (map_add _ _ _)} : b2 R M K →+ b2 R M P))
        (g₂:=(⟨⟨fun v:b2 R M K =>
         t•(⟨az ii i v.raw⟩:b2 R M P),
         by
          change t•(⟨az ii i 0⟩:b2 R M P)=0;rw[map_zero];exact smul_zero t⟩,
         fun a b=>by
          change t•(⟨az ii i (a.raw+b.raw)⟩ : b2 R M P)=_
          rw[map_add];exact smul_add t _ _⟩ : b2 R M K →+ b2 R M P))
        fun s k=>i0 b6.mk (by
         change az _ i (aI R T t (gv R s k)) =aI R T t (az _ i (gv R s k));simp[aI,aA])) u}
   let o:b2 R M P →ₗ[T] b2 R M L :={
     toFun:=fun u=>⟨az ii p u.raw⟩,
     map_add':=fun u v=>i0 b6.mk (map_add _ u.raw v.raw),
     map_smul':=fun t u =>
      hZ
       (aB (R:=R) (N:=T) (M:=P) (g₁:=({
         toFun:=fun v:b2 R M P =>(⟨az ii p (t•v).raw⟩:b2 R M L),
         map_zero':=by rw[smul_zero];exact i0 b6.mk (map_zero _),
         map_add':=fun a b=>by
          rw[smul_add];exact i0 b6.mk (map_add _ _ _)} : b2 R M P →+ b2 R M L))
        (g₂:=(⟨⟨fun v:b2 R M P =>
         t•(⟨az ii p v.raw⟩:b2 R M L),
         by
          change t•(⟨az ii p 0⟩:b2 R M L)=0;rw[map_zero];exact smul_zero t⟩,
         fun a b=>by
          change t•(⟨az ii p (a.raw+b.raw)⟩ : b2 R M L)=_
          rw[map_add];exact smul_add t _ _⟩ : b2 R M P →+ b2 R M L))
        fun s x=>i0 b6.mk (by
         change az _ p (aI R T t (gv R s x)) =aI R T t (az _ p (gv R s x));simp[aI,aA])) u}
   have j:Injective iT:=fun u v m =>i0 b6.mk (ev R T i hi (i0 b6.raw m))
   rcases ff T i p hp hex with⟨d,c⟩
   have g:Surjective o:=fun w=>by
    rcases d w.raw with⟨v,l⟩
    exact⟨⟨v⟩,i0 b6.mk l⟩
   have e:range iT=ker o:=by
    ext ⟨v⟩
    exact⟨fun⟨u,q⟩=>i0 b6.mk (AddMonoidHom.mem_ker.1 (c▸⟨u.raw,i0 b6.raw q⟩)),fun l=>by
      have f:v∈(az (ii:T →ₗ[Rᵐᵒᵖ] T) i).range:=by rw[c];exact i0 b6.raw l
      rcases f with⟨u,q⟩
      exact⟨⟨u⟩,i0 b6.mk q⟩⟩
   exact .succ _ _ _ iT o (eL R M P) j g e (dx R M K hK)
private lemma dI (R M L : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq L] [gr (al R M) L] :
 let _:gr R L:=av (ao R M) L
 ∀(k:ℕ) (f:am R M k →+ (L →+ b2 R M (b6 R M L))),
  (∀(s:R) (w:am R M k) (l:L),f (s•w) l=ao R M s•f w l) ->
  (∀(s:R) (w:am R M k) (l:L),f (op s•w) l=f w (s•l)) ->
  ∃ fk:am R M (k+1) →+ (L →+ b2 R M (b6 R M L)),(∀(m:M) (y:am R M k) (l:L),fk (ap R m y) l =
     ap R (1:al R M) (ap R m (ay R M k y•l)) +ar R M m•f y l) ∧
   (∀(s:R) (w:am R M (k+1)) (l:L),fk (s•w) l=ao R M s•fk w l) ∧
   (∀(s:R) (w:am R M (k+1)) (l:L),fk (op s•w) l=fk w (s•l)):=by
 let _:gr R L:=av (ao R M) L;let T:=al R M;let e:=b6 R M L;let A:=b2 R M e
 let smulA:T->A →+ A:=fun t=>⟨⟨fun u=>t•u,smul_zero t⟩,smul_add t⟩;intro _ k f c b
 obtain⟨fk,a⟩:∃ fk:b6 R M (am R M k) →+ (L →+ A),∀ m y l,fk (ap R m y) l =
   (ap R (1:T) (ap R m (ay R M k y•l)):A)+ar R M m•f y l :=
  ⟨ej R ⟨⟨fun m =>
    ⟨⟨fun y =>
     ⟨⟨fun l =>
      (ap R (1:T) (ap R m (ay R M k y•l)):A)+ar R M m•f y l,
      by simp[aR]⟩,fun _ _=>by simp[smul_add,aY];abel⟩,
     by ext l;simp[aR]⟩,fun _ _=>by ext l;simp[add_smul,aY];abel⟩,
    by ext y l;simp[aZ,aR]⟩,
    fun _ _=>by
     ext y l;simp[add_smul,b4,aY];abel⟩
   (fun r m y=>ia fun l=>by
    change(ap R (1:T) (ap R (op r•m) (ay R M k y•l)):A) +ar R M (op r•m)•f y l =
     (ap R (1:T) (ap R m (ay R M k (r•y)•l)):A) +ar R M m•f (r•y) l
    have d:r•(ay R M k y•l)=ay R M k (r•y)•l:=by
     change ao R M r•(ay R M k y•l)=_;rw[←mul_smul,cf,b9]
    rw[bW,d,c r y l,←mul_smul,bF]),
   fun m y l=>hZ (bn R _ _ m y) l⟩
 exact⟨fk,a,fun s w l=>hZ (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(AddMonoidHom.eval l).comp (fk.comp
     ⟨⟨fun u=>s•u,smul_zero s⟩,smul_add s⟩))
    (g₂:=(smulA (ao R M s)).comp ((AddMonoidHom.eval l).comp fk))
    fun m y=>by
     change fk (s•ap R m y) l=ao R M s•fk (ap R m y) l
     rw[bU,a,a,smul_add,bM,mul_smul,←bU,←bW];congr 2;change(1:T)*ao R M s=ao R M s*(1:T)
     rw[one_mul,mul_one]) w,
  fun s w l=>hZ
   (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(AddMonoidHom.eval l).comp (fk.comp
     ⟨⟨fun u=>op s•u,smul_zero _⟩,smul_add _⟩))
    (g₂:=(AddMonoidHom.eval (s•l)).comp fk)
    fun m y=>by
     change fk (op s•ap R m y) l=fk (ap R m y) (s•l);rw[cE,a,a,b s y l,←dj,mul_smul];rfl) w⟩
private lemma f5 (R M L : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq L] [gr (al R M) L] :
 let _:gr R L:=av (ao R M) L
 ∃ hPow:∀ k:ℕ,am R M k →+ (L →+ b2 R M (b6 R M L)),(∀(r:R) (l:L),hPow 0 r l=0) ∧
  (∀(k:ℕ) (m:M) (y:am R M k) (l:L),hPow (k+1) (ap R m y) l =
    ap R (1:al R M) (ap R m (ay R M k y•l)) +ar R M m•hPow k y l) ∧
  (∀(k:ℕ) (s:R) (w:am R M k) (l:L),hPow k (op s•w) l=hPow k w (s•l)):=by
 let _:gr R L:=av (ao R M) L
 let a:∀ k:ℕ,{ f:am R M k →+ (L →+ b2 R M (b6 R M L)) // (∀ s w l,f (s•w) l=ao R M s•f w l) ∧
   (∀ s w l,f (op s•w) l=f w (s•l))} :=
  fun k=>Nat.rec ⟨0,fun _ _ _=>(smul_zero _).symm,fun _ _ _=>rfl⟩
   (fun j prev =>
    ⟨(dI R M L j prev.1 prev.2.1 prev.2.2).choose,
     (dI R M L j prev.1 prev.2.1 prev.2.2).choose_spec.2⟩) k
 exact⟨fun k=>(a k).1,fun _ _=>rfl,fun k m y l =>
   (dI R M L k (a k).1 (a k).2.1 (a k).2.2).choose_spec.1 m y l,
  fun k=>(a k).2.2⟩
private lemma aE (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] {g : ℕ} (hg : gD R g) :
 gD (gz R M) (g+1):=by
 rw[br (bX R M)];intro L _ _;let T:=al R M;let _:gr R L:=av (ao R M) L;let F:=b6 R M L
 let A:=b2 R M F;let B:=b2 R M L
 obtain⟨μ,d⟩:∃ μ:B →ₗ[T] L,∀(t:T) (l:L),μ (ap R t l)=t•l:=by
  obtain⟨μAdd,O⟩:∃ μAdd:B →+ L,∀(t:T) (l:L),μAdd (ap R t l)=t•l :=⟨ej R
    ⟨⟨fun t:T=>⟨⟨fun l:L=>t•l,smul_zero t⟩,smul_add t⟩,
     by ext l;exact zero_smul T l⟩,fun p o=>by ext l;exact add_smul p o l⟩
    (fun r t l=>mul_smul t (ao R M r) l),bn R _ _⟩
  exact⟨{
   toFun:=μAdd,map_add':=map_add μAdd,map_smul':=fun t u =>
    hZ (aB (R:=R) (N:=T) (M:=L) (g₁:=μAdd.comp ⟨⟨fun v:B=>t•v,smul_zero t⟩,smul_add t⟩)
     (g₂:=(⟨⟨fun l:L=>t•l,smul_zero t⟩,smul_add t⟩:L →+ L).comp μAdd)
     fun s l=>by
      change μAdd (ap R (t*s) l)=t•μAdd (ap R s l);rw[O,O];exact mul_smul t s l) u},O⟩
 obtain⟨δ,e⟩:∃ δ:A →ₗ[T] B,∀(t:T) (m:M) (l:L),δ (ap R t (ap R m l)) =
   ap R (t*ar R M m) l-ap R t (ar R M m•l):=by
  obtain⟨c,D⟩:∃ c:T →+ F →+ B,∀(t:T) (m:M) (l:L),
   c t (ap R m l) =ap R (t*ar R M m) l-ap R t (ar R M m•l) :=
   ⟨⟨⟨fun t=>ej R ⟨⟨fun m =>
     ⟨⟨fun l =>
      (ap R (t*ar R M m) l:B)-ap R t (ar R M m•l),
      by simp[aR]⟩,fun _ _=>by simp[smul_add,aY];abel⟩,
     by ext l;simp[aZ,aR]⟩,
     fun _ _=>by
      ext l;simp[mul_add,add_smul,b4,aY];abel⟩
    (fun r m l=>by
     change(ap R (t*ar R M (op r•m)) l:B) - ap R t (ar R M (op r•m)•l) =
      ap R (t*ar R M m) (ao R M r•l) - ap R t (ar R M m•(ao R M r•l))
     rw[bF,←mul_assoc,←mul_smul]
     have hb:(ap R (t*ar R M m*ao R M r) l:B) =ap R (t*ar R M m) (ao R M r•l) :=
      bW R r (t*ar R M m) l
     rw[hb]),
    ia fun x =>
     hZ (aB (R:=R) (N:=M) (M:=L) (g₂:=0) fun m l=>by
      change(ap R (0*ar R M m) l:B)-ap R 0 _ = 0;simp[aZ]) x⟩,
    fun p o=>ia fun x =>
     hZ (aB (R:=R) (N:=M) (M:=L) fun m l=>by
      change(ap R ((p+o)*ar R M m) l:B)-ap R (p+o) _ =(ap R (p*ar R M m) l-ap R p _) +
        (ap R (o*ar R M m) l-ap R o _)
      simp[add_mul,b4];abel) x⟩,fun _=>bn R _ _⟩
  obtain⟨δAdd,J⟩:∃ δAdd:A →+ B,∀(t:T) (x:F),δAdd (ap R t x)=c t x :=
   ⟨ej R c (fun r t x=>hZ (aB (R:=R) (N:=M) (M:=L) (g₁:=c (t*ao R M r))
    (g₂:=(c t).comp ⟨⟨fun u:F=>r•u,smul_zero r⟩,smul_add r⟩)
    fun m l=>by
     change c (t*ao R M r) (ap R m l)=c t (r•ap R m l);rw[D,bU,D,bM,←mul_assoc,mul_smul]
     exact i0 _ (bW R r t _)) x),bn R c _⟩
  exact⟨{
   toFun:=δAdd,map_add':=map_add δAdd,map_smul':=fun t u =>
    hZ (aB (R:=R) (N:=T) (M:=F) (g₁:=δAdd.comp ⟨⟨fun v:A=>t•v,smul_zero t⟩,smul_add t⟩)
     (g₂:=(⟨⟨fun v:B=>t•v,smul_zero t⟩,smul_add t⟩:B →+ B).comp δAdd)
     fun s x=>by
      change δAdd (ap R (t*s) x)=t•δAdd (ap R s x);rw[J,J]
      exact hZ (aB (R:=R) (N:=M) (M:=L) (g₁:=c (t*s))
       (g₂:=(⟨⟨fun v:B=>t•v,smul_zero t⟩,smul_add t⟩:B →+ B).comp (c s))
       fun m l=>by
        change c (t*s) (ap R m l)=t•c s (ap R m l);rw[D,D,smul_sub,mul_assoc];rfl) x) u},
    fun t m l=>(J t (ap R m l)).trans (D t m l)⟩
 let smulA:T->A →+ A:=fun t=>⟨⟨fun u=>t•u,smul_zero t⟩,smul_add t⟩;obtain⟨hMap,i,Y⟩:∃ hMap:B →+ A,
  (∀(m:M) (z:T) (l:L),hMap (ap R (ar R M m*z) l) =
    (ap R (1:T) (ap R m (z•l)):A)+ar R M m•hMap (ap R z l)) ∧
  (∀(r:R) (l:L),hMap (ap R (ay R M 0 r) l)=0):=by
  rcases f5 R M L with⟨K,V,W,U⟩
  let f:T →+ (L →+ A):=cW K
  have H:∀(r:R) (t:T) (l:L),f (op r•t) l=f t (r•l) :=fun r t l=>bd
    (motive:=fun w=>f (op r•w) l=f w (r•l))
    t (by simp)
    (fun k x=>by
     change f (ay R M k x*ao R M r) l=f (ay R M k x) (r•l)
     rw[show ay R M k x*ao R M r=ay R M k (op r•x) from dj (op r) k x,bs,bs];exact U k r x l)
    (fun u v hu Z=>by
     rw[smul_add,map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply,hu,Z])
  let hM:B →+ A:=ej R f H
  have q:∀ k (y:am R M k) (l:L),hM (ap R (ay R M k y) l)=K k y l:=fun k y l =>
   (bn R f H (ay R M k y) l).trans (hZ (bs K k y) l)
  refine⟨hM,fun m z l=>bd (motive:=fun w =>
   hM (ap R (ar R M m*w) l) =(ap R (1:T) (ap R m (w•l)):A)+ar R M m•hM (ap R w l)) z
   (by simp[aZ,aR])
   (fun k y=>by rw[bx,bp,q,q];exact W k m y l)
   (fun u v hu Z=>by
    simp only[mul_add,b4,map_add,add_smul,aY,smul_add,hu,Z];abel),
   fun r l=>(q 0 r l).trans (V r l)⟩
 have S:∀ u:A,hMap (δ u)=u:=fun u =>
  hZ
   (aB (R:=R) (N:=T) (M:=F) (g₁:=hMap.comp δ.toAddMonoidHom) (g₂:=AddMonoidHom.id A) fun t x=>hZ
     (aB (R:=R) (N:=M) (M:=L) (g₁:=(hMap.comp δ.toAddMonoidHom).comp ⟨⟨fun v:F=>(ap R t v:A),
        aR R t⟩,aY R t⟩)
      (g₂:=⟨⟨fun v:F=>(ap R t v:A),aR R t⟩,aY R t⟩)
      fun m l=>by
       refine bd (motive:=fun z =>
        hMap (δ (ap R z (ap R m l)))=ap R z (ap R m l)) t
        (by simp[aZ]) (fun k w=>?_)
        (fun j n P G=>by
         rw[b4,map_add,map_add,P,G])
       induction k with
       | zero =>
        change hMap (δ (ap R (ao R M w) (ap R m l))) =ap R (ay R M 0 w) (ap R m l)
        have h1:hMap (ap R (ar R M (w•m)*(1:T)) l) =ap R (1:T) (ap R (w•m) l):=by
         rw[i,one_smul,show hMap (ap R (1:T) l)=0 from Y 1 l,smul_zero,add_zero]
        rw[e,map_sub,show hMap (ap R (ao R M w) _)=0 from Y w _,sub_zero,←bM,
         ←mul_one (ar R M (w•m)),h1,←bU,←bW]
        exact i0 (fun z:T=>(ap R z (ap R m l):A)) (one_mul _)
       | succ k ih =>
        refine hZ
         (aB (R:=R) (N:=M) (M:=am R M k) (g₁:={
           toFun:=fun v =>hMap (δ (ap R (ay R M (k+1) v) (ap R m l))),
           map_zero':=by simp[aZ],
           map_add':=fun a b=>by
            rw[map_add,b4,map_add,map_add]})
          (g₂:={
           toFun:=fun v =>(ap R (ay R M (k+1) v) (ap R m l):A),
           map_zero':=by simp[aZ],
           map_add':=fun a b=>by rw[map_add,b4]})
          fun m' y=>?_) w
        have I:ay R M (k+1) (b5 R M m' y) =ar R M m'*ay R M k y:=by rw[bx,bp]
        change hMap (δ (ap R (ay R M (k+1) (b5 R M m' y)) (ap R m l))) =
         ap R (ay R M (k+1) (b5 R M m' y)) (ap R m l)
        rw[e,I,map_sub,mul_assoc,i,i,mul_smul]
        have k0:∀(x a b:A),(x+a)-(x+b)=a-b:=fun _ _ _=>by abel
        rw[k0,←smul_sub,←map_sub,←e];exact i0 (ar R M m' • ·) (ih y)) x) u
 have k1:∀ v:B,δ (hMap v)=v-ap R (1:T) (μ v):=fun v =>
  hZ
   (aB (R:=R) (N:=T) (M:=L) (g₁:=δ.toAddMonoidHom.comp hMap) (g₂:=AddMonoidHom.id B -
     (⟨⟨fun l:L=>(ap R (1:T) l:B),aR R 1⟩,aY R 1⟩:L →+ B).comp μ.toAddMonoidHom)
    fun t l=>by
     refine bd (motive:=fun z =>
      δ (hMap (ap R z l))=ap R z l-ap R (1:T) (μ (ap R z l))) t
      (by simp[aZ,aR])
      (fun k w=>?_)
      (fun j n P G=>by
       change δ (hMap (ap R (j+n) l)) =ap R (j+n) l-ap R 1 (μ (ap R (j+n) l))
       simp only[b4,map_add,aY,P,G];abel)
     induction k with
     | zero =>
      rw[Y,map_zero,d,show(ap R (1:T) (ay R M 0 w•l):B) =
       ap R ((1:T)*ao R M w) l from(bW R w (1:T) l).symm]
      exact(sub_eq_zero.2 (i0 (fun z:T=>(ap R z l:B)) (one_mul _).symm)).symm
     | succ k ih =>
      refine hZ
       (aB (R:=R) (N:=M) (M:=am R M k) (g₁:={
         toFun:=fun x=>δ (hMap (ap R (ay R M (k+1) x) l)),
         map_zero':=by simp[aZ],
         map_add':=fun a b=>by
          rw[map_add,b4,map_add,map_add]})
        (g₂:=⟨⟨fun x =>
         (ap R (ay R M (k+1) x) l:B) - ap R (1:T) (μ (ap R (ay R M (k+1) x) l)),
         by simp[aZ,aR]⟩,
         fun a b=>by
          simp[map_add,b4,aY];abel⟩)
        fun m y=>?_) w
      have I:ay R M (k+1) (b5 R M m y) =ar R M m*ay R M k y:=by rw[bx,bp]
      change δ (hMap (ap R (ay R M (k+1) (b5 R M m y)) l)) =ap R (ay R M (k+1) (b5 R M m y)) l -
        ap R (1:T) (μ (ap R (ay R M (k+1) (b5 R M m y)) l))
      rw[I,i,map_add,e,map_smul,ih y,smul_sub,d,d]
      change((ap R ((1:T)*ar R M m) (ay R M k y•l):B) - ap R (1:T) (ar R M m•(ay R M k y•l))) +
       (ap R (ar R M m*ay R M k y) l - ap R (ar R M m*(1:T)) (ay R M k y•l))=_
      rw[one_mul,mul_one,←mul_smul];abel) v
 have Q:Injective δ:=fun j n h=>by rw[←S j,←S n,h]
 have E:Surjective μ:=fun l =>⟨ap R (1:T) l,(d 1 l).trans (one_smul T l)⟩
 have k3:range δ=ker μ:=by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    refine hZ
     (aB (R:=R) (N:=T) (M:=F) (g₁:=μ.toAddMonoidHom.comp δ.toAddMonoidHom) (g₂:=0) fun t x=>hZ
       (aB (R:=R) (N:=M) (M:=L) (g₁:=(μ.toAddMonoidHom.comp δ.toAddMonoidHom).comp
         ⟨⟨fun v:F=>(ap R t v:A),aR R t⟩,aY R t⟩)
        (g₂:=0)
        fun m l=>by
         change μ (δ (ap R t (ap R m l)))=0;rw[e,map_sub,d,d,mul_smul,sub_self]) x) u
  · intro v Z;refine⟨hMap v,?_⟩
    have k2:μ v=0:=Z;rw[k1 v,k2,aR,sub_zero]
 exact dB δ μ Q E k3
  (dx R M F (hg F))
  (dx R M L (hg L))
private abbrev bJ (R M Q : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq Q] [gr Rᵐᵒᵖ Q] : Type u :=
 b6 R Q (al R M)
private instance gb (R M Q : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq Q] [gr Rᵐᵒᵖ Q] : gr (al R M)ᵐᵒᵖ (bJ R M Q):=by
 exact
  {
   smul:=fun t x=>⟨aU R (al R M) t x.raw⟩,
   one_smul:=fun x =>i0 b6.mk ((bC R (al R M) Q (al R M)).one_smul x.raw),
   mul_smul:=fun a b x =>i0 b6.mk ((bC R (al R M) Q _).mul_smul a b x.raw),
   smul_zero:=fun _=>i0 b6.mk (map_zero _),
   smul_add:=fun _ x y=>i0 b6.mk (map_add _ x.raw y.raw),
   add_smul:=fun a b x =>i0 b6.mk ((bC R (al R M) Q _).add_smul a b x.raw),
   zero_smul:=fun x =>
    i0 b6.mk ((bC R (al R M) Q _).zero_smul x.raw)}
private lemma eD (R M Q : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq Q] [gr Rᵐᵒᵖ Q] [gB Rᵐᵒᵖ Q] :
 gB (al R M)ᵐᵒᵖ (bJ R M Q):=by
 let T:=al R M;let _:gr R T:=av (ao R M) T
 let opφ:Rᵐᵒᵖ →+* Tᵐᵒᵖ :=⟨⟨⟨fun r=>op (ao R M (unop r)),
   by simp⟩,fun _ _=>by simp⟩,by simp,fun _ _=>by simp⟩
 refine Projective.of_lifting_property fun{A B} _ _ _ _ f g m=>?_
 let _:gr Rᵐᵒᵖ A:=av opφ A;let _:gr Rᵐᵒᵖ B:=av opφ B
 let n:A →ₗ[Rᵐᵒᵖ] B :=⟨⟨f,
   map_add f⟩,fun r a=>f.map_smul (opφ r) a⟩
 let k:Q →ₗ[Rᵐᵒᵖ] B :={
   toFun:=fun q=>g (ap R q (1:T)),
   map_add':=fun b c=>(i0 g (b4 R b c (1:T))).trans (map_add g _ _),
   map_smul':=fun r q=>by
    have d:(ap R (r•q) (1:T):bJ R M Q) =opφ r•(ap R q (1:T):bJ R M Q):=by
     rw[←op_unop r,bW R (unop r) q (1:T)];exact i0 (fun z:T=>(ap R q z:bJ R M Q))
      ((mul_one _).trans (one_mul _).symm)
    rw[d,g.map_smul];rfl}
 rcases projective_lifting_property n k m with⟨lR,e⟩
 let lAdd:bJ R M Q →+ A :=ej R
   ⟨⟨fun q =>
    {
     toFun:=fun t=>op t•lR q,
     map_zero':=by simp,
     map_add':=fun j i=>by rw[op_add,add_smul]},
    by ext t;simp⟩,fun b c=>by ext t;simp[smul_add]⟩
   (fun r q t=>by
    change op t•lR (op r•q) =op (ao R M r*t)•lR q;rw[lR.map_smul];change op t•(op (ao R M r)•lR q)=_
    rw[←mul_smul];rfl)
 refine⟨{
  toFun:=lAdd,
  map_add':=map_add lAdd,
  map_smul':=fun t u =>
   hZ
    (aB (R:=R) (N:=Q) (M:=T) (g₁:=lAdd.comp (⟨⟨fun v:bJ R M Q=>t•v,smul_zero t⟩,smul_add t⟩ :
       bJ R M Q →+ bJ R M Q))
     (g₂:=(⟨⟨fun a:A=>t•a,smul_zero t⟩,smul_add t⟩:A →+ A).comp lAdd)
     fun q s=>by
      change lAdd (ap R q (s*unop t))=t•lAdd (ap R q s)
      have d:lAdd (ap R q (s*unop t)) =op (s*unop t)•lR q:=bn R _ _ q _
      have o:lAdd (ap R q s)=op s•lR q:=bn R _ _ q s;rw[d,o,←mul_smul];rfl) u},
  LinearMap.ext fun u =>
   hZ
    (aB (R:=R) (N:=Q) (M:=T) (g₁:=f.toAddMonoidHom.comp lAdd) (g₂:=g.toAddMonoidHom) fun q s=>by
      change f (lAdd (ap R q s))=g (ap R q s)
      have h:(ap R q s:bJ R M Q) =op s•(ap R q (1:T):bJ R M Q) :=
       i0 (fun z:T=>(ap R q z:bJ R M Q)) (one_mul s).symm
      have l:lAdd (ap R q s)=op s•lR q:=bn R _ _ q s;rw[l,map_smul,h,g.map_smul]
      exact i0 (op s • ·) (LinearMap.congr_fun e q)) u⟩
private lemma dy (R M Q : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq Q] [gr (al R M)ᵐᵒᵖ Q] :
 let _:gr Rᵐᵒᵖ Q:=av (bY.opRingEquiv' (R:=R) (M:=M)) Q
 let _:gr R (al R M):=av (ao R M) (al R M)
 ∀(k:ℕ) (f:am R M k →+ (Q →+ bJ R M (b6 R Q M))),
  (∀(s:R) (w:am R M k) (q:Q),f (s•w) q=f w (op s•q)) ->
  ∃ fk:am R M (k+1) →+ (Q →+ bJ R M (b6 R Q M)),(∀(m:M) (y:am R M k) (q:Q),fk (ap R m y) q =
     ap R (ap R q m:b6 R Q M) (ay R M k y) +f y (op (ar R M m)•q)) ∧
   ∀(s:R) (w:am R M (k+1)) (q:Q),fk (s•w) q=fk w (op s•q):=by
 let _:gr Rᵐᵒᵖ Q:=av (bY.opRingEquiv' (R:=R) (M:=M)) Q;let _:gr R (al R M):=av (ao R M) (al R M)
 let T:=al R M;let a:=b6 R Q M;let A:=bJ R M a;intro _ _ k f c
 obtain⟨fk,b⟩:∃ fk:b6 R M (am R M k) →+ (Q →+ A),∀ m y q,fk (ap R m y) q =
   (ap R (ap R q m:a) (ay R M k y):A) +f y (op (ar R M m)•q) :=
  ⟨ej R ⟨⟨fun m =>
    ⟨⟨fun y =>
     ⟨⟨fun q =>
      (ap R (ap R q m:a) (ay R M k y):A) +f y (op (ar R M m)•q),
      by simp[aZ]⟩,fun _ _=>by simp[smul_add,b4];abel⟩,
     by ext q;simp[aR]⟩,fun _ _=>by ext q;simp[aY];abel⟩,
    by ext y q;simp[aR,aZ]⟩,
    fun _ _=>by
     ext y q;simp[op_add,add_smul,aY,b4];abel⟩
   (fun r m y=>ia fun q=>by
    change(ap R (ap R q (op r•m):a) (ay R M k y):A) +f y (op (ar R M (op r•m))•q) =
     (ap R (ap R q m:a) (ay R M k (r•y)):A) +f (r•y) (op (ar R M m)•q)
    have d:(ap R (ap R q (op r•m):a) (ay R M k y):A) =ap R (ap R q m:a) (ay R M k (r•y)):=by
     rw[←cE,bW];exact i0 (ap R (ap R q m:a)) ((cf r _).trans (b9 r k y))
    rw[d,c r y,bF];congr 2
    change _ = op (ao R M r)•(op (ar R M m)•q);rw[←mul_smul];rfl),
   fun m y q=>hZ (bn R _ _ m y) q⟩
 exact⟨fk,b,fun s w q=>hZ (aB (R:=R) (N:=M) (M:=am R M k) (g₁:=(AddMonoidHom.eval q).comp (fk.comp
    ⟨⟨fun u=>s•u,smul_zero s⟩,smul_add s⟩))
   (g₂:=(AddMonoidHom.eval (op s•q)).comp fk)
   fun m y=>by
    change fk (s•ap R m y) q=fk (ap R m y) (op s•q);rw[bU,b,b,bW,bM];congr 2
    change _ = op (ar R M m)•(op (ao R M s)•q);rw[←mul_smul];rfl) w⟩
private lemma f1 (R M Q : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gq Q] [gr (al R M)ᵐᵒᵖ Q] :
 let _:gr Rᵐᵒᵖ Q:=av (bY.opRingEquiv' (R:=R) (M:=M)) Q
 let _:gr R (al R M):=av (ao R M) (al R M)
 ∃ hPow:∀ k:ℕ,am R M k →+ (Q →+ bJ R M (b6 R Q M)),(∀(r:R) (q:Q),hPow 0 r q=0) ∧
  (∀(k:ℕ) (m:M) (y:am R M k) (q:Q),hPow (k+1) (ap R m y) q =ap R (ap R q m:b6 R Q M) (ay R M k y) +
     hPow k y (op (ar R M m)•q)) ∧
  (∀(k:ℕ) (s:R) (w:am R M k) (q:Q),hPow k (s•w) q=hPow k w (op s•q)):=by
 let _:gr Rᵐᵒᵖ Q:=av (bY.opRingEquiv' (R:=R) (M:=M)) Q;let _:gr R (al R M):=av (ao R M) (al R M)
 let a:∀ k:ℕ,{ f:am R M k →+ (Q →+ bJ R M (b6 R Q M)) // ∀ s w q,f (s•w) q=f w (op s•q)} :=
  fun k=>Nat.rec ⟨0,fun _ _ _=>rfl⟩
   (fun j prev =>
    ⟨(dy R M Q j prev.1 prev.2).choose,(dy R M Q j prev.1 prev.2).choose_spec.2⟩) k
 exact⟨fun k=>(a k).1,fun _ _=>rfl,fun k m y q=>(dy R M Q k (a k).1 (a k).2).choose_spec.1 m y q,
  fun k=>(a k).2⟩
private lemma dJ (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] :
 ∀(n:ℕ) (Q:Type u) [gq Q] [gr (al R M)ᵐᵒᵖ Q], @gC Rᵐᵒᵖ _ n Q _
   (av (bY.opRingEquiv' (R:=R) (M:=M)) Q) ->
  gC (al R M)ᵐᵒᵖ (n+1) Q
 | 0,Q,_,_,h=>by
  cases h with
  | zero _ hQP =>
   let T:=al R M;let opφ:=bY.opRingEquiv' (R:=R) (M:=M);let _:gr R T:=av (ao R M) T
   let _:gr Rᵐᵒᵖ Q:=av opφ Q;let _:gB Rᵐᵒᵖ Q:=hQP;let QM:=b6 R Q M;let _:gB Rᵐᵒᵖ QM:=e8 R Q M
   let A:=bJ R M QM;let B:=bJ R M Q;obtain⟨μ,hμ_tmul⟩:∃ μ:B →ₗ[Tᵐᵒᵖ] Q,
    ∀(q:Q) (t:T),μ (ap R q t)=op t•q:=by
    obtain⟨μAdd,G⟩:∃ μAdd:B →+ Q,∀(q:Q) (t:T),μAdd (ap R q t)=op t•q :=⟨ej R ⟨⟨fun q:Q =>
       ⟨⟨fun t:T=>op t•q,zero_smul Tᵐᵒᵖ q⟩,fun a b=>add_smul (op a) (op b) q⟩,
       by ext t;exact smul_zero (op t)⟩,fun a b=>by ext t;exact smul_add (op t) a b⟩
      (fun r q t =>
       (mul_smul (op t) (op (ao R M r)) q).symm),
      bn R _ _⟩
    exact⟨{
     toFun:=μAdd,map_add':=map_add μAdd,map_smul':=fun t u =>
      hZ (aB (R:=R) (N:=Q) (M:=T) (g₁:=μAdd.comp ⟨⟨fun v:B=>t•v,smul_zero t⟩,smul_add t⟩)
       (g₂:=(⟨⟨fun q:Q=>t•q,smul_zero t⟩,smul_add t⟩:Q →+ Q).comp μAdd)
       fun q s=>by
        change μAdd (ap R q (s*unop t))=t•μAdd (ap R q s);rw[G,G,←mul_smul];rfl) u},G⟩
   obtain⟨δ,e⟩:∃ δ:A →ₗ[Tᵐᵒᵖ] B,∀(q:Q) (m:M) (t:T),δ (ap R (ap R q m) t) =
     ap R q (ar R M m*t)-ap R (op (ar R M m)•q) t:=by
    obtain⟨δQM,f⟩:∃ δQM:QM →+ (T →+ B),∀(q:Q) (m:M) (t:T),δQM (ap R q m) t =
      (ap R q (ar R M m*t):B) - ap R (op (ar R M m)•q) t :=
     ⟨ej R ⟨⟨fun q =>
       ⟨⟨fun m =>
        ⟨⟨fun t =>
         (ap R q (ar R M m*t):B) - ap R (op (ar R M m)•q) t,
         by simp[aR]⟩,fun _ _=>by simp[mul_add,aY];abel⟩,
        by ext t;simp[aZ,aR]⟩,
        fun _ _=>by
         ext t
         simp[add_mul,op_add,add_smul,b4,aY];abel⟩,
       by ext m t;simp[aZ]⟩,fun _ _=>by ext m t;simp[smul_add,b4];abel⟩
      (fun r q m=>ia fun t=>by
       change(ap R (op r•q) (ar R M m*t):B) - ap R (op (ar R M m) •(op (ao R M r)•q)) t =
        ap R q (ar R M (r•m)*t) - ap R (op (ar R M (r•m))•q) t
       rw[bW,bM,mul_assoc,←mul_smul];rfl),
      fun q m t=>hZ (bn R _ _ q m) t⟩
    obtain⟨δAdd,F⟩:∃ δAdd:A →+ B,∀(u:QM) (t:T),δAdd (ap R u t)=δQM u t :=⟨ej R δQM (fun r u t=>hZ
      (aB (R:=R) (N:=Q) (M:=M)
      (g₁:=(AddMonoidHom.eval t).comp (δQM.comp ⟨⟨fun v:QM=>op r•v,smul_zero _⟩,smul_add _⟩))
      (g₂:=(AddMonoidHom.eval (ao R M r*t)).comp δQM)
      fun q m=>by
       change δQM (op r•ap R q m) t =δQM (ap R q m) (ao R M r*t);rw[cE,f,f,bF,mul_assoc]
       have k2:(ap R (op (ar R M m)•q) (ao R M r*t):B) =ap R (op r•(op (ar R M m)•q)) t :=
        (bW R r (op (ar R M m)•q) t).symm
       rw[k2]
       exact i0 (ap R q _ - ·) (i0 (fun z:Q=>(ap R z t:B)) (mul_smul (op (ao R M r))
         (op (ar R M m)) q))) u),bn R δQM _⟩
    exact⟨{
     toFun:=δAdd,map_add':=map_add δAdd,map_smul':=fun t w =>
      hZ (aB (R:=R) (N:=QM) (M:=T) (g₁:=δAdd.comp ⟨⟨fun v:A=>t•v,smul_zero t⟩,smul_add t⟩)
       (g₂:=(⟨⟨fun v:B=>t•v,smul_zero t⟩,smul_add t⟩:B →+ B).comp δAdd)
       fun u s=>by
        change δAdd (ap R u (s*unop t))=t•δAdd (ap R u s);rw[F,F]
        exact hZ (aB (R:=R) (N:=Q) (M:=M) (g₁:=(AddMonoidHom.eval (s*unop t)).comp δQM)
         (g₂:=(⟨⟨fun v:B=>t•v,smul_zero t⟩,smul_add t⟩:B →+ B).comp
          ((AddMonoidHom.eval s).comp δQM))
         fun q m=>by
          change δQM (ap R q m) (s*unop t)=t•δQM (ap R q m) s
          rw[f,f,smul_sub,←mul_assoc];rfl) u) w},
      fun q m t=>(F (ap R q m) t).trans (f q m t)⟩
   obtain⟨hMap,o,k4⟩:∃ hMap:B →+ A,(∀(q:Q) (m:M) (t:T),hMap (ap R q (ar R M m*t)) =
      (ap R (ap R q m:QM) t:A) +hMap (ap R (op (ar R M m)•q) t)) ∧
    (∀(q:Q) (r:R),hMap (ap R q (ay R M 0 r))=0):=by
    rcases f1 R M Q with⟨D,L,O,J⟩
    let d:Q →+ (T →+ A):=flip (cW D)
    have c:∀ k (y:am R M k) (q:Q),d q (ay R M k y)=D k y q:=fun k y q =>hZ (bs D k y) q
    have g:∀ r (q:Q) (t:T),d (op r•q) t=d q (ao R M r*t):=fun r q t =>
     bd (motive:=fun z =>
      d (op r•q) z=d q (ao R M r*z)) t (by simp)
      (fun k y=>by
       rw[c,cf,b9,c,J k r y q])
      (fun u v P U=>by rw[mul_add,map_add,map_add,P,U])
    let hM:B →+ A:=ej R d g
    have i:∀(q:Q) k (y:am R M k),hM (ap R q (ay R M k y))=D k y q:=fun q k y =>
     (bn R d g q (ay R M k y)).trans (c k y q)
    refine⟨hM,fun q m t=>bd (motive:=fun z =>
     hM (ap R q (ar R M m*z)) =(ap R (ap R q m:QM) z:A) +hM (ap R (op (ar R M m)•q) z)) t
     (by simp[aR])
     (fun k y=>by rw[bx,bp,i,i];exact O k m y q)
     (fun u v P U=>by
      simp only[mul_add,aY,map_add,P,U];abel),
     fun q r=>(i q 0 r).trans (L r q)⟩
   have I:∀ w:A,hMap (δ w)=w:=fun w =>
    hZ
     (aB (R:=R) (N:=QM) (M:=T) (g₁:=hMap.comp δ.toAddMonoidHom) (g₂:=AddMonoidHom.id A) fun u t=>hZ
       (aB (R:=R) (N:=Q) (M:=M) (g₁:=(hMap.comp δ.toAddMonoidHom).comp ⟨⟨fun v:QM=>(ap R v t:A),
          aZ R t⟩,fun a b=>b4 R a b t⟩)
        (g₂:=⟨⟨fun v:QM=>(ap R v t:A),aZ R t⟩,fun a b=>b4 R a b t⟩)
        fun q m=>by
         change hMap (δ (ap R (ap R q m) t))=ap R (ap R q m) t
         rw[e,map_sub,o,add_sub_cancel_right]) u) w
   have Y:∀ v:B,δ (hMap v)=v-ap R (μ v) (1:T):=fun v =>
    hZ
     (aB (R:=R) (N:=Q) (M:=T) (g₁:=δ.toAddMonoidHom.comp hMap) (g₂:=AddMonoidHom.id B -
       (⟨⟨fun q:Q=>(ap R q (1:T):B),aZ R 1⟩,fun a b=>b4 R a b 1⟩:Q →+ B).comp μ.toAddMonoidHom)
      fun q t=>by
       refine bd (motive:=fun z =>
        δ (hMap (ap R q z))=ap R q z-ap R (μ (ap R q z)) (1:T)) t
        (by simp[aR,aZ])
        (fun k w=>?_)
        (fun j l Z S=>by
         change δ (hMap (ap R q (j+l))) =ap R q (j+l)-ap R (μ (ap R q (j+l))) 1
         simp only[aY,map_add,b4,Z,S];abel)
       induction k generalizing q with
       | zero =>
        rw[k4,map_zero,hμ_tmul]
        have heq:(ap R (op w•q) (1:T):B) =ap R q (ay R M 0 w):=by
         rw[bW];exact i0 (ap R q) (mul_one (ao R M w))
        exact(sub_eq_zero.2 heq.symm).symm
       | succ k ih =>
        refine hZ
         (aB (R:=R) (N:=M) (M:=am R M k) (g₁:={
           toFun:=fun x=>δ (hMap (ap R q (ay R M (k+1) x))),
           map_zero':=by simp[aR],
           map_add':=fun a b=>by
            rw[map_add,aY,map_add,map_add]})
          (g₂:=⟨⟨fun x =>
           (ap R q (ay R M (k+1) x):B) - ap R (μ (ap R q (ay R M (k+1) x))) (1:T),
           by simp[aR,aZ]⟩,
           fun a b=>by
            simp[map_add,aY,b4];abel⟩)
          fun m y=>?_) w
        have V:ay R M (k+1) (b5 R M m y) =ar R M m*ay R M k y:=by rw[bx,bp]
        change δ (hMap (ap R q (ay R M (k+1) (b5 R M m y)))) =ap R q (ay R M (k+1) (b5 R M m y)) -
          ap R (μ (ap R q (ay R M (k+1) (b5 R M m y)))) (1:T)
        have k5:=ih (op (ar R M m)•q) y;rw[V,o,map_add,e,k5,hμ_tmul,hμ_tmul,←mul_smul];abel) v
   have H:Injective δ:=fun j l P=>by rw[←I j,←I l,P]
   have E:Surjective μ:=fun q =>⟨ap R q (1:T),(hμ_tmul q 1).trans (one_smul Tᵐᵒᵖ q)⟩
   have k6:range δ=ker μ:=by
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      refine hZ
       (aB (R:=R) (N:=QM) (M:=T) (g₁:=μ.toAddMonoidHom.comp δ.toAddMonoidHom) (g₂:=0) fun u t=>hZ
         (aB (R:=R) (N:=Q) (M:=M) (g₁:=(μ.toAddMonoidHom.comp δ.toAddMonoidHom).comp
           ⟨⟨fun v:QM=>(ap R v t:A),aZ R t⟩,fun a b=>b4 R a b t⟩)
          (g₂:=0)
          fun q m=>by
           change μ (δ (ap R (ap R q m) t))=0
           rw[e,map_sub,hμ_tmul,hμ_tmul,←mul_smul];exact sub_self _) u) w
    · intro v U;have k1:μ v=0:=U;exact⟨hMap v,by rw[Y v,k1,aZ,sub_zero]⟩
   exact .succ Q B A δ μ (eD R M Q) H E k6 (.zero A (eD R M QM))
 | n+1,Q,_,_,h=>by
  let T:=al R M;let opφ:=bY.opRingEquiv' (R:=R) (M:=M)
  let p:(Q →₀ Tᵐᵒᵖ) →ₗ[Tᵐᵒᵖ] Q:=linearCombination Tᵐᵒᵖ id;let K:=ker p
  have k0 : @gB Rᵐᵒᵖ _ Tᵐᵒᵖ _ (av opφ Tᵐᵒᵖ):=by
   let _:=eC R M;let _:gr Rᵐᵒᵖ Tᵐᵒᵖ:=av opφ Tᵐᵒᵖ;exact Projective.of_equiv
    (⟨⟨⟨op,fun _ _=>rfl⟩,fun _ _=>rfl⟩,unop,fun _=>rfl,fun _=>rfl⟩:T ≃ₗ[Rᵐᵒᵖ] Tᵐᵒᵖ)
  have hF : @gB Rᵐᵒᵖ _ (Q →₀ Tᵐᵒᵖ) _ (av opφ (Q →₀ Tᵐᵒᵖ)) :=e9 Rᵐᵒᵖ Tᵐᵒᵖ Q opφ k0
  let _:gr Rᵐᵒᵖ (Q →₀ Tᵐᵒᵖ):=av opφ (Q →₀ Tᵐᵒᵖ);let mQ:gr Rᵐᵒᵖ Q:=av opφ Q
  let mK:gr Rᵐᵒᵖ K:=av opφ K
  let iR : @LinearMap Rᵐᵒᵖ Rᵐᵒᵖ _ _ (RingHom.id Rᵐᵒᵖ) K (Q →₀ Tᵐᵒᵖ) _ _ mK ‹_› :=
   @LinearMap.mk Rᵐᵒᵖ Rᵐᵒᵖ _ _ (RingHom.id Rᵐᵒᵖ) K (Q →₀ Tᵐᵒᵖ) _ _ mK ‹_›
    ⟨K.subtype,fun _ _=>rfl⟩ (fun _ _=>rfl)
  let pR : @LinearMap Rᵐᵒᵖ Rᵐᵒᵖ _ _ (RingHom.id Rᵐᵒᵖ) (Q →₀ Tᵐᵒᵖ) Q _ _ ‹_› mQ :=
   @LinearMap.mk Rᵐᵒᵖ Rᵐᵒᵖ _ _ (RingHom.id Rᵐᵒᵖ) (Q →₀ Tᵐᵒᵖ) Q _ _ ‹_› mQ
    ⟨p,map_add p⟩ (fun r u=>p.map_smul (opφ r) u)
  have W:range iR=ker pR:=by ext u;exact⟨fun⟨k,hk⟩=>hk▸k.2,fun P=>⟨⟨u,P⟩,rfl⟩⟩
  have k3 : @gC Rᵐᵒᵖ _ n K _ mK :=(@ce Rᵐᵒᵖ _ n Q (Q →₀ Tᵐᵒᵖ) K _ mQ _ ‹_› _ mK hF
    iR pR i4 (cV Tᵐᵒᵖ Q) W).1 h
  exact .succ Q (Q →₀ Tᵐᵒᵖ) K K.subtype p inferInstance i4
   (cV Tᵐᵒᵖ Q) (range_subtype K)
   (dJ R M n K k3)
private lemma aM (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] {g : ℕ} (a : gK R g) :
 gK (gz R M) (g+1):=by
 rw[cL (bX R M)];intro Q _ _;exact dJ R M g Q (@a Q _ (av (bY.opRingEquiv' (R:=R) (M:=M)) Q))
private lemma c4 [IsNoetherianRing ai] :
 IsNoetherianRing (gs ai):=by
 classical
 rw[isNoetherianRing_iff_ideal_fg];intro I
 let L:ℕ->h5 ai:=fun n =>
  {
   carrier:={s:ai | ∃ p∈I,(∀ k,n<k->p.coeff k=0)∧p.coeff n=s},
   zero_mem':=⟨0,I.zero_mem,fun _ _=>coeff_zero _,coeff_zero n⟩,
   add_mem':=fun⟨p,l,g,y⟩ ⟨q,Z,k1,W⟩ =>
    ⟨p+q,I.add_mem l Z,fun k z=>by rw[coeff_add,g k z,k1 k z,add_zero],
     by rw[coeff_add,y,W]⟩,
   smul_mem':=fun r s ⟨p,l,g,y⟩ =>
    ⟨C r*p,I.mul_mem_left _ l,fun k z=>by rw[coeff_C_mul,g k z,mul_zero],
     by rw[coeff_C_mul,y,smul_eq_mul]⟩}
 have hmono:Monotone L:=by
  refine monotone_nat_of_le_succ fun n s ⟨p,l,g,y⟩ =>
   ⟨X*p,I.mul_mem_left _ l,fun k z=>?_,by rwa[coeff_X_mul]⟩
  rcases k with _ | k
  · omega
  · rw[coeff_X_mul];exact g k (by omega)
 have F:(⨆ n,L n).FG:=IsNoetherian.noetherian _;rcases F with⟨u,hu⟩
 have h:∀ s∈u,∃ n,s∈L n:=fun s b=>by
  have:s ∈ ⨆ n,L n:=hu▸io b;exact(Submodule.mem_iSup_of_directed _ hmono.directed_le).1 this
 let i:ai->ℕ:=fun s=>if b:s∈u then Classical.choose (h s b) else 0;let D:ℕ:=u.sup i
 have B:∀ n,D≤n->L n=L D:=fun n S=>by
  refine le_antisymm ?_ (hmono S)
  calc L n ≤ ⨆ m,L m:=le_iSup L n
   _ = Ideal.span (u:Set ai):=hu.symm
   _≤L D:=Ideal.span_le.2 fun s b=>by
    have x:i s≤D:=le_sup (f:=i) b;have Y:i s=Classical.choose (h s b):=dif_pos b;rw[Y] at x
    exact hmono x (h9 (h s b))
 have K:∀ m,(L m).FG:=fun m=>IsNoetherian.noetherian (L m)
 let e:ℕ->gI ai:=fun m=>Classical.choose (K m)
 have v:∀ m,Ideal.span (e m:Set ai)=L m:=fun m=>h9 (K m)
 have w:∀ m s,s∈e m -> ∃ p∈I,(∀ k,m<k->p.coeff k=0)∧p.coeff m=s:=fun m s b=>by
  have U:s∈L m:=v m▸io b;exact U
 let a:ℕ->ai->gs ai:=fun m s =>if b:s∈e m then Classical.choose (w m s b) else 0
 have d:∀ m s (b:s∈e m),a m s∈I∧(∀ k,m<k->(a m s).coeff k=0)∧(a m s).coeff m=s :=fun m s b=>by
   dsimp only[a];rw[dif_pos b];exact h9 (w m s b)
 let G:gI (gs ai) :=(iq (D+1)).biUnion fun m=>(e m).image (a m)
 have o:∀ m,m≤D->∀ s∈e m,a m s∈G:=fun m U s b =>
  Finset.mem_biUnion.2 ⟨m,Finset.mem_range.2 (lt_succ_of_le U),mem_image_of_mem _ b⟩
 have R:(G:Set (gs ai))⊆I:=by
  intro q Z;rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 Z) with⟨m,_,T⟩
  rcases Finset.mem_image.1 T with⟨s,b,rfl⟩
  exact(d m s b).1
 refine⟨G,le_antisymm (Ideal.span_le.2 R) ?_⟩
 have J:∀ N (p:gs ai),p∈I->(∀ k,N<k->p.coeff k=0) ->p∈Ideal.span (G:Set (gs ai)):=by
  intro N
  induction N with
  | zero =>
   intro p l g;have P:p.coeff 0∈Ideal.span (e 0:Set ai):=by rw[v 0];exact⟨p,l,g,rfl⟩
   rcases Submodule.mem_span_finset.1 P with⟨c,_,hc⟩
   have O:p=∑ s∈e 0,C (c s)*a 0 s:=by
    ext k;rw[finsetSum_coeff];rcases k with _ | k
    · simp only[coeff_C_mul]
      exact hc.symm.trans (sum_congr rfl fun s b=>by
       rw[(d 0 s b).2.2,smul_eq_mul])
    · rw[g (k+1) (zero_lt_succ k)];symm
      exact sum_eq_zero fun s b=>by rw[coeff_C_mul,(d 0 s b).2.1 (k+1) (zero_lt_succ k),mul_zero]
   rw[O];exact Submodule.sum_mem _ fun s b=>Ideal.mul_mem_left _ _
    (io (Finset.mem_coe.2 (o 0 (zero_le D) s b)))
  | succ N ih =>
   intro p l g;let m:ℕ:=min (N+1) D;have V:m≤D:=Nat.min_le_right _ _
   have k2:m≤N+1:=Nat.min_le_left _ _
   have Q:p.coeff (N+1)∈L m:=by
    have h1:p.coeff (N+1)∈L (N+1):=⟨p,l,g,rfl⟩;by_cases x:N+1≤D
    · have:m=N+1:=Nat.min_eq_left x;rwa[this]
    · have:m=D:=Nat.min_eq_right (by
      omega)
      rw[this,←B (N+1) (by omega)];exact h1
   rw[←v m] at Q;rcases Submodule.mem_span_finset.1 Q with⟨c,_,hc⟩
   let sub:gs ai := ∑ s∈e m,(C (c s)*X ^ (N+1-m))*a m s
   have t:sub∈Ideal.span (G:Set (gs ai)) :=Submodule.sum_mem _ fun s b=>Ideal.mul_mem_left _ _
     (io (Finset.mem_coe.2 (o m V s b)))
   have A:sub∈I:=Ideal.span_le.2 R t
   have E:p-sub∈Ideal.span (G:Set (gs ai)):=by
    refine ih (p-sub) (I.sub_mem l A) fun k z=>?_
    rw[Polynomial.coeff_sub,finsetSum_coeff]
    have j:∀ s∈e m,((C (c s)*X ^ (N+1-m))*a m s).coeff k =
      c s*(if k<N+1-m then 0 else (a m s).coeff (k-(N+1-m))):=by
     intro s _;rw[mul_assoc,coeff_C_mul,Polynomial.X_pow_mul,coeff_mul_X_pow'];by_cases H:N+1-m≤k
     · rw[if_pos H,if_neg (by omega)]
     · rw[if_neg H,if_pos (by omega)]
    by_cases k0:k=N+1
    · subst k0
      have M:∑ s∈e m,((C (c s)*X ^ (N+1-m))*a m s).coeff (N+1) =p.coeff (N+1) :=
       (sum_congr rfl fun s b=>by
        rw[j s b,if_neg (by omega),show N+1-(N+1-m)=m by omega,(d m s b).2.2,smul_eq_mul]).trans hc
      rw[M,sub_self]
    · rw[g k (by
      omega),zero_sub,neg_eq_zero]
      refine sum_eq_zero fun s b=>?_
      rw[j s b];split_ifs with H
      · exact mul_zero _
      · rw[(d m s b).2.1 _ (by omega),mul_zero]
   have:p=p-sub+sub:=(sub_add_cancel p sub).symm;rw[this];exact Submodule.add_mem _ E t
 intro p l;exact J p.natDegree p l fun k z=>Polynomial.coeff_eq_zero_of_natDegree_lt z
private def d8 {S T : Type u} [Ring S] [Ring T]
 (f : S →+* T) (x : T) (hc : ∀ s, Commute (f s) x) : gs S →+* T :=
 (liftNCRingHom f ⟨⟨fun k=>Multiplicative.ofAdd (x ^ Multiplicative.toAdd k),pow_zero x⟩,
   fun a b=>pow_add x a.toAdd b.toAdd⟩
  (fun s k=>(hc s).pow_right k.toAdd)).comp (toFinsuppIso S).toRingHom
private lemma cb {S T : Type u} [Ring S] [Ring T]
 (f : S →+* T) (x : T) (d : ∀ s, Commute (f s) x) (i : ℕ) (s : S) :
 d8 f x d (Polynomial.monomial i s)=f s*x ^ i:=by
 let g:Multiplicative ℕ →* T :=⟨⟨fun k=>x ^ k.toAdd,pow_zero x⟩,fun a b=>pow_add x a.toAdd b.toAdd⟩
 have c:(toFinsuppIso S) (Polynomial.monomial i s) =
  single i s:=Polynomial.toFinsupp_monomial i s
 change liftNCRingHom f g (fun s k=>(d s).pow_right k.toAdd)
  ((toFinsuppIso S) (Polynomial.monomial i s))=f s*x ^ i
 rw[c];exact @AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _ _ f g
  (fun s k=>(d s).pow_right k.toAdd) i s
private lemma dr {S T : Type u} [Ring S] [Ring T]
 (f : S →+* T) (x : T) (a : ∀ s, Commute (f s) x) (s : S) :
 d8 f x a (C s)=f s:=by
 rw[←monomial_zero_left,cb,pow_zero,mul_one]
private lemma ea {S T : Type u} [Ring S] [Ring T]
 (f : S →+* T) (x : T) (a : ∀ s, Commute (f s) x) :
 d8 f x a X=x:=by
 rw[X,cb,map_one,one_mul,pow_one]
private def eV :
 (gs ai)ᵐᵒᵖ ≃+* gs aiᵐᵒᵖ:=by
 let d:ai →+* (gs aiᵐᵒᵖ)ᵐᵒᵖ :=⟨⟨⟨fun s=>op (C (op s)),
   by change op (C (1:aiᵐᵒᵖ))=1;rw[map_one];rfl⟩,
   fun a b=>by
    change op (C (op b*op a))=_;rw[map_mul];rfl⟩,
   by change op (C (0:aiᵐᵒᵖ))=0;rw[map_zero];rfl,
   fun a b=>by
    change op (C (op a+op b))=_;rw[map_add];rfl⟩
 let g₁:=d8 d (op (X:gs aiᵐᵒᵖ)) fun s =>i2 (commute_X (C (op s)))
 let e:(gs ai)ᵐᵒᵖ →+* gs aiᵐᵒᵖ :=⟨⟨⟨fun p=>(g₁ p.unop).unop,i0 unop (map_one g₁)⟩,
   fun a b=>i0 unop (g₁.map_mul b.unop a.unop)⟩,i0 unop (map_zero g₁),
   fun a b=>i0 unop (g₁.map_add a.unop b.unop)⟩
 let c:gs aiᵐᵒᵖ →+* (gs ai)ᵐᵒᵖ :=d8
   ⟨⟨⟨fun s=>op (C s.unop),
    by change op (C (1:ai))=1;rw[map_one];rfl⟩,
    fun a b=>by
     change op (C (b.unop*a.unop))=_;rw[map_mul];rfl⟩,
    by change op (C (0:ai))=0;rw[map_zero];rfl,
    fun a b=>by
     change op (C (a.unop+b.unop))=_;rw[map_add];rfl⟩
   (op (X:gs ai))
   (fun s=>i2 (commute_X (C s.unop)))
 have f:∀ i s,e (op (Polynomial.monomial i s)) =Polynomial.monomial i (op s):=fun i s=>by
  have k:g₁ (Polynomial.monomial i s)=d s*op X ^ i :=cb d _ _ i s
  change(g₁ (Polynomial.monomial i s)).unop=_;rw[k];change(X:gs aiᵐᵒᵖ) ^ i*C (op s)=_
  rw[((commute_X (C (op s))).pow_left i).eq,C_mul_X_pow_eq_monomial]
 refine ofRingHom e c
  (ringHom_ext' (ib fun s=>by
    have g:c (C s)=op (C s.unop) :=dr _ _ _ s;have h:g₁ (C s.unop)=d s.unop:=dr d _ _ s.unop
    change e (c (C s))=C s;rw[g];change(g₁ (C s.unop)).unop=_;rw[h];rfl)
   (by
    have g:c X=op X:=ea _ _ _;have h:g₁ X=op X:=ea d _ _;change e (c X)=X
    rw[g];change(g₁ X).unop=_;rw[h];rfl))
  (ib fun p=>i2 <| by
   have j:∀ q:gs ai,(c (e (op q))).unop=q:=fun q=>by
    induction q using induction_on' with
    | add a b l m =>rw[op_add,map_add,map_add,unop_add,l,m]
    | monomial i s =>
     have g:c (Polynomial.monomial i (op s)) =op (C s)*op X ^ i :=cb _ _ _ i (op s);rw[f,g]
     change(X:gs ai) ^ i*C s=_;rw[((commute_X (C s)).pow_left i).eq,C_mul_X_pow_eq_monomial]
   exact j p.unop)
private lemma et
 (e : a8 ≃+* a9) [IsNoetherianRing a8] : IsNoetherianRing a9 :=
 isNoetherianRing_of_surjective a8 a9 e.toRingHom e.surjective
private lemma dk [IsNoetherianRing aiᵐᵒᵖ] :
 IsNoetherianRing (gs ai)ᵐᵒᵖ:=by
 have _:IsNoetherianRing (gs aiᵐᵒᵖ):=c4 aiᵐᵒᵖ;exact et (eV ai).symm
private abbrev d2 (S A B : Type u) [Ring S]
 [AddCommMonoid A] [AddCommMonoid B] :
 gO S (A×B) ≃+* gO (gO S B) A :=
 AddMonoidAlgebra.curryRingEquiv
private lemma ey {S A B : Type u} [Ring S]
 [AddCommMonoid A] [AddCommMonoid B] (a : A) (b : B) (s : S) :
 d2 S A B (single (a,b) s) =
  single a (single b s) :=
 AddMonoidAlgebra.curryRingEquiv_single a b s
private def bj :
 gG ai (ULift.{u} (Fin 0)) ≃+* ai:=by
 let b:gG ai (ULift.{u} (Fin 0)) →+* ai :=liftNCRingHom (RingHom.id ai)
   ⟨⟨fun _=>1,rfl⟩,fun _ _=>(one_mul 1).symm⟩
   (fun s _=>Commute.one_right s)
 refine ofRingHom b singleZeroRingHom
  (ib fun s=>by simp[b])
  (ringHom_ext (fun s=>by simp[b]) fun a=>by
   have c:a=0:=i8 fun i=>elim0 i.down;subst c;simp[b])
private def eN (A B : Type u) :
 (A⊕B →₀ ℕ) ≃+ (A →₀ ℕ)×(B →₀ ℕ) where
 toFun f:=(f.comapDomain Sum.inl Sum.inl_injective.injOn,f.comapDomain inr Sum.inr_injective.injOn)
 invFun p:=p.1.mapDomain Sum.inl+p.2.mapDomain inr
 left_inv f:=by
  ext x;rcases x with a | b
  · simp[Finsupp.mapDomain_apply_of_injective Sum.inl_injective,Finsupp.mapDomain_of_notMem_range]
  · simp[Finsupp.mapDomain_apply_of_injective Sum.inr_injective,Finsupp.mapDomain_of_notMem_range]
 right_inv p:=by
  rcases p with⟨c,d⟩
  apply Prod.ext <;> ext x <;>
   simp[Finsupp.mapDomain_apply_of_injective Sum.inl_injective,Finsupp.mapDomain_of_notMem_range,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
 map_add' f g:=by apply Prod.ext <;> ext x <;> simp
private def eU (T : Type u) [Ring T] :
 gO T (ULift.{u} ℕ) ≃+* gs T:=by
 let e:ULift.{u} ℕ ≃+ ℕ :=⟨⟨ULift.down,ULift.up,fun _=>rfl,fun _=>rfl⟩,fun _ _=>rfl⟩
 let eA:gO T (ULift.{u} ℕ) ≃+* gO T ℕ :=ofRingHom
   (mapDomainRingHom T e.toAddMonoidHom)
   (mapDomainRingHom T e.symm.toAddMonoidHom)
   (ringHom_ext (fun r=>by simp) (fun b=>by simp))
   (ringHom_ext (fun r=>by simp) (fun a=>by simp))
 exact eA.trans (toFinsuppIso T).symm
private def bG (n : ℕ) :
 gG ai (ULift.{u} (Fin (n+1))) ≃+* gs (gG ai (ULift.{u} (Fin n))):=by
 let b:ULift.{u} (Fin (n+1)) ≃ PUnit.{u+1}⊕ULift.{u} (Fin n) :=
  Equiv.ulift.trans <| (finSuccEquiv' (last n)).trans <|
   (Equiv.optionEquivSumPUnit.{0} (Fin n)).trans <|
    (sumComm _ _).trans (Equiv.sumCongr Equiv.punitEquivPUnit Equiv.ulift.symm)
 let a:(PUnit.{u+1} →₀ ℕ) ≃+ ULift.{u} ℕ :=⟨⟨fun f=>ULift.up (f PUnit.unit),
   fun k=>Finsupp.single PUnit.unit k.down,
   fun f=>i8 fun u=>by cases u;simp,
   fun k=>by simp⟩,fun _ _=>rfl⟩
 let c:(ULift.{u} (Fin (n+1)) →₀ ℕ) ≃+ ULift.{u} ℕ×(ULift.{u} (Fin n) →₀ ℕ) :=
  (domLCongr (R:=ℕ) (M:=ℕ) b).toAddEquiv.trans <|
   (eN _ _).trans (AddEquiv.prodCongr a (AddEquiv.refl _))
 exact(bV ai c).trans ((d2 ai _ _).trans (eU _))
private lemma ct {S : Type u} [Ring S]
 (h : ∀ n : ℕ, IsLeftCoherentRing (gG S (ULift.{u} (Fin n)))) :
 gV S:=by
 classical
 intro J;rw[bm];intro q f
 have t:∀{a0 G₀:Type u} [Ring a0] [AddMonoid G₀] (x:gO a0 G₀),
  x=∑ g∈x.coeff.support,single g (x.coeff g):=by
  intro a0 G₀ _ _ x
  let W:gO a0 G₀ →+ (G₀ →₀ a0) :=⟨⟨AddMonoidAlgebra.coeff,
   rfl⟩,fun _ _=>rfl⟩
  ext g
  have hs:=hZ (map_sum W (fun m=>single m (x.coeff m)) x.coeff.support) g
  change(∑ m∈x.coeff.support,single m (x.coeff m)).coeff g=_ at hs;rw[hs]
  exact hZ (sum_single x.coeff).symm g
 have l:∀{a0 G₀:Type u} {ι:Type u} [Ring a0] [AddMonoid G₀] (s:gI ι)
  (g:G₀) (c:ι->a0),
  single g (∑ i∈s,c i)=∑ i∈s,single g (c i):=by
  intro a0 G₀ ι _ _ s g c
  exact induction_on s (by simp) fun i s hi ih=>by rw[iu hi,iu hi,AddMonoidAlgebra.single_add,ih]
 have o:∀{a0 G₀:Type u} [Ring a0] [AddMonoid G₀] (m:ℕ)
  (g:G₀) (c:Fin m->a0),
  single g (∑ i:Fin m,c i) = ∑ i:Fin m,single g (c i):=by
  intro a0 G₀ _ _ m g c;refine induction_on (Finset.univ:gI (Fin m)) (by simp) fun i s hi ih=>?_
  rw[iu hi,iu hi,AddMonoidAlgebra.single_add,ih]
 let K:gI J:=Finset.univ.biUnion fun i=>(f i).coeff.support.biUnion Finsupp.support
 let A:={j:J // j∉K};let B:={j:J // j∈K}
 let eSum:A⊕B ≃ J:=(sumComm A B).trans (Equiv.sumCompl (· ∈ K))
 let k:(J →₀ ℕ) ≃+ (A →₀ ℕ)×(B →₀ ℕ) :=(domLCongr (R:=ℕ) (M:=ℕ) eSum.symm).toAddEquiv.trans (eN A B)
 let eB:B ≃ ULift.{u} (Fin K.card):=K.equivFin.trans Equiv.ulift.symm
 let eRing:gG S J ≃+* gO (gG S (ULift.{u} (Fin K.card))) (A →₀ ℕ) :=(bV S k).trans <|
   (d2 S (A →₀ ℕ) (B →₀ ℕ)).trans (mapRingEquiv (A →₀ ℕ) (dS S eB))
 have z:∀ m s,eRing (single m s) =single (k m).1
   (dS S eB (single (k m).2 s)):=fun m s=>by
  have h1:bV S k (single m s) =
   single (k m) s:=AddMonoidAlgebra.mapDomain_single
  have h2:=ey (S:=S) (k m).1 (k m).2 s;change mapRingEquiv _ _ (d2 S _ _ (bV S k _))=_
  rw[h1,h2];simp[mapRingEquiv]
 have p:∀ i,∃ x:gG S (ULift.{u} (Fin K.card)),eRing (f i)=single 0 x:=fun i=>by
  have P:∀ m∈(f i).coeff.support,(k m).1=0:=fun m T =>
   i8 fun⟨j,hj⟩=>by
    change m j=0;by_contra k1
    exact hj (Finset.mem_biUnion.2 ⟨i,mem_univ i,
     Finset.mem_biUnion.2 ⟨m,T,Finsupp.mem_support_iff.2 k1⟩⟩)
  refine⟨∑ m∈(f i).coeff.support,dS S eB (single (k m).2 ((f i).coeff m)),?_⟩
  conv_lhs=>rw[t (f i)]
  rw[map_sum,l];exact sum_congr rfl fun m T=>by rw[z,P m T]
 let b:Fin q->gG S (ULift.{u} (Fin K.card)):=fun i=>Classical.choose (p i)
 have G:∀ i,eRing (f i)=single 0 (b i) :=fun i=>h9 (p i);rcases(bm _).1 (h K.card) q b with⟨G₀,E⟩
 let e:(Fin q->gG S (ULift.{u} (Fin K.card)))->(Fin q->gG S J) :=
  fun v i=>eRing.symm (single 0 (v i))
 refine⟨G₀.image e,le_antisymm ?_ ?_⟩
 · rw[Submodule.span_le];intro w hw;rcases Finset.mem_image.1 (Finset.mem_coe.1 hw) with⟨v,Z,rfl⟩
   have O:v∈bK b:=E▸io Z;have H:∑ i,v i*b i=0:=O;change ∑ i,eRing.symm (single 0 (v i))*f i=0
   apply eRing.injective
   simp only[map_sum,map_mul,map_zero,apply_symm_apply,G,single_mul_single,add_zero]
   rw[←o,H,AddMonoidAlgebra.single_zero]
 · intro u hu
   have k0:∑ i,eRing (u i)*single 0 (b i)=0:=by
    have:=i0 eRing (show ∑ i,u i*f i=0 from hu);simpa only[map_sum,map_mul,map_zero,G] using this
   let F:gI (A →₀ ℕ):=Finset.univ.biUnion fun i=>(eRing (u i)).coeff.support
   have L:∀ d:A →₀ ℕ,(fun i=>(eRing (u i)).coeff d)∈bK b:=fun d=>by
    change ∑ i,(eRing (u i)).coeff d*b i=0
    have Q:(∑ i,(eRing (u i)*single 0 (b i)).coeff) d=0:=by
     have:(∑ i,eRing (u i)*single 0 (b i)).coeff d=0:=by rw[k0];rfl
     simpa using this
    rw[Finsupp.finsetSum_apply] at Q;refine(sum_congr rfl fun i _=>?_).trans Q
    have U:∀ v:gO (gG S (ULift.{u} (Fin K.card))) (A →₀ ℕ),
     (v*single 0 (b i)).coeff d=v.coeff d*b i:=fun v =>
     AddMonoidAlgebra.induction_linear v (by simp)
      (fun x y hx hy=>by
       rw[add_mul];change(x*_).coeff d+(y*_).coeff d=(x.coeff d+y.coeff d)*b i;rw[hx,hy,add_mul])
      fun d' c=>by
       rw[single_mul_single,add_zero]
       have V:∀(a:A →₀ ℕ) (r:gG S (ULift.{u} (Fin K.card))),
        (single a r).coeff d=if a=d then r else 0:=fun a r =>
        single_apply
       rw[V,V];by_cases I:d'=d
       · rw[if_pos I,if_pos I]
       · rw[if_neg I,if_neg I,zero_mul]
    exact(U (eRing (u i))).symm
   have D:∀ d∈F,(fun i=>eRing.symm (single d ((eRing (u i)).coeff d))) ∈
     span (gG S J) (↑(G₀.image e)):=fun d _=>by
    have T:(fun i=>(eRing (u i)).coeff d) ∈span (gG S (ULift.{u} (Fin K.card))) (G₀:Set _):=E▸L d
    rcases Submodule.mem_span_finset.1 T with⟨c,_,hc⟩
    have Y:(fun i=>eRing.symm (single d ((eRing (u i)).coeff d))) =
     ∑ v∈G₀,eRing.symm (single d (c v))•e v:=by
     funext i;apply eRing.injective;rw[Finset.sum_apply,map_sum]
     simp only[apply_symm_apply,Pi.smul_apply,smul_eq_mul,e,
      map_mul,single_mul_single,add_zero]
     rw[←l];congr 1
     have hci:=congrFun hc i;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hci
     exact hci.symm
    rw[Y];exact Submodule.sum_mem _ fun v Z=>Submodule.smul_mem _ _
     (io (Finset.mem_coe.2 (mem_image_of_mem e Z)))
   have N:u=∑ d∈F,fun i=>eRing.symm (single d ((eRing (u i)).coeff d)):=by
    funext i;apply eRing.injective;rw[Finset.sum_apply,map_sum];simp only[apply_symm_apply]
    conv_lhs=>rw[t (eRing (u i))]
    exact sum_subset (fun d Q=>Finset.mem_biUnion.2 ⟨i,mem_univ i,Q⟩)
     fun d _ Q=>by rw[Finsupp.notMem_support_iff.1 Q,AddMonoidAlgebra.single_zero]
   rw[N];exact Submodule.sum_mem _ D
private def fs :
 gz ai ai ≃+* gs ai:=by
 let d:gz ai ai →+* gs ai :=bI C
   ⟨⟨fun s=>Polynomial.monomial 1 s,Polynomial.monomial_zero_right 1⟩,
    fun a b=>map_add (Polynomial.monomial 1) a b⟩
   (fun r s=>by
    change Polynomial.monomial 1 (r*s)=C r*Polynomial.monomial 1 s;rw[Polynomial.C_mul_monomial])
   (fun r s=>by
    change Polynomial.monomial 1 (s*r)=Polynomial.monomial 1 s*C r
    rw[←monomial_zero_left,monomial_mul_monomial,add_zero])
 let c:gs ai →+* gz ai ai :=d8 (gu ai ai) (gx ai ai 1) fun s=>by
   change gu ai ai s*gx ai ai 1 =gx ai ai 1*gu ai ai s;rw[←b3,←aS]
   change gx ai ai (s*1)=gx ai ai (1*s);rw[mul_one,one_mul]
 refine ofRingHom d c
  (ringHom_ext' (ib fun s=>by
    change d (c (C s))=C s;rw[dr];exact aD _ _ _ _ s)
   (by
    change d (c X)=X;rw[ea];exact(aL _ _ _ _ 1).trans Polynomial.monomial_one_one_eq_X))
  (bL (ib fun s=>by
    change c (d (gu ai ai s))=gu ai ai s;rw[aD,dr])
   (ia fun s=>by
    change c (d (gx ai ai s))=gx ai ai s;rw[aL];change c (Polynomial.monomial 1 s)=_
    rw[cb,pow_one,←b3,smul_eq_mul,mul_one]))
private lemma fc : gB aiᵐᵒᵖ ai:=by
 let e:ai ≃ₗ[aiᵐᵒᵖ] aiᵐᵒᵖ :={
   toFun:=op,invFun:=unop,
   map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl,
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 exact Projective.of_equiv e.symm
private lemma cY {g : ℕ}
 (a : gD a4 g) : gD (gs a4) (g+1):=by
 have _:gB a4ᵐᵒᵖ a4:=fc a4;exact(br (fs a4) _).1 (aE a4 a4 a)
private lemma cO {S : Type u} [Ring S] {g : ℕ}
 (hg : gD S g) :
 ∀ n:ℕ,gD (gG S (ULift.{u} (Fin n))) (g+n)
 | 0=>(br (bj S) _).2 hg
 | n+1=>(br (bG S n) _).2 (cY (cO hg n))
private lemma ek : gD ak 0 := fun M _ _=>.zero M inferInstance
private lemma b1 :
 gD (gs ak) 1 :=
 cY (ek ak)
private lemma bi (k : Type u) [h4 k] :
 ∀ d:ℕ,gD (gH (Fin d) k) d
 | 0=>(br (isEmptyAlgEquiv k (Fin 0)).toRingEquiv _).2 (ek k)
 | d+1=>(br (finSuccEquiv k d).toRingEquiv _).2 (cY (bi k d))
private def b7 (R : Type u) [gS R] : R ≃+* Rᵐᵒᵖ where
 toFun:=op
 invFun:=unop
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' a b:=i0 op (mul_comm a b)
 map_add' _ _:=rfl
private lemma b8 {g : ℕ}
 (hg : gD a6 g) : gK a6 g :=
 (br (b7 a6) _).1 hg
private lemma aP {g : ℕ}
 (hc : gV a4) (hg : gD a4 g) :
 gJ a4 :=
 ⟨hc,fun n=>ax (hc (ULift.{u} (Fin n))) (cO hg n)⟩
private lemma aN {g : ℕ}
 (hc : gL a4) (hg : gK a4 g) :
 gX a4 :=
 aP hc hg
private abbrev bh (_R M : Type u) [gq M] : Type u := ℕ →₀ M
private def ba {S M : Type u} [Ring S] [gq M] [gr S M]
 (p : gs S) (u : ℕ →₀ M) : ℕ →₀ M :=
 p.sum fun i s=>u.sum fun j m=>Finsupp.single (i+j) (s•m)
private lemma c1 {S M : Type u} [Ring S] [gq M] [gr S M]
 (i : ℕ) (s : S) (j : ℕ) (m : M) :
 ba (Polynomial.monomial i s) (Finsupp.single j m) = Finsupp.single (i+j) (s•m):=by
 unfold ba
 rw[Polynomial.sum_monomial_index,sum_single_index]
 · rw[smul_zero,single_zero]
 · simp[Finsupp.sum]
private lemma c7 {S M : Type u} [Ring S] [gq M] [gr S M]
 (p q : gs S) (u : ℕ →₀ M) :
 ba (p+q) u=ba p u+ba q u:=by
 unfold ba
 exact Polynomial.sum_add_index p q _ (fun _=>by simp[Finsupp.sum]) fun i a b=>by
  simp only[Finsupp.sum,←iv,add_smul,single_add]
private lemma bP {S M : Type u} [Ring S] [gq M] [gr S M]
 (p : gs S) (u v : ℕ →₀ M) :
 ba p (u+v)=ba p u+ba p v:=by
 unfold ba
 simp only[sum_def];rw[←iv];refine sum_congr rfl fun i _ =>
  sum_add_index' (fun _=>by rw[smul_zero,single_zero]) fun _ b a=>by rw[smul_add,single_add]
private lemma eO {S M : Type u} [Ring S] [gq M] [gr S M]
 (u : ℕ →₀ M) : ba (0:gs S) u=0:=by
 unfold ba
 exact Polynomial.sum_zero_index (f:=fun i (s:S)=>u.sum fun j m=>Finsupp.single (i+j) (s•m))
private lemma bZ {S M : Type u} [Ring S] [gq M] [gr S M]
 (p : gs S) : ba p (0:ℕ →₀ M)=0:=by
 unfold ba;simp[sum_def,Finsupp.sum]
private abbrev f8 (S M : Type u) [Ring S] [gq M] [gr S M] :
 gr (gs S) (ℕ →₀ M) where
 smul:=ba
 one_smul u:=by
  change ba 1 u=u;rw[←Polynomial.monomial_zero_one];refine induction_linear u (bZ _)
   (fun x y d c=>by rw[bP,d,c]) fun j m=>?_
  rw[c1,zero_add,one_smul]
 mul_smul p q u:=by
  change ba (p*q) u=ba p (ba q u)
  induction p using induction_on' with
  | add l i b a =>rw[add_mul,c7,c7,b,a]
  | monomial g k =>
   induction q using induction_on' with
   | add n e b a =>rw[mul_add,c7,c7,bP,b,a]
   | monomial h f =>
    refine induction_linear u
     (by rw[bZ,bZ,bZ])
     (fun x y d c=>by
      rw[bP,bP,bP,d,c]) fun j m=>?_
    rw[monomial_mul_monomial,c1,c1,c1,add_assoc,mul_smul]
 smul_zero:=bZ
 smul_add:=bP
 add_smul:=c7
 zero_smul:=eO
private instance gc (R M : Type u) [Ring R] [gq M]
 [gr R M] : gr (gs R) (bh R M) :=
 f8 R M
private instance gd (R M : Type u) [Ring R] [gq M]
 [gr Rᵐᵒᵖ M] : gr (gs R)ᵐᵒᵖ (bh R M) :=
 @av (gs R)ᵐᵒᵖ (gs Rᵐᵒᵖ) _ _ (eV R).toRingHom (bh R M) _ (f8 Rᵐᵒᵖ M)
private lemma fi (i : ℕ) (s : a4) :
 eV a4 (op (Polynomial.monomial i s)) = Polynomial.monomial i (op s):=by
 let c:a4 →+* (gs a4ᵐᵒᵖ)ᵐᵒᵖ :=⟨⟨⟨fun t=>op (C (op t)),
   by change op (C (1:a4ᵐᵒᵖ))=1;rw[map_one];rfl⟩,
   fun a b=>by
    change op (C (op b*op a))=_;rw[map_mul];rfl⟩,
   by change op (C (0:a4ᵐᵒᵖ))=0;rw[map_zero];rfl,
   fun a b=>by
    change op (C (op a+op b))=_;rw[map_add];rfl⟩
 have d:=cb c (op (X:gs a4ᵐᵒᵖ))
  (fun t=>i2 (commute_X (C (op t))))
  i s
 refine(i0 unop d).trans ?_
 change(X:gs a4ᵐᵒᵖ) ^ i*C (op s)=_
 rw[((commute_X (C (op s))).pow_left i).eq,C_mul_X_pow_eq_monomial]
private lemma bA {R M : Type u} [Ring R] [gq M] [gr R M]
 (i : ℕ) (r : R) (j : ℕ) (m : M) :
 (Polynomial.monomial i r•(Finsupp.single j m:bh R M)) = Finsupp.single (i+j) (r•m) :=
 c1 i r j m
private lemma bf {R M : Type u} [Ring R] [gq M] [gr Rᵐᵒᵖ M]
 (i : ℕ) (r : R) (j : ℕ) (m : M) :
 (op (Polynomial.monomial i r)•(Finsupp.single j m:bh R M)) = Finsupp.single (i+j) (op r•m):=by
 change ba (eV R (op (Polynomial.monomial i r))) (Finsupp.single j m)=_;rw[fi,c1]
private instance gf (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gw (gs R) (gs R)ᵐᵒᵖ (bh R M):=by
 refine⟨fun p q u=>?_⟩
 induction p using induction_on' with
 | add f e c b=>simp only[add_smul,smul_add,c,b]
 | monomial i r =>
  have h:∀ a:gs R,Polynomial.monomial i r•(op a•u) =op a•(Polynomial.monomial i r•u):=fun a=>by
   induction a using induction_on' with
   | add g d c b =>rw[op_add,add_smul,smul_add,add_smul,c,b]
   | monomial j s =>
    refine induction_linear u (by simp) (fun x y n l=>by simp only[smul_add,n,l]) fun k m=>?_
    rw[bf,bA,bA,bf,
     show i+(j+k)=j+(i+k) by omega,smul_comm]
  exact h q.unop
private def eE :
 gz (gs ad) (bh ad ae) ≃+* gs (gz ad ae):=by
 let f:gs ad →+* gs (gz ad ae) :=Polynomial.mapRingHom (gu ad ae)
 let e:bh ad ae →+ gs (gz ad ae) :=liftAddHom fun j =>
   {
    toFun:=fun m=>Polynomial.monomial j (gx ad ae m),
    map_zero':=by rw[map_zero,Polynomial.monomial_zero_right],
    map_add':=fun a b=>by rw[map_add,map_add]}
 let toF:gz (gs ad) (bh ad ae) →+* gs (gz ad ae) :=bI f e
   (fun p u=>by
    induction p using induction_on' with
    | add t s n k=>rw[add_smul,map_add,map_add,add_mul,n,k]
    | monomial i r =>
     refine induction_linear u (by simp)
      (fun x y E B=>by rw[smul_add,map_add,map_add,mul_add,E,B]) fun j m=>?_
     rw[bA];simp[f,e,b3,monomial_mul_monomial])
   (fun p u=>by
    induction p using induction_on' with
    | add t s n k =>change e ((op t+op s)•u)=_;rw[add_smul,map_add,map_add,mul_add,n,k]
    | monomial i r =>
     refine induction_linear u (by simp)
      (fun x y E B=>by rw[smul_add,map_add,map_add,add_mul,E,B]) fun j m=>?_
     rw[bf];simp[f,e,aS,monomial_mul_monomial,add_comm i j])
 let ι₀:=gu (gs ad) (bh ad ae);let ι₁:=gx (gs ad) (bh ad ae)
 let c:gz ad ae →+* gz (gs ad) (bh ad ae) :=bI (ι₀.comp C)
   (ι₁.comp (Finsupp.singleAddHom 0))
   (fun r m=>by
    change ι₁ (Finsupp.single 0 (r•m))=ι₀ (C r)*ι₁ (Finsupp.single 0 m)
    rw[←b3,←monomial_zero_left,bA,zero_add])
   (fun r m=>by
    change ι₁ (Finsupp.single 0 (op r•m)) =ι₁ (Finsupp.single 0 m)*ι₀ (C r)
    rw[←aS,←monomial_zero_left,bf,zero_add])
 have q:∀ z:gz ad ae,Commute (c z) (ι₀ X):=by
  let sub:Subring (gz ad ae) :={
    carrier:={z | Commute (c z) (ι₀ X)},
    mul_mem':=fun w F=>by change c (_*_)*_ = _*c (_*_);rw[map_mul];exact Commute.mul_left w F,
    one_mem':=by change c 1*_ = _*c 1;rw[map_one];exact Commute.one_left _,
    add_mem':=fun w F=>by change c (_+_)*_ = _*c (_+_);rw[map_add];exact Commute.add_left w F,
    zero_mem':=by change c 0*_ = _*c 0;rw[map_zero];exact Commute.zero_left _,
    neg_mem':=fun w=>by
     change c (-_)*_ = _*c (-_);rw[map_neg];exact Commute.neg_left w}
  let inc:sub →+* gz ad ae:=sub.subtype
  have o:∀ r:ad,gu ad ae r∈sub:=fun r=>by
   change c (gu ad ae r)*ι₀ X =ι₀ X*c (gu ad ae r)
   dsimp only[c];rw[aD,RingHom.comp_apply,←map_mul,←map_mul];exact i0 ι₀ (commute_X (C r)).symm
  have h:∀ m:ae,gx ad ae m∈sub:=fun m=>by
   change c (gx ad ae m)*ι₀ X =ι₀ X*c (gx ad ae m)
   dsimp only[c];rw[aL,comp_apply,Finsupp.singleAddHom_apply,←aS,←b3,X,bf,bA,op_one,
    one_smul,one_smul]
  let l:gz ad ae →+* sub :=bI
    ⟨⟨⟨fun r=>⟨gu ad ae r,o r⟩,i3 (map_one _)⟩,fun a b=>i3 (map_mul _ a b)⟩,i3 (map_zero _),
     fun a b=>i3 (map_add _ a b)⟩
    ⟨⟨fun m=>⟨gx ad ae m,h m⟩,i3 (map_zero _)⟩,fun a b=>i3 (map_add _ a b)⟩
    (fun r m=>i3 (b3 ad ae r m))
    (fun r m=>i3 (aS ad ae r m))
  have A:inc.comp l=RingHom.id _ :=bL (ib fun r=>by simp[inc,l,aD]) (ia fun m=>by simp[inc,l,aL])
  intro z;have G:(inc.comp l) z=z:=hZ A z;rw[←G];exact(l z).2
 let d:gs (gz ad ae) →+* gz (gs ad) (bh ad ae) :=d8 c (ι₀ X) q
 have v:∀ j (m:ae),ι₁ (Finsupp.single j m)=ι₁ (Finsupp.single 0 m)*ι₀ X ^ j:=fun j m=>by
  rw[←map_pow,←aS,X_pow_eq_monomial,bf,add_zero,op_one,one_smul]
 let g:gz ad ae →+* gs (gz ad ae):=C
 have D:(toF.comp d).comp g=g := @bL ad _ ae _ _ _ (gs (gz ad ae)) _
   ((toF.comp d).comp g) g
   (ib fun r=>by
    change toF (d (C (gu ad ae r))) =C (gu ad ae r);dsimp only[d];rw[dr];dsimp only[c,toF]
    rw[aD,RingHom.comp_apply,aD];exact map_C _)
   (ia fun m=>by
    change toF (d (C (gx ad ae m))) =C (gx ad ae m);dsimp only[d];rw[dr];dsimp only[c,toF,e]
    rw[aL,comp_apply,Finsupp.singleAddHom_apply,aL,liftAddHom_apply_single]
    exact @monomial_zero_left (gz ad ae) _ (gx ad ae m))
 refine ofRingHom toF d
  (ringHom_ext' D (by
    change toF (d X)=X;dsimp only[d];rw[ea];dsimp only[toF,f];rw[aD];exact map_X _))
  (bL (ringHom_ext' (ib fun r=>by
     change d (toF (ι₀ (C r)))=ι₀ (C r);dsimp only[toF,f,d];rw[aD]
     change d8 c _ _ (Polynomial.map (gu ad ae) (C r))=_;rw[map_C,dr];dsimp only[c];rw[aD];rfl)
    (by
     change d (toF (ι₀ X))=ι₀ X;dsimp only[toF,f,d];rw[aD]
     change d8 c _ _ (Polynomial.map (gu ad ae) X)=_;rw[map_X,ea]))
   (addHom_ext fun j m=>by
    change d (toF (ι₁ (Finsupp.single j m)))=ι₁ (Finsupp.single j m)
    dsimp only[toF,e,d];rw[aL,liftAddHom_apply_single]
    change d8 c _ _ (Polynomial.monomial j (gx ad ae m))=_;rw[cb];dsimp only[c];rw[aL]
    exact(v j m).symm))
private lemma eP (R M : Type u) [Ring R] [gq M]
 [gr Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] :
 gB (gs R)ᵐᵒᵖ (bh R M):=by
 let P:=(gs R)ᵐᵒᵖ;refine Projective.of_lifting_property fun{A B} _ _ _ _ f g E=>?_
 let k:Rᵐᵒᵖ →+* P :=⟨⟨⟨fun r=>op (C (unop r)),
   by change op (C (1:R))=1;rw[map_one];rfl⟩,
   fun a b=>by
    change op (C (unop b*unop a)) =op (C (unop b)*C (unop a));rw[map_mul]⟩,
   by change op (C (0:R))=0;rw[map_zero];rfl,
   fun a b=>by
    change op (C (unop a+unop b))=_;rw[map_add];rfl⟩
 let _:gr Rᵐᵒᵖ A:=av k A;let _:gr Rᵐᵒᵖ B:=av k B
 let F:A →ₗ[Rᵐᵒᵖ] B :=⟨⟨f,
   map_add f⟩,fun r a=>f.map_smul (k r) a⟩
 let z:M →ₗ[Rᵐᵒᵖ] B :={
   toFun:=fun m=>g (Finsupp.single 0 m),
   map_add':=fun a b=>by rw[single_add,map_add],
   map_smul':=fun r m=>by
    have s:(Finsupp.single 0 (r•m):bh R M)=k r•Finsupp.single 0 m:=by
     change Finsupp.single 0 (op r.unop•m) =op (C r.unop)•Finsupp.single 0 m
     rw[←monomial_zero_left,bf,zero_add]
    change g (Finsupp.single 0 (r•m))=k r•g (Finsupp.single 0 m);rw[s,g.map_smul]}
 rcases projective_lifting_property F z E with⟨lR,o⟩
 let c:bh R M →+ A :=liftAddHom fun j =>
   {
    toFun:=fun m=>op (X ^ j:gs R)•lR m,
    map_zero':=by rw[map_zero,smul_zero],
    map_add':=fun a b=>by rw[map_add,smul_add]}
 have d:∀ j (m:M),(Finsupp.single j m:bh R M) =op (X ^ j:gs R)•Finsupp.single 0 m:=fun j m=>by
  rw[X_pow_eq_monomial,bf,add_zero,op_one,one_smul]
 refine⟨{
  toFun:=c,
  map_add':=map_add c,
  map_smul':=fun p u=>by
   have D:∀ q:gs R,
    c (op q•u)=op q•c u:=fun q=>by
    induction q using induction_on' with
    | add w t h e =>rw[op_add,add_smul,map_add,h,e,add_smul]
    | monomial i r =>
     refine induction_linear u (by simp)
      (fun x y n l=>by rw[smul_add,map_add,map_add,smul_add,n,l])
      fun j m=>?_
     rw[bf];simp only[c,liftAddHom_apply_single,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
     have v:=lR.map_smul (op r) m;change lR (op r•m)=op (C r)•lR m at v;rw[v,←mul_smul,←mul_smul]
     congr 1;apply i0 op
     change C r*X ^ (i+j) =X ^ j*Polynomial.monomial i r
     rw[X_pow_eq_monomial,←monomial_zero_left,X_pow_eq_monomial,monomial_mul_monomial,
      monomial_mul_monomial,mul_one,one_mul,zero_add,add_comm j i]
   exact D p.unop},
  LinearMap.ext fun u=>by
   refine induction_linear u (by simp)
    (fun x y n l=>by simp only[LinearMap.comp_apply,map_add] at n l ⊢;rw[n,l])
    fun j m=>?_
   change f (c (Finsupp.single j m))=g (Finsupp.single j m)
   simp only[c,liftAddHom_apply_single,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
   rw[f.map_smul,d j m,g.map_smul];exact i0 _ (LinearMap.congr_fun o m)⟩
private lemma f6 (R M : Type u) [Ring R] [gq M]
 [gr Rᵐᵒᵖ M] [ip Rᵐᵒᵖ M] :
 ip (gs R)ᵐᵒᵖ (bh R M):=by
 classical
 rcases Module.Finite.fg_top (R:=Rᵐᵒᵖ) (M:=M) with⟨s,e⟩
 refine Module.Finite.of_fg_top ⟨s.image (fun m:M=>(Finsupp.single 0 m:bh R M)),
  eq_top_iff.2 fun u _=>?_⟩
 refine induction_linear u (Submodule.zero_mem _) (fun x y a d=>Submodule.add_mem _ a d) fun j m=>?_
 have g:m∈span Rᵐᵒᵖ (s:Set M):=e▸mem_top;rcases Submodule.mem_span_finset.1 g with⟨c,_,h⟩
 have b:(Finsupp.single j m:bh R M) = ∑ x∈s,op (Polynomial.monomial j (unop (c x))) •
   (Finsupp.single 0 x:bh R M):=by
  simp only[bf,add_zero,op_unop];rw[←h]
  exact induction_on s (single_zero j) fun x i a f=>by rw[iu a,iu a,single_add,f]
 rw[b];exact Submodule.sum_mem _ fun x a=>Submodule.smul_mem _ _
  (io (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x,a,rfl⟩)))
private lemma f2 (R M : Type u) [Ring R] [gq M]
 [gr R M] (Y : IsLeftFlatMod R M) :
 IsLeftFlatMod (gs R) (bh R M):=by
 rw[bk];intro g l _ _ _ _ f W
 let B:Rᵐᵒᵖ →+* (gs R)ᵐᵒᵖ :=⟨⟨⟨fun r=>op (C (unop r)),
   by change op (C (1:R))=1;rw[map_one];rfl⟩,
   fun a b=>by
    change op (C (unop b*unop a)) =op (C (unop b)*C (unop a));rw[map_mul]⟩,
   by change op (C (0:R))=0;rw[map_zero];rfl,
   fun a b=>by
    change op (C (unop a+unop b))=_;rw[map_add];rfl⟩
 have o (N:Type u) [gq N] [gr (gs R)ᵐᵒᵖ N] :
  ∃ e:BimodTensor (gs R) N (bh R M) ≃+ @BimodTensor R _ N _ (av B N) M _ _,
   ∀(n:N) j (m:M),e (gv (gs R) n (Finsupp.single j m)) = @gv R _ N _ (av B N) M _ _
     (op (X ^ j:gs R)•n) m:=by
  let _:gr Rᵐᵒᵖ N:=av B N
  let c (n:N):bh R M →+ BimodTensor R N M :=liftAddHom fun j =>
    ⟨⟨fun m=>gv R (op (X ^ j:gs R)•n) m,aH R _⟩,fun a b=>aF R _ a b⟩
  have d:∀ n j m,c n (Finsupp.single j m) =gv R (op (X ^ j:gs R)•n) m :=
   fun n j m=>liftAddHom_apply_single _ j m
  have q:∀ h k u,c (h+k) u=c h u+c k u :=
   fun h k u=>induction_linear u (by simp only[map_zero,add_zero])
    (fun a b L Q=>by simp only[map_add,L,Q];abel) fun j m=>by rw[d,d,d,smul_add,aK]
  let toF:BimodTensor (gs R) N (bh R M) →+ BimodTensor R N M :=cp (gs R)
    {
     toFun:=c,
     map_zero':=ia fun u=>induction_linear u (map_zero _)
      (fun a b L Q=>by
       have O:c 0 a=0:=L;have K:c 0 b=0:=Q;change c 0 (a+b)=0;rw[map_add,O,K,add_zero])
      fun j m=>by change c 0 _ = 0;rw[d,smul_zero,aO],
     map_add':=fun h k=>ia (q h k)}
    (fun p n u=>by
     induction p using induction_on' with
     | add w s G F =>
      change c (op (w+s)•n) u=c n ((w+s)•u);rw[op_add,add_smul,add_smul,map_add]
      exact(q (op w•n) (op s•n) u).trans (i1 (· + ·) G F)
     | monomial i r =>
      refine induction_linear u (by rw[smul_zero,map_zero,map_zero])
       (fun x y H D=>by rw[smul_add,map_add,map_add,H,D]) fun j m=>?_
      change c (op (Polynomial.monomial i r)•n) (Finsupp.single j m) =
       c n (Polynomial.monomial i r•Finsupp.single j m)
      rw[bA,d,d,←bu R r];refine i0 (fun z:N=>gv R z m) ?_
      change op (X ^ j:gs R) •(op (Polynomial.monomial i r)•n) =op (C r) •(op (X ^ (i+j):gs R)•n)
      rw[←mul_smul,←mul_smul];congr 1;apply i0 op
      change Polynomial.monomial i r*X ^ j =X ^ (i+j)*C r
      rw[X_pow_eq_monomial,X_pow_eq_monomial,←monomial_zero_left,monomial_mul_monomial,
       monomial_mul_monomial,mul_one,one_mul,add_zero])
  have v:∀ n j m,toF (gv (gs R) n (Finsupp.single j m)) =gv R (op (X ^ j:gs R)•n) m:=fun n j m =>
   (b0 (gs R) _ _ n (Finsupp.single j m)).trans (d n j m)
  let invF:BimodTensor R N M →+ BimodTensor (gs R) N (bh R M) :=cp R
    ⟨⟨fun n =>
     {
      toFun:=fun m=>gv (gs R) n (Finsupp.single 0 m),
      map_zero':=by rw[single_zero,aH],
      map_add':=fun a b=>by rw[single_add,aF]},
     by ext m;exact aO _ _⟩,fun h k=>by ext m;exact aK _ h k _⟩
    (fun r n m=>by
     change gv (gs R) (op (C r)•n)
      (Finsupp.single 0 m) =
      gv (gs R) n (Finsupp.single 0 (r•m))
     rw[bu,←monomial_zero_left,bA,zero_add])
  have t:∀ n m,invF (gv R n m)=gv (gs R) n (Finsupp.single 0 m) :=b0 R _ _
  exact⟨⟨⟨toF,invF,fun z=>hZ (aq (g₁:=invF.comp toF) (g₂:=AddMonoidHom.id _) fun n u =>
     induction_linear u
      (by rw[aH,map_zero,map_zero])
      (fun x y H D=>by
       rw[aF,map_add,AddMonoidHom.id_apply];exact i1 (· + ·) H D)
      fun j m=>by
       change invF (toF (gv (gs R) n (Finsupp.single j m))) =gv (gs R) n (Finsupp.single j m)
       rw[v,t,bu,X_pow_eq_monomial,bA,add_zero,one_smul]) z,
   fun z=>hZ
    (aq (g₁:=toF.comp invF) (g₂:=AddMonoidHom.id _) fun n m=>by
     change toF (invF (gv R n m))=gv R n m;rw[t,v,pow_zero,op_one,one_smul]) z⟩,
   map_add toF⟩,v⟩
 let mkEquiv (N:Type u) [gq N] [gr (gs R)ᵐᵒᵖ N] :=Classical.choose (o N)
 have E:∀(N:Type u) [gq N] [gr (gs R)ᵐᵒᵖ N] (n:N) j (m:M),
  mkEquiv N (gv (gs R) n (Finsupp.single j m)) = @gv R _ N _ (av B N) M _ _ (op (X ^ j:gs R)•n) m :=
  fun N _ _=>h9 (o N)
 let _:gr Rᵐᵒᵖ g:=av B g;let _:gr Rᵐᵒᵖ l:=av B l
 let I:g →ₗ[Rᵐᵒᵖ] l :=⟨⟨f,
   map_add f⟩,fun r n=>f.map_smul (B r) n⟩
 have J:Injective (az I (ii:M →ₗ[R] M)) :=(bk R M).1 Y g l I W
 have A:(mkEquiv l).toAddMonoidHom.comp
  (az f (ii:bh R M →ₗ[gs R] bh R M)) =
  (az I (ii:M →ₗ[R] M)).comp (mkEquiv g).toAddMonoidHom :=
  aq fun n u =>
   induction_linear u
    (by rw[aH,map_zero,map_zero])
    (fun x y H D=>by
     rw[aF,map_add,map_add];exact i1 (· + ·) H D)
    fun j m=>by
     have U:((mkEquiv l).toAddMonoidHom.comp (az f (ii:bh R M →ₗ[gs R] bh R M)))
      (gv (gs R) n (Finsupp.single j m)) =
      gv R (op (X ^ j:gs R)•f n) m:=by
      rw[comp_apply,aA,id_apply];exact E l (f n) j m
     have V:((az I (ii:M →ₗ[R] M)).comp (mkEquiv g).toAddMonoidHom)
      (gv (gs R) n (Finsupp.single j m)) =
      gv R (f (op (X ^ j:gs R)•n)) m:=by
      rw[comp_apply,coe_toAddMonoidHom,E g n j m,aA];rfl
     rw[U,V,f.map_smul]
 intro x y P;apply(mkEquiv g).injective;apply J
 have S:=hZ A x;have T:=hZ A y;simp only[comp_apply,coe_toAddMonoidHom] at S T;rw[←S,←T,P]
private def d9 (S : Type u) [Ring S] :
 ∀ n:ℕ,gG S (ULift.{u} (Fin (n+1))) ≃+* gG (gs S) (ULift.{u} (Fin n))
 | 0=>(bG S 0).trans <| (mapEquiv (bj S)).trans (bj (gs S)).symm
 | m+1=>(bG S (m+1)).trans <| (mapEquiv (d9 S m)).trans (bG (gs S) m).symm
private lemma cz :
 ∀(n:ℕ) (R M:Type u) [Ring R] [IsNoetherianRing R]
  [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M]
  [gB Rᵐᵒᵖ M],
  IsLeftCoherentRing (gG (gz R M) (ULift.{u} (Fin n)))
 | 0,R,M,_,_,_,_,_,_,_ =>(aX (bj (gz R M))).2 (bE R M)
 | n+1,R,M,_,_,_,_,_,_,_=>by
  have _:IsNoetherianRing (gs R):=c4 R;have _:gB (gs R)ᵐᵒᵖ (bh R M):=eP R M
  have ih:=cz n (gs R) (bh R M)
  let eMap:gG (gz (gs R) (bh R M)) (ULift.{u} (Fin n)) ≃+*gG (gs (gz R M)) (ULift.{u} (Fin n)) :=
   cJ (eE R M) (ULift.{u} (Fin n))
  exact(aX (d9 (gz R M) n)).2 ((aX eMap).1 ih)
private lemma aT (R M : Type u) [Ring R] [IsNoetherianRing R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] : gV (gz R M) :=
 ct fun n=>cz n R M
private lemma bc (R M : Type u) [Ring R]
 [IsNoetherianRing R] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] {g : ℕ} (hg : gD R g) :
 gJ (gz R M) :=
 aP (aT R M) (aE R M hg)
private structure bo (R M : Type u) : Type u where
 val:M
private instance gj (R M : Type u) [gq M] : gq (bo R M) where
 zero:=⟨0⟩
 add a b:=⟨a.1+b.1⟩
 neg a:=⟨-a.1⟩
 sub a b:=⟨a.1-b.1⟩
 nsmul n a:=⟨n•a.1⟩
 zsmul n a:=⟨n•a.1⟩
 add_assoc a b c:=i0 bo.mk (add_assoc a.1 b.1 c.1)
 zero_add a:=i0 bo.mk (zero_add a.1)
 add_zero a:=i0 bo.mk (add_zero a.1)
 neg_add_cancel a:=i0 bo.mk (neg_add_cancel a.1)
 add_comm a b:=i0 bo.mk (add_comm a.1 b.1)
 sub_eq_add_neg a b:=i0 bo.mk (sub_eq_add_neg a.1 b.1)
 nsmul_zero a:=i0 bo.mk (zero_nsmul a.1)
 nsmul_succ n a:=i0 bo.mk (succ_nsmul a.1 n)
 zsmul_zero' a:=i0 bo.mk (zero_zsmul a.1)
 zsmul_succ' n a:=i0 bo.mk (SubNegMonoid.zsmul_succ' n a.1)
 zsmul_neg' n a:=i0 bo.mk (SubNegMonoid.zsmul_neg' n a.1)
private instance gk (R M : Type u) [Ring R] [gq M] [gr Rᵐᵒᵖ M] :
 gr Rᵐᵒᵖ (bo R M) where
 smul r a:=⟨r•a.1⟩
 one_smul a:=i0 bo.mk (one_smul Rᵐᵒᵖ a.1)
 mul_smul r s a:=i0 bo.mk (mul_smul r s a.1)
 smul_zero r:=i0 bo.mk (smul_zero r)
 smul_add r a b:=i0 bo.mk (smul_add r a.1 b.1)
 add_smul r s a:=i0 bo.mk (add_smul r s a.1)
 zero_smul a:=i0 bo.mk (zero_smul Rᵐᵒᵖ a.1)
private def dl (R : Type u) [Ring R] : Rᵐᵒᵖᵐᵒᵖ ≃+* R where
 toFun r:=unop (unop r)
 invFun r:=op (op r)
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
private instance gl (R M : Type u) [Ring R] [gq M] [gr R M] :
 gr Rᵐᵒᵖᵐᵒᵖ (bo R M) where
 smul r a:=⟨dl R r•a.1⟩
 one_smul a:=i0 bo.mk (one_smul R a.1)
 mul_smul r s a:=i0 bo.mk (mul_smul (dl R r) (dl R s) a.1)
 smul_zero r:=i0 bo.mk (smul_zero (dl R r))
 smul_add r a b:=i0 bo.mk (smul_add (dl R r) a.1 b.1)
 add_smul r s a:=i0 bo.mk (add_smul (dl R r) (dl R s) a.1)
 zero_smul a:=i0 bo.mk (zero_smul R a.1)
private instance gm (R M : Type u) [Ring R] [gq M] [gr R M]
 [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] :
 gw Rᵐᵒᵖ Rᵐᵒᵖᵐᵒᵖ (bo R M) :=
 ⟨fun r s a=>i0 bo.mk (smul_comm (dl R s) r a.1).symm⟩
private def fA :
 (gz ad ae)ᵐᵒᵖ ≃+* gz adᵐᵒᵖ (bo ad ae):=by
 let invOp:gz ad ae →+* (gz adᵐᵒᵖ (bo ad ae))ᵐᵒᵖ :=bI
   ⟨⟨⟨fun r=>op (gu adᵐᵒᵖ (bo ad ae) (op r)),
    by change op (gu _ _ 1)=1;rw[map_one];rfl⟩,
    fun a b=>by
     change op (gu _ _ (op b*op a))=_;rw[map_mul];rfl⟩,
    by change op (gu _ _ 0)=0;rw[map_zero];rfl,
    fun a b=>by
     change op (gu _ _ (op a+op b))=_;rw[map_add];rfl⟩
   ⟨⟨fun m=>op (gx adᵐᵒᵖ (bo ad ae) ⟨m⟩),
    by change op (gx _ _ 0)=0;rw[map_zero];rfl⟩,
    fun a b=>by
     change op (gx _ _ (bo.mk a+bo.mk b))=_;rw[map_add];rfl⟩
   (fun r m=>by
    apply i2
    change gx adᵐᵒᵖ (bo ad ae) (op (op r)•⟨m⟩)=_;rw[aS];rfl)
   (fun r m=>by
    apply i2
    change gx adᵐᵒᵖ (bo ad ae) (op r•⟨m⟩)=_;rw[b3];rfl)
 let c:(gz ad ae)ᵐᵒᵖ →+* gz adᵐᵒᵖ (bo ad ae) :=⟨⟨⟨fun z=>unop (invOp (unop z)),
   i0 unop (map_one invOp)⟩,fun a b=>i0 unop (invOp.map_mul b.unop a.unop)⟩,
   i0 unop (map_zero invOp),
   fun a b=>i0 unop (invOp.map_add a.unop b.unop)⟩
 let fromF:gz adᵐᵒᵖ (bo ad ae) →+* (gz ad ae)ᵐᵒᵖ :=bI
   ⟨⟨⟨fun r=>op (gu ad ae r.unop),
    by change op (gu ad ae 1)=1;rw[map_one];rfl⟩,
    fun a b=>by
     change op (gu ad ae (b.unop*a.unop))=_;rw[map_mul];rfl⟩,
    by change op (gu ad ae 0)=0;rw[map_zero];rfl,
    fun a b=>by
     change op (gu ad ae (a.unop+b.unop))=_;rw[map_add];rfl⟩
   ⟨⟨fun m=>op (gx ad ae m.1),
    by change op (gx ad ae 0)=0;rw[map_zero];rfl⟩,
    fun a b=>by
     change op (gx ad ae (a.1+b.1))=_;rw[map_add];rfl⟩
   (fun r m=>by
    apply i2
    change gx ad ae (op r.unop•m.1)=_;rw[aS];rfl)
   (fun r m=>by
    apply i2
    change gx ad ae (dl ad (op r)•m.1)=_;rw[b3];rfl)
 let d:gz ad ae →+* gz ad ae :=⟨⟨⟨fun w=>(fromF (c (op w))).unop,i0 unop (map_one (fromF.comp c))⟩,
   fun a b =>
    i0 unop ((fromF.comp c).map_mul (.op b) (.op a))⟩,
   i0 unop (map_zero (fromF.comp c)),
   fun a b =>
    i0 unop ((fromF.comp c).map_add (.op a) (.op b))⟩
 have e:d=RingHom.id _ :=bL
   (ib fun r=>by simp[d,c,fromF,invOp,aD])
   (ia fun m=>by simp[d,c,fromF,invOp,aL])
 refine ofRingHom c fromF
  (bL (ib fun r=>by simp[c,fromF,invOp,aD]) (ia fun m=>by simp[c,fromF,invOp,aL]))
  (ib fun z=>i2 (hZ e z.unop))
private lemma d5 (R M : Type u) [Ring R]
 [IsNoetherianRing Rᵐᵒᵖ] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [gB R M] :
 gL (gz R M):=by
 let _:gr R (bo R M):=av (dl R).symm.toRingHom (bo R M)
 have _:gB Rᵐᵒᵖᵐᵒᵖ (bo R M) :=cl (dl R).symm (bo R M)
   (Projective.of_equiv ({
     toFun:=bo.mk,invFun:=bo.val,map_add':=fun _ _=>rfl,
     map_smul':=fun _ _=>rfl,left_inv:=fun _=>rfl,
     right_inv:=fun _=>rfl}:M ≃ₗ[R] bo R M))
 exact(c3 (fA R M)).2 (aT Rᵐᵒᵖ (bo R M))
private lemma c5 (R M : Type u) [gS R] [gq M] [gr R M] :
 IsLeftFlatMod R M↔Flat R M:=by
 rw[bk,Flat.iff_rTensor_preserves_injective_linearMap]
 have o (N:Type u) [gq N] [gr R N] :
  ∃ e : @BimodTensor R _ N _ (av (b7 R).symm.toRingHom N) M _ _ ≃+gU R N M,(∀(n:N) (m:M),
    e (@gv R _ N _ (av (b7 R).symm.toRingHom N) M _ _ n m) =n ⊗ₜ[R] m) ∧
   (∀(n:N) (m:M),e.symm (n ⊗ₜ[R] m) = @gv R _ N _ (av (b7 R).symm.toRingHom N) M _ _ n m):=by
  let _:gr Rᵐᵒᵖ N:=av (b7 R).symm.toRingHom N
  let p:BimodTensor R N M →+ gU R N M :=cp R
    {
     toFun:=fun n=>(TensorProduct.mk R N M n).toAddMonoidHom,
     map_zero':=ia fun m=>by rw[toAddMonoidHom_coe,map_zero,LinearMap.zero_apply];rfl,
     map_add':=fun a b=>ia fun m=>add_tmul a b m}
    (fun r n m=>smul_tmul r n m)
  have _:gw R Rᵐᵒᵖ N :=⟨fun(s:R) (t:Rᵐᵒᵖ) (n:N)=>by
    change s•(t.unop•n)=t.unop•(s•n);exact smul_comm s t.unop n⟩
  let _:gr R (BimodTensor R N M):=bz R R N M
  let i:N →ₗ[R] M →ₗ[R] BimodTensor R N M :=⟨⟨fun n =>
    ⟨⟨fun m=>gv R n m,aF R n⟩,fun r m=>(bu R r n m).symm⟩,
    fun a b=>LinearMap.ext fun m=>aK R a b m⟩,fun r n=>LinearMap.ext fun _=>rfl⟩
  let invF:gU R N M →+ BimodTensor R N M :=(TensorProduct.lift i).toAddMonoidHom
  exact⟨⟨⟨p,invF,fun z=>hZ (aq (g₁:=invF.comp p) (g₂:=AddMonoidHom.id _) fun n m=>by
     change invF (p (gv R n m))=gv R n m;have B:p (gv R n m)=n ⊗ₜ[R] m:=b0 R _ _ n m
     rw[B];exact TensorProduct.lift.tmul (f':=i) n m) z,
   fun z=>by
    induction z using TensorProduct.induction_on
    · rw[map_zero,map_zero]
    · next n m=>exact(congrArg p (TensorProduct.lift.tmul (f':=i) n m)).trans (b0 R _ _ n m)
    · next x y G E=>rw[map_add,map_add,G,E]⟩,
   map_add p⟩,fun n m=>show p (gv R n m)=n ⊗ₜ[R] m from b0 R _ _ n m,
   fun n m=>TensorProduct.lift.tmul (f':=i) n m⟩
 let c (N:Type u) [gq N] [gr R N]:=Classical.choose (o N)
 have l:∀(N:Type u) [gq N] [gr R N] (n:N) (m:M),
  c N (@gv R _ N _ (av (b7 R).symm.toRingHom N) M _ _ n m) =n ⊗ₜ[R] m:=fun N _ _=>(h9 (o N)).1
 have k:∀(N:Type u) [gq N] [gr R N] (n:N) (m:M),(c N).symm (n ⊗ₜ[R] m) =
   @gv R _ N _ (av (b7 R).symm.toRingHom N) M _ _ n m :=
  fun N _ _=>(h9 (o N)).2
 constructor
 · intro h g d _ _ _ _ f A;let _:gr Rᵐᵒᵖ g:=av (b7 R).symm.toRingHom g
   let _:gr Rᵐᵒᵖ d:=av (b7 R).symm.toRingHom d
   let w:g →ₗ[Rᵐᵒᵖ] d :=⟨⟨f,
    map_add f⟩,fun r n=>f.map_smul r.unop n⟩
   have q:=h g d w A
   have j:∀ z,c d (az w (ii:M →ₗ[R] M) ((c g).symm z)) =
    rTensor M f z:=fun z =>
    by induction z using TensorProduct.induction_on with
     | zero=>rw[map_zero,map_zero,map_zero,map_zero]
     | tmul n m=>rw[k,aA,id_apply,rTensor_tmul];exact l d (f n) m
     | add a b F H=>rw[map_add,map_add,map_add,map_add,F,H]
   intro x y hxy;apply(c g).symm.injective;apply q;apply(c d).injective
   rw[j x,j y,hxy]
 · intro h g d _ _ _ _ f A;let _:gr R g:=av (b7 R).toRingHom g;let _:gr R d:=av (b7 R).toRingHom d
   let D:g →ₗ[R] d :=⟨⟨f,
    map_add f⟩,fun r n=>f.map_smul (.op r) n⟩
   have q:=h D A;intro x y hxy
   have j:(c d).symm.toAddMonoidHom.comp
    ((rTensor M D).toAddMonoidHom.comp (c g).toAddMonoidHom) =
    az f (ii:M →ₗ[R] M) :=
    aq fun n m=>by
     change(c d).symm (rTensor M D (c g (gv R n m))) =gv R (f n) m;rw[l,rTensor_tmul,k];rfl
   apply(c g).injective;apply q;apply(c d).symm.injective
   exact(hZ j x).trans (hxy.trans (hZ j y).symm)
private lemma eF
 {A B e : Type u} [gq A] [gr a0ᵐᵒᵖ A] [gq B] [gr a0ᵐᵒᵖ B] [gq e] [gr a0ᵐᵒᵖ e]
 (M : Type u) [gq M] [gr a0 M] (i : A →ₗ[a0ᵐᵒᵖ] B) (p : B →ₗ[a0ᵐᵒᵖ] e)
 (g : Surjective p) (o : range i = ker p) :
 (az i (ii:M →ₗ[a0] M)).range = (az p (ii:M →ₗ[a0] M)).ker:=by
 let iM:=az i (ii:M →ₗ[a0] M);let pM:=az p (ii:M →ₗ[a0] M);refine le_antisymm ?_ ?_
 · rintro _ ⟨u,rfl⟩
   refine hZ (aq (g₁:=pM.comp iM) (g₂:=0) fun a m=>?_) u
   have q:p (i a)=0:=LinearMap.mem_ker.1 (o▸⟨a,rfl⟩);simp[iM,pM,aA,q,aO]
 · let Q:=BimodTensor a0 B M ⧸ iM.range
   have l:∀(d f:B) (m:M),p d=p f ->
    (QuotientAddGroup.mk (gv a0 d m):Q)=QuotientAddGroup.mk (gv a0 f m):=by
    intro d f m h;apply QuotientAddGroup.eq.2
    rcases(show f-d∈range i by
     rw[o,LinearMap.mem_ker,map_sub,h,sub_self]) with⟨a,w⟩
    exact⟨gv a0 a m,by
     simp[iM,aA,w,aK,sub_eq_neg_add,eJ]⟩
   let ψ:BimodTensor a0 e M →+ Q :=cp a0
     {
      toFun:=fun c =>
       {
        toFun:=fun m=>QuotientAddGroup.mk (gv a0 (Classical.choose (g c)) m),
        map_zero':=by rw[aH];rfl,
        map_add':=fun t s=>by rw[aF,mk_add]},
      map_zero':=ia fun m =>(l _ 0 m (by rw[h9 (g 0),map_zero])).trans (by rw[aO];rfl),
      map_add':=fun j k=>ia fun m =>
       (l _ (Classical.choose (g j)+Classical.choose (g k)) m (by rw[h9 (g (j+k)),map_add,
         h9 (g j),h9 (g k)])).trans
        (by rw[aK];rfl)}
     (fun r c m=>(l _ (op r•Classical.choose (g c)) m (by rw[map_smul,h9 (g c),
       h9 (g (op r•c))])).trans
      (i0 QuotientAddGroup.mk (bu a0 r _ m)))
   have n:ψ.comp pM=mk' iM.range :=aq fun b m =>l _ b m (h9 (g (p b)));intro x y
   exact(eq_zero_iff x).1
    (by
     have v:ψ (pM x)=(QuotientAddGroup.mk x:Q):=hZ n x;have q:pM x=0:=y;rw[←v,q,map_zero])
private lemma e4 (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M]
 (hM : IsLeftFlatMod R M) : ∀ n:ℕ,IsLeftFlatMod R (am R M n)
 | 0=>ft R
 | n+1=>by
  have h:=eQ R M (am R M n) hM (e4 R M hM n)
  let _:gr R (BimodTensor R M (am R M n)) :=bz R R M (am R M n);rw[bk] at h ⊢
  intro a b _ _ _ _ f hf x y hxy
  let rawL:am R M (n+1) →ₗ[R] BimodTensor R M (am R M n) :=⟨⟨b6.raw,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  let mkL:BimodTensor R M (am R M n) →ₗ[R] am R M (n+1) :=⟨⟨b6.mk,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  let iso (N:Type u) [gq N] [gr Rᵐᵒᵖ N] :
   BimodTensor R N (am R M (n+1)) ≃+
    BimodTensor R N (BimodTensor R M (am R M n)) :=
   ⟨⟨az ii rawL,az ii mkL,fun z=>hZ (aq (g₁:=(az ii mkL).comp (az ii rawL)) (g₂:=AddMonoidHom.id _)
      fun _ _=>by simp[aA,rawL,mkL]) z,
    fun z=>hZ
     (aq (g₁:=(az ii rawL).comp (az ii mkL)) (g₂:=AddMonoidHom.id _)
      fun _ _=>by simp[aA,rawL,mkL]) z⟩,
    map_add _⟩
  apply(iso a).injective;apply h a b f hf
  have hc:(iso b).toAddMonoidHom.comp (az f ii) =(az f ii).comp (iso a).toAddMonoidHom :=
   aq fun _ _=>by simp[iso,aA]
  have h1:=hZ hc x;have h2:=hZ hc y;simp only[comp_apply,coe_toAddMonoidHom] at h1 h2
  rw[←h1,←h2,hxy]
private lemma fv (R N M : Type u) [Ring R]
 [gq N] [gr Rᵐᵒᵖ N] [ip Rᵐᵒᵖ N] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M]
 [ip Rᵐᵒᵖ M] : ip Rᵐᵒᵖ (b6 R N M):=by
 classical
 rcases Module.Finite.fg_top (R:=Rᵐᵒᵖ) (M:=N) with⟨sN,q⟩
 rcases Module.Finite.fg_top (R:=Rᵐᵒᵖ) (M:=M) with⟨sM,o⟩
 let G:gI (b6 R N M):=sN.biUnion fun a=>sM.image fun b=>ap R a b
 refine Module.Finite.of_fg_top ⟨G,eq_top_iff.2 fun z _=>?_⟩
 let sub:=span Rᵐᵒᵖ (G:Set (b6 R N M))
 have c:∀(a:N) (b:M),ap R a b∈sub:=by
  intro a b;have t:a∈span Rᵐᵒᵖ (sN:Set N):=q▸mem_top
  rcases Submodule.mem_span_finset.1 t with⟨l,_,rfl⟩
  have i:ap R (∑ x∈sN,l x•x) b=∑ x∈sN,ap R x ((l x).unop•b):=by
   refine induction_on sN (by simp[aZ]) fun x s n g=>?_
   rw[iu n,iu n,b4,g];exact i0 (· + _) (bW R (l x).unop x b)
  rw[i];refine Submodule.sum_mem sub fun x n=>?_
  have v:(l x).unop•b∈span Rᵐᵒᵖ (sM:Set M):=o▸mem_top
  rcases Submodule.mem_span_finset.1 v with⟨r,_,p⟩
  rw[←p]
  have d:ap R x (∑ y∈sM,r y•y)=∑ y∈sM,r y•ap R x y:=by
   refine induction_on sM (by simp[aR]) fun y s m g=>?_
   rw[iu m,iu m,aY,g,cE]
  rw[d];exact Submodule.sum_mem sub fun y m=>Submodule.smul_mem sub _
   (io (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x,n,mem_image_of_mem _ m⟩)))
 rcases z with⟨z⟩
 rcases bT z with⟨k,a,b,rfl⟩
 have:∀(e:ℕ) (h:Fin e->N) (f:Fin e->M),(⟨∑ j:Fin e,gv R (h j) (f j)⟩:b6 R N M) =
   ∑ j:Fin e,ap R (h j) (f j):=by
  intro e;induction e with
  | zero=>intro _ _;rfl
  | succ e g =>
   intro h f;rw[Fin.sum_univ_succ,Fin.sum_univ_succ]
   exact i0 (ap R (h 0) (f 0) + ·) (g (fun j=>h j.succ) (fun j=>f j.succ))
 rw[this k a b];exact Submodule.sum_mem sub fun j _=>c (a j) (b j)
private lemma eb (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] [ip Rᵐᵒᵖ M] : ∀ n:ℕ,ip Rᵐᵒᵖ (am R M n)
 | 0=>Module.Finite.of_surjective
  (⟨⟨unop,fun _ _=>rfl⟩,fun _ _=>rfl⟩:Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R) MulOpposite.unop_surjective
 | n+1=>by have _:=eb R M n;exact fv R M (am R M n)
private def dW (R M : Type u) [Ring R]
 [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M] (k : ℕ) :
 ∀ d:ℕ,{ e:BimodTensor R (am R M d) (am R M k) ≃+ am R M (k+d) // (∀(r:R) z,e (aI R R r z)=r•e z) ∧
   ∀(x:am R M d) (w:am R M k),ay R M d x*ay R M k w=ay R M (k+d) (e (gv R x w))}
 | 0 =>
  ⟨dV R (am R M k),⟨fun r z=>hZ (aq (g₁:=(dV R (am R M k)).toAddMonoidHom.comp (aI R R r))
    (g₂:=(⟨⟨fun x:am R M k=>r•x,smul_zero r⟩,smul_add r⟩ : am R M k →+ am R M k).comp
      (dV R (am R M k)).toAddMonoidHom)
    fun(s:R) w=>by
     have hu:∀(a:R) (v:am R M k),dV R (am R M k) (gv R a v)=a•v:=fun _ _ =>
      b0 R _ (fun r a v=>mul_smul a r v) _ _
     have hl:aI R R r (gv R s w)=gv R (r*s) w :=aA _ ii s w
     rw[comp_apply,comp_apply,coe_toAddMonoidHom,hl,hu,hu];exact mul_smul r s w) z,
    fun(r:R) w=>by
     have hu:dV R (am R M k) (gv R r w)=r•w :=b0 R _ (fun s a v=>mul_smul a s v) r w
     change aV R M (ay R M 0 r) (ay R M k w)=ay R M k _
     rw[hu];exact(cP r (ay R M k w)).trans (b9 r k w)⟩⟩
 | d+1=>by
  rcases dW R M k d with⟨ih,hihL,hihM⟩
  let _:gr Rᵐᵒᵖ (BimodTensor R M (am R M d)) :=bC R R M (am R M d)
  let _:gr R (BimodTensor R (am R M d) (am R M k)) :=bz R R (am R M d) (am R M k)
  let rawR:am R M (d+1) →ₗ[Rᵐᵒᵖ] BimodTensor R M (am R M d) :=⟨⟨b6.raw,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  let mkR:BimodTensor R M (am R M d) →ₗ[Rᵐᵒᵖ] am R M (d+1) :=⟨⟨b6.mk,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  let eRaw:BimodTensor R (am R M (d+1)) (am R M k) ≃+
   BimodTensor R (BimodTensor R M (am R M d)) (am R M k) :=
   ⟨⟨az rawR ii,az mkR ii,fun z=>hZ (aq (g₁:=(az mkR ii).comp (az rawR ii)) (g₂:=AddMonoidHom.id _)
      fun _ _=>by simp[aA,rawR,mkR]) z,
    fun z=>hZ
     (aq (g₁:=(az rawR ii).comp (az mkR ii)) (g₂:=AddMonoidHom.id _)
      fun _ _=>by simp[aA,rawR,mkR]) z⟩,
    map_add _⟩
  let ihLin:BimodTensor R (am R M d) (am R M k) →ₗ[R] am R M (k+d) :=⟨⟨ih,map_add ih⟩,hihL⟩
  let ihSymm:am R M (k+d) →ₗ[R]
   BimodTensor R (am R M d) (am R M k) :=
   {
    toFun:=ih.symm,map_add':=map_add ih.symm,
    map_smul':=fun r y=>ih.injective
     (by
      have c:ih (r•ih.symm y)=r•ih (ih.symm y):=hihL r (ih.symm y)
      change ih (ih.symm (r•y))=ih (r•ih.symm y);rw[ih.apply_symm_apply,c,ih.apply_symm_apply])}
  let eStep:BimodTensor R M (BimodTensor R (am R M d) (am R M k)) ≃+am R M (k+d+1) :=
   ⟨⟨fun z=>⟨az ii ihLin z⟩,fun z=>az ii ihSymm z.raw,fun z=>hZ (aq (g₁:=(az ii ihSymm).comp
      (az ii ihLin)) (g₂:=AddMonoidHom.id _)
      fun _ _=>by simp[aA,ihLin,ihSymm]) z,
    fun z=>by
     rcases z with⟨z⟩;apply i0 b6.mk
     exact hZ
      (aq (g₁:=(az ii ihLin).comp (az ii ihSymm)) (g₂:=AddMonoidHom.id _)
       fun _ _=>by simp[aA,ihLin,ihSymm]) z⟩,
    fun a b=>i0 b6.mk (map_add _ a b)⟩
  let e:=eRaw.trans ((cD R R M (am R M d) (am R M k)).trans eStep)
  have hetmul:∀(m:M) (x:am R M d) (w:am R M k),e (gv R (ap R m x) w)=ap R m (ih (gv R x w)) :=
   fun m x w=>by
    have h1:eRaw (gv R (ap R m x) w)=gv R (gv R m x) w :=aA rawR ii (ap R m x) w
    have h2:cD R R M (am R M d) (am R M k)
     (gv R (gv R m x) w)=gv R m (gv R x w):=by
     simp only[cD];rfl
    change eStep (cD R R M _ _ (eRaw (gv R (ap R m x) w)))=_;rw[h1,h2]
    exact i0 b6.mk (aA ii ihLin m (gv R x w))
  refine⟨e,⟨fun r z=>hZ (aq (g₁:=e.toAddMonoidHom.comp (aI R R r))
   (g₂:=(⟨⟨fun x:am R M (k+d+1)=>r•x,smul_zero r⟩,smul_add r⟩ :
    am R M (k+d+1) →+ am R M (k+d+1)).comp e.toAddMonoidHom)
   fun u w=>hZ (aB (R:=R) (N:=M) (M:=am R M d) (g₁:={
     toFun:=fun v=>e (gv R (r•v) w),
     map_zero':=by rw[smul_zero,aO,map_zero],
     map_add':=fun a b=>by rw[smul_add,aK,map_add]})
    (g₂:={
     toFun:=fun v=>r•e (gv R v w),
     map_zero':=by rw[aO,map_zero,smul_zero],
     map_add':=fun a b=>by rw[aK,map_add,smul_add]})
    fun m x=>by
     change e (gv R (r•ap R m x) w)=r•e (gv R (ap R m x) w);rw[bU,hetmul,hetmul,bU]) u) z,
   fun u w=>hZ (aB (R:=R) (N:=M) (M:=am R M d) (g₁:={
     toFun:=fun v=>ay R M (d+1) v*ay R M k w,
     map_zero':=by rw[map_zero,zero_mul],
     map_add':=fun a b=>by rw[map_add,add_mul]})
    (g₂:={
     toFun:=fun v=>ay R M (k+d+1) (e (gv R v w)),
     map_zero':=by rw[aO,map_zero,map_zero],
     map_add':=fun a b=>by rw[aK,map_add,map_add]})
    fun m x=>by
     change aV R M (ay R M (d+1) (b5 R M m x)) (ay R M k w) =ay R M (k+d+1) (e (gv R (ap R m x) w))
     rw[cv,show aV R M (ay R M d x) (ay R M k w) =
      ay R M d x*ay R M k w from rfl,hihM,bp,hetmul]) u⟩⟩
private lemma fj
 {d k : ℕ} {y : al a0 a1} (g : be d y) (w : am a0 a1 k) :
 be (k+d) (y*ay a0 a1 k w) ∧ aw (k+d) (y*ay a0 a1 k w) =(dW a0 a1 k d).1 (gv a0 (aw d y) w):=by
 have a:y=∑ j∈iq (d+1),ay a0 a1 j (aw j y):=by
  apply fh;intro n;rw[map_sum];by_cases f:n≤d
  · rw[sum_eq_single n (fun j _ c=>aC c _)
     (fun h=>False.elim (h (Finset.mem_range.2 (lt_succ_of_le f)))),
     aJ]
  · rw[g n (by
    omega)];symm
    exact sum_eq_zero fun j c =>aC (by have:=Finset.mem_range.1 c;omega) _
 have b:y*ay a0 a1 k w = ∑ j∈iq (d+1),ay a0 a1 (k+j) ((dW a0 a1 k j).1 (gv a0 (aw j y) w)):=by
  conv_lhs=>rw[a]
  rw[sum_mul];exact sum_congr rfl fun j _=>(dW a0 a1 k j).2.2 _ _
 refine⟨fun n f=>?_,?_⟩
 · rw[b,map_sum];exact sum_eq_zero fun j c =>aC (by have:=Finset.mem_range.1 c;omega) _
 · rw[b,map_sum,sum_eq_single d (fun j _ e=>aC (fun h=>e (Nat.add_left_cancel h)) _)
    (fun h=>False.elim (h (Finset.mem_range.2 (lt_succ_self d)))),
    aJ]
private lemma fl
 {d k : ℕ} {y z : al a0 a1} (e : be d y) (f : be k z) :
 be (k+d) (y*z):=by
 have b:z=∑ j∈iq (k+1),ay a0 a1 j (aw j z):=by
  apply fh;intro n;rw[map_sum];by_cases c:n≤k
  · rw[sum_eq_single n (fun j _ a=>aC a _)
     (fun h=>False.elim (h (Finset.mem_range.2 (lt_succ_of_le c)))),aJ]
  · rw[f n (by
    omega)];symm
    exact sum_eq_zero fun j a =>aC (by have:=Finset.mem_range.1 a;omega) _
 rw[b,mul_sum]
 refine fun n c=>by
  rw[map_sum];exact sum_eq_zero fun j a =>(fj e (aw j z)).1 n (by have:=Finset.mem_range.1 a;omega)
private lemma bB (R M : Type u) [Ring R]
 [IsNoetherianRing Rᵐᵒᵖ] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] [ip Rᵐᵒᵖ M] (kJ : IsLeftFlatMod R M) :
 IsRightCoherentRing (gz R M):=by
 classical
 rw[c6 (bX R M)];intro I hI;let T:=al R M;let opφ:Rᵐᵒᵖ →+* Tᵐᵒᵖ:=bY.opRingEquiv' (R:=R) (M:=M)
 let _:gr Rᵐᵒᵖ T:=av opφ T;have ka:∀(r:Rᵐᵒᵖ) (z:T),r•z=z*ao R M r.unop:=fun _ _=>rfl
 let A (d:ℕ):gM Rᵐᵒᵖ T :={
   carrier:={z | be d z},
   zero_mem':=e7 d,
   add_mem':=es,
   smul_mem':=fun r z hz=>by
    rw[ka];have w9:be 0 (ao R M r.unop):=fun n hn=>aC (by omega) _
    have hm:=fl hz w9;rwa[zero_add] at hm}
 have Z (n:ℕ):∃ π:T →ₗ[Rᵐᵒᵖ] am R M n,∀ z,π z=aw n z :=⟨{
   toFun:=aw n,
   map_add':=map_add (aw n),
   map_smul':=fun r z=>bd
    (motive:=fun w=>aw n (r•w)=r•aw n w) z
    (by rw[smul_zero,map_zero,smul_zero])
    (fun j x=>by
     rw[ka,dj];by_cases hj:j=n
     · subst hj;rw[aJ,aJ]
     · rw[aC hj,aC hj,smul_zero])
    (fun a b ha hb=>by rw[smul_add,map_add,map_add,smul_add,ha,hb])},
   fun _=>rfl⟩
 let O (n:ℕ):T →ₗ[Rᵐᵒᵖ] am R M n:=Classical.choose (Z n);have Q (n:ℕ) (z:T):O n z=aw n z:=h9 (Z n) z
 have ki:∀ d:ℕ,ip Rᵐᵒᵖ (A d):=by
  intro d
  let e:A d ≃ₗ[Rᵐᵒᵖ] ∀ j:Fin (d+1),am R M j.1 :={
    toFun:=fun z j=>O j.1 z.1,
    invFun:=fun f=>⟨∑ j:Fin (d+1),ay R M j.1 (f j),fun n hn=>by
     rw[map_sum];exact sum_eq_zero fun j _=>aC (by omega) _⟩,
    map_add':=fun a b=>funext fun j=>map_add (O j.1) a.1 b.1,
    map_smul':=fun r a=>funext fun j=>(O j.1).map_smul r a.1,
    left_inv:=fun⟨z,hz⟩=>i3 <| fh fun n=>by
     rw[map_sum];by_cases hn:n≤d
     · rw[sum_eq_single ⟨n,lt_succ_of_le hn⟩ (fun j _ hj=>aC (fun h=>hj (Fin.ext h)) _)
        (fun h=>False.elim (h (mem_univ _))),aJ]
       exact Q n z
     · rw[hz n (by
       omega)]
       exact sum_eq_zero fun j _=>aC (by omega) _,
    right_inv:=fun f=>funext fun j=>by
     simp only[Q,map_sum]
     rw[sum_eq_single j (fun j' _ wo=>aC (fun h=>wo (Fin.ext h)) _)
      (fun h=>False.elim (h (mem_univ _))),aJ]}
  have _:∀ j:Fin (d+1),ip Rᵐᵒᵖ (am R M j.1) :=fun j=>eb R M j.1;exact Module.Finite.equiv e.symm
 have o:∀{ι:Type} {kk:Type u} [gq kk] (S:gI ι) (g:ι->kkᵐᵒᵖ),(∑ i∈S,g i).unop=∑ i∈S,(g i).unop:=by
  intro ι kk _ S g;exact map_sum MulOpposite.opAddEquiv.symm g S
 rcases hI with⟨sI,kU⟩
 let kc:Tᵐᵒᵖ->ℕ:=fun x=>Classical.choose (cF x.unop);let D:ℕ:=sI.sup kc
 let Id (d:ℕ):gM Rᵐᵒᵖ T :={
   carrier:={z | be d z∧op z∈I},
   zero_mem':=⟨e7 d,I.zero_mem⟩,
   add_mem':=fun ha hb=>⟨es ha.1 hb.1,I.add_mem ha.2 hb.2⟩,
   smul_mem':=fun r z hz =>
    ⟨let we:z∈A d:=hz.1;(A d).smul_mem r we,I.smul_mem (op (ao R M r.unop)) hz.2⟩}
 have V:∀{ι:Type} (d:ℕ) (S:gI ι) (g:ι->Id d),(∑ i∈S,g i).1=∑ i∈S,(g i).1:=by
  intro ι d S g;exact map_sum (Id d).subtype g S
 have kj:∀ d:ℕ,(Id d).FG:=fun d=>by
  have _:ip Rᵐᵒᵖ (A d):=ki d
  have _:IsNoetherian Rᵐᵒᵖ (A d):=isNoetherian_of_isNoetherianRing_of_finite _ _
  let sub:gM Rᵐᵒᵖ (A d):=(Id d).comap (A d).subtype;have hfg:sub.FG:=IsNoetherian.noetherian sub
  have kT:sub.map (A d).subtype=Id d:=by
   ext z;simp only[sub,mem_map,Submodule.mem_comap,subtype_apply]
   exact⟨fun⟨_,hz,he⟩=>he▸hz,fun hz=>⟨⟨z,hz.1⟩,hz,rfl⟩⟩
  exact kT▸hfg.map _
 rcases kj (D+1) with⟨sA,w1⟩
 rcases kj D with⟨sB,w6⟩
 rcases Module.Finite.fg_top (R:=Rᵐᵒᵖ) (M:=M) with⟨sM,wa⟩
 let p:=sA.card;let F:=sB.card;let s:=sM.card;let eA:=sA.equivFin.symm;let eB:=sB.equivFin.symm
 let eM:=sM.equivFin.symm;let a:Fin p->Id (D+1):=fun i=>⟨(eA i).1,w1▸io (eA i).2⟩
 let b:Fin F->Id D:=fun j=>⟨(eB j).1,w6▸io (eB j).2⟩;let Y:Fin s->M:=fun l=>(eM l).1
 let α:(Fin p->Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Id (D+1) :=⟨⟨fun u=>∑ i,u i•a i,fun u v=>by simp[add_smul,iv]⟩,
   fun r u=>by simp[Finset.smul_sum,mul_smul]⟩
 have k4:Surjective α:=fun⟨z,hz⟩=>by
  rw[←w1] at hz;rcases Submodule.mem_span_finset.1 hz with⟨c,_,hc⟩
  refine⟨fun i=>c (eA i).1,i3 ?_⟩
  change(∑ i:Fin p,c (eA i).1•a i).1=z;rw[V,←hc]
  exact(Fintype.sum_equiv eA (fun i=>c (eA i).1•(eA i).1)
   (fun x:sA=>c x.1•x.1) (fun _=>rfl)).trans (sum_coe_sort sA fun x=>c x•x)
 have ko:(ker α).FG:=IsNoetherian.noetherian _;rcases ko with⟨sK,kC⟩
 let W:=sK.card;let eK:=sK.equivFin.symm;let κ:Fin W->(Fin p->Rᵐᵒᵖ):=fun c=>(eK c).1
 have w3:∀ c,α (κ c)=0:=fun c=>LinearMap.mem_ker.1 (kC▸io (eK c).2)
 let k2:Id D →ₗ[Rᵐᵒᵖ] Id (D+1) :=⟨⟨fun y=>⟨y.1,dN (le_succ D) y.2.1,y.2.2⟩,fun _ _=>rfl⟩,
   fun _ _=>rfl⟩
 have kK:∀ j l,((b j).1*ar R M (Y l))∈Id (D+1):=fun j l =>
  ⟨by
   have h1:be 1 (ar R M (Y l)):=fun n hn=>aC (by omega) _
   simpa[Nat.add_comm] using fl (b j).2.1 h1,
   I.smul_mem (op (ar R M (Y l))) (b j).2.2⟩
 let uB:Fin F->Fin p->Rᵐᵒᵖ:=fun j=>Classical.choose (k4 (k2 (b j)))
 let k6:Fin F->Fin s->Fin p->Rᵐᵒᵖ :=fun j l=>Classical.choose (k4 ⟨_,kK j l⟩)
 have E:∀ u:Fin p->Rᵐᵒᵖ,(α u).1=∑ i,(a i).1*ao R M (u i).unop :=
  fun u=>V (D+1) Finset.univ fun i=>u i•a i
 let Φ:(Fin p->Tᵐᵒᵖ) →ₗ[Tᵐᵒᵖ] I :=⟨⟨fun f=>⟨∑ i,f i•op (a i).1,
   Submodule.sum_mem I fun i _=>I.smul_mem (f i) (a i).2.2⟩,
   fun f g=>i3 (by
    change ∑ i:Fin p,(f i+g i)•_ = ∑ i:Fin p,f i•_+∑ i:Fin p,g i•_;simp only[add_smul,iv])⟩,
   fun t f=>i3 (by
    change ∑ i:Fin p,(t*f i)•_ = t•∑ i:Fin p,f i•_;simp only[Finset.smul_sum,mul_smul])⟩
 have G:∀ f:Fin p->Tᵐᵒᵖ,(Φ f).1.unop=∑ i,(a i).1*(f i).unop:=fun f =>
  o Finset.univ fun i=>f i•op (a i).1
 have kh:Surjective Φ:=fun⟨x,hx⟩=>by
  rw[←kU] at hx;rcases Submodule.mem_span_finset.1 hx with⟨c,_,hc⟩
  have ky:∀ y∈sI,∃ f:Fin p->Tᵐᵒᵖ,(Φ f).1=y:=fun y hy=>by
   have wc:y.unop∈Id (D+1) :=⟨dN (le_trans (le_sup (f:=kc) hy) (le_succ D)) (h9 (cF y.unop)),
     kU▸io hy⟩
   rcases k4 ⟨y.unop,wc⟩ with⟨u,hu⟩
   refine⟨fun i=>op (ao R M (u i).unop),i2 ?_⟩
   rw[G];exact(E u).symm.trans (i0 Subtype.val hu)
  let fY:Tᵐᵒᵖ->Fin p->Tᵐᵒᵖ:=fun y=>if hy:y∈sI then Classical.choose (ky y hy) else 0
  refine⟨∑ y∈sI,c y•fY y,i3 ?_⟩
  change(Φ (∑ y∈sI,c y•fY y)).1=x;rw[map_sum]
  refine(map_sum I.subtype (fun y=>Φ (c y•fY y)) sI).trans ((sum_congr rfl fun y hy=>?_).trans hc)
  rw[Φ.map_smul];change c y•(Φ (fY y)).1=c y•y;dsimp only[fY];rw[dif_pos hy]
  exact i0 (c y • ·) (h9 (ky y hy))
 let N:Fin W->Fin p->Tᵐᵒᵖ:=fun c i=>op (ao R M (κ c i).unop)
 let L:Fin F×Fin s->Fin p->Tᵐᵒᵖ:=fun jl i =>
  op (ao R M (k6 jl.1 jl.2 i).unop - ao R M (uB jl.1 i).unop*ar R M (Y jl.2))
 let H:gI (Fin p->Tᵐᵒᵖ):=Finset.univ.image N ∪ Finset.univ.image L
 have hkerEq:ker Φ=span Tᵐᵒᵖ (H:Set (Fin p->Tᵐᵒᵖ)):=by
  refine le_antisymm ?_ ?_
  · have kN:∀(K:ℕ) (f:Fin p->Tᵐᵒᵖ),f∈ker Φ ->(∀ i,be K (f i).unop) ->
     f∈span Tᵐᵒᵖ (H:Set (Fin p->Tᵐᵒᵖ)):=by
     intro K
     induction K with
     | zero =>
      intro f hf kt;let u:Fin p->Rᵐᵒᵖ:=fun i=>op (aw 0 (f i).unop)
      have w0:∀ i,(f i).unop=ao R M (u i).unop:=fun i =>
       fh fun n=>by
        rcases n with _ | n
        · change aw 0 (f i).unop=aw 0 (ay R M 0 (aw 0 (f i).unop));rw[aJ]
        · rw[kt i (n+1) (zero_lt_succ n)];exact(aC (zero_ne_add_one n) _).symm
      have wk:u∈ker α:=by
       rw[LinearMap.mem_ker];apply i3
       have h0:(Φ f).1.unop=0:=by rw[LinearMap.mem_ker.1 hf];rfl
       rw[G] at h0
       exact(E u).trans ((sum_congr rfl fun i _ =>
        i0 ((a i).1 * ·) (w0 i).symm).trans h0)
      have wj:u∈span Rᵐᵒᵖ (sK:Set _):=kC▸wk;rcases Submodule.mem_span_finset.1 wj with⟨c,_,hc⟩
      have kR:f=∑ x:Fin W,op (ao R M (c (eK x).1).unop)•N x:=by
       ext i;apply i2
       rw[Finset.sum_apply,o,w0 i]
       have kM:(∑ x:Fin W,c (eK x).1•κ x) i=u i:=by
        rw[←hc]
        exact congrFun (Fintype.sum_equiv eK _ (fun y:sK=>c y.1•y.1) (fun _=>rfl)
         |>.trans (sum_coe_sort sK fun y=>c y•y)) i
       have kx:=i0 (fun r:Rᵐᵒᵖ=>ao R M r.unop) kM;rw[Finset.sum_apply,o,map_sum] at kx
       rw[←kx];exact sum_congr rfl fun x _=>map_mul (ao R M) _ _
      rw[kR];exact Submodule.sum_mem _ fun x _=>Submodule.smul_mem _ _
       (io (Finset.mem_coe.2 (mem_union_left _ (mem_image_of_mem N (mem_univ x)))))
     | succ k ih =>
      intro f hf kt;let P:=am R M (k+1);let w:Fin p->P:=fun i=>aw (k+1) (f i).unop
      let π:Id (D+1) →ₗ[Rᵐᵒᵖ] am R M (D+1) :=(O (D+1)).comp (Id (D+1)).subtype
      let z:BimodTensor R (Id (D+1)) P:=∑ i,gv R (a i) (w i)
      have kS:az π (ii:P →ₗ[R] P) z=0:=by
       apply(dW R M (k+1) (D+1)).1.injective
       rw[map_zero,map_sum,map_sum]
       have h0:aw ((k+1)+(D+1)) (Φ f).1.unop=0:=by rw[LinearMap.mem_ker.1 hf];exact map_zero _
       rw[G,map_sum] at h0;refine(sum_congr rfl fun i _=>?_).trans h0
       simp only[aA,π,LinearMap.comp_apply,subtype_apply,Q,id_apply]
       have kp:(f i).unop=ay R M (k+1) (w i) +
        ((f i).unop-ay R M (k+1) (w i)):=(add_sub_cancel _ _).symm
       have kO:be k ((f i).unop-ay R M (k+1) (w i)):=fun n hn=>by
        rw[map_sub];by_cases km:n=k+1
        · subst km;rw[aJ,sub_self]
        · rw[kt i n (by omega),aC (Ne.symm km),sub_zero]
       conv_rhs=>rw[kp,mul_add,map_add]
       rw[(fl (a i).2.1 kO) _ (by omega),add_zero]
       exact((fj (a i).2.1 (w i)).2).symm
      let kn:Id (D+1) →ₗ[Rᵐᵒᵖ] range π:=π.rangeRestrict
      have kq:range k2=ker kn:=by
       ext ⟨y,hy⟩
       simp only[mem_range,LinearMap.mem_ker,kn,k2,π,Subtype.ext_iff,
        LinearMap.coe_mk,AddHom.coe_mk,LinearMap.codRestrict_apply,LinearMap.comp_apply,
        subtype_apply,Q,Submodule.coe_zero]
       refine⟨fun⟨⟨wt,hy₀⟩,he⟩=>he▸hy₀.1 (D+1) (lt_succ_self D),fun h0 =>
        ⟨⟨y,fun n hn=>?_,hy.2⟩,rfl⟩⟩
       by_cases wm:n=D+1
       · exact wm▸h0
       · exact hy.1 n (by omega)
      have kD:az kn (ii:P →ₗ[R] P) z=0:=by
       have kX:=(bk R P).1
        (e4 R M kJ (k+1)) _ _
        (range π).subtype i4
       apply kX
       rw[map_zero,←comp_apply,eY,id_comp];exact kS
      have kH:z∈(az k2 (ii:P →ₗ[R] P)).range:=by
       rw[eF P k2 kn π.surjective_rangeRestrict kq];exact kD
      rcases kH with⟨kw,kL⟩
      have k0:∃ x:Fin F×Fin s->am R M k,kw=∑ jl:Fin F×Fin s,gv R (b jl.1) (ap R (Y jl.2) (x jl)):=by
       let a4:AddSubgroup (BimodTensor R (Id D) P) :={
         carrier:={ v | ∃ x:Fin F×Fin s->am R M k,v=∑ jl,gv R (b jl.1) (ap R (Y jl.2) (x jl))},
         zero_mem':=⟨0,by simp[aR,aH]⟩,
         add_mem':=fun{wq wu} w4 kP=>by
          rcases w4 with⟨kZ,kB⟩;rcases kP with⟨w5,kI⟩
          refine⟨kZ+w5,?_⟩
          rw[kB,kI,←iv];exact sum_congr rfl fun jl _=>by simp[aY,aF],
         neg_mem':=fun{v} hv=>by
          rcases hv with⟨x,hx⟩
          refine⟨-x,?_⟩
          rw[hx,←sum_neg_distrib]
          exact sum_congr rfl fun jl _=>by
           simp only[Pi.neg_apply];rw[←dR];congr 1
           apply add_left_cancel (a:=ap R (Y jl.2) (x jl))
           rw[add_neg_cancel,←aY,add_neg_cancel,aR]}
       have kG:∀(y:Id D) (m:M) (q:am R M k),gv R y (ap R m q)∈a4:=by
        intro y m q;have hy:y.1∈span Rᵐᵒᵖ (sB:Set T):=by rw[w6];exact y.2
        rcases Submodule.mem_span_finset.1 hy with⟨cB,_,wb⟩
        have wi:y=∑ j:Fin F,cB (eB j).1•b j:=i3 <| by
         rw[V,←wb]
         exact((Fintype.sum_equiv eB (fun j=>cB (eB j).1•(eB j).1)
          (fun x:sB=>cB x.1•x.1) (fun _=>rfl)).trans
          (sum_coe_sort sB fun x=>cB x•x)).symm
        rw[wi]
        have h1:gv R (∑ j:Fin F,cB (eB j).1•b j) (ap R m q) =
         ∑ j:Fin F,gv R (b j) (ap R ((cB (eB j).1).unop•m) q):=by
         have:∀(S:gI (Fin F)),gv R (∑ j∈S,cB (eB j).1•b j) (ap R m q) =
           ∑ j∈S,gv R (b j) (ap R ((cB (eB j).1).unop•m) q):=by
          intro S;refine induction_on S
           (by rw[sum_empty,sum_empty];exact aO R _)
           fun j S hj k3=>?_
          rw[iu hj,iu hj,aK,k3];exact i0 (· + _)
           ((bu R (cB (eB j).1).unop (b j) _).trans (i0 (gv R (b j)) (bU R _ m q)))
         exact this Finset.univ
        rw[h1];refine a4.sum_mem fun j _=>?_
        have hm:(cB (eB j).1).unop•m∈span Rᵐᵒᵖ (sM:Set M) :=wa▸mem_top
        rcases Submodule.mem_span_finset.1 hm with⟨cM,_,w8⟩
        have w7:(cB (eB j).1).unop•m=∑ l:Fin s,cM (eM l).1•Y l :=
         ((Fintype.sum_equiv eM (fun l=>cM (eM l).1•(eM l).1)
          (fun x:sM=>cM x.1•x.1) (fun _=>rfl)).trans
          (sum_coe_sort sM fun x=>cM x•x) |>.trans w8).symm
        rw[w7]
        have h2:∀(S:gI (Fin s)),gv R (b j) (ap R (∑ l∈S,cM (eM l).1•Y l) q) =
          ∑ l∈S,gv R (b j) (ap R (Y l) ((cM (eM l).1).unop•q)):=by
         intro S;refine induction_on S
          (by
           rw[sum_empty,sum_empty,aZ];exact aH R _) fun l S hl k3=>?_
         rw[iu hl,iu hl,b4,aF,k3];exact i0 (· + _)
          (i0 (gv R (b j)) (bW R (cM (eM l).1).unop (Y l) q))
        rw[h2 Finset.univ];exact a4.sum_mem fun l _ =>
         ⟨fun jl=>if jl=(j,l) then (cM (eM l).1).unop•q else 0,by
          rw[sum_eq_single (j,l) (fun jl _ kl=>by
            dsimp only;rw[if_neg kl,aR,aH])
           (fun h=>False.elim (h (mem_univ _)))]
          dsimp only;rw[if_pos rfl]⟩
       rcases bT kw with⟨wv,yn,pn,rfl⟩
       refine a4.sum_mem fun J _=>?_
       rcases pn J with⟨wd⟩
       rcases bT wd with⟨kv,mn,qn,rfl⟩
       have wl:∀(n':ℕ) (m':Fin n'->M) (q':Fin n'->am R M k),(⟨∑ c:Fin n',gv R (m' c) (q' c)⟩:P) =
         ∑ c:Fin n',ap R (m' c) (q' c):=by
        intro n';induction n' with
        | zero=>intro _ _;rfl
        | succ n' ihn =>
         intro m' q';rw[Fin.sum_univ_succ,Fin.sum_univ_succ];exact i0 (ap R (m' 0) (q' 0) + ·)
          (ihn (fun c=>m' c.succ) (fun c=>q' c.succ))
       rw[wl kv mn qn]
       have kA:∀(S:gI (Fin kv)),gv R (yn J) (∑ c∈S,ap R (mn c) (qn c)) =
         ∑ c∈S,gv R (yn J) (ap R (mn c) (qn c)) :=
        fun S=>induction_on S (aH R _) fun c S hc k3=>by rw[iu hc,iu hc,aF,k3]
       rw[kA Finset.univ];exact a4.sum_mem fun c _=>kG (yn J) (mn c) (qn c)
      rcases k0 with⟨x,rfl⟩
      let B:Fin p->Tᵐᵒᵖ := ∑ jl:Fin F×Fin s,op (ay R M k (x jl))•L jl
      have kd:B∈span Tᵐᵒᵖ (H:Set (Fin p->Tᵐᵒᵖ)) :=
       Submodule.sum_mem _ fun jl _=>Submodule.smul_mem _ _
        (io (Finset.mem_coe.2 (mem_union_right _ (mem_image_of_mem L (mem_univ jl)))))
      have k8:∀ jl,L jl∈ker Φ:=fun⟨j,l⟩=>by
       rw[LinearMap.mem_ker];apply i3;apply i2
       rw[G];change ∑ i,(a i).1*(ao R M (k6 j l i).unop - ao R M (uB j i).unop*ar R M (Y l))=0
       simp only[mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul]
       have h1:=(E (k6 j l)).symm.trans (i0 Subtype.val (h9 (k4 ⟨_,kK j l⟩)))
       have h2:=(E (uB j)).symm.trans (i0 Subtype.val (h9 (k4 (k2 (b j)))))
       rw[h1,h2];exact sub_self _
      have kr:f+B∈ker Φ :=Submodule.add_mem _ hf (Submodule.sum_mem _ fun jl _ =>
        Submodule.smul_mem _ _ (k8 jl))
      have k1:∀ i,be (k+1) (B i).unop ∧aw (k+1) (B i).unop =
        -∑ jl,(uB jl.1 i).unop•ap R (Y jl.2) (x jl):=fun i=>by
       have kY:(B i).unop=∑ jl,(ao R M (k6 jl.1 jl.2 i).unop *
        ay R M k (x jl)-ao R M (uB jl.1 i).unop *
        (ar R M (Y jl.2)*ay R M k (x jl))):=by
        dsimp only[B];rw[Finset.sum_apply,o];refine sum_congr rfl fun jl _=>?_
        change((L jl i).unop*ay R M k (x jl))=_;dsimp only[L];rw[unop_op,sub_mul,mul_assoc]
       have k5:∀ jl,ao R M (k6 jl.1 jl.2 i).unop*ay R M k (x jl) =
        ay R M k ((k6 jl.1 jl.2 i).unop•x jl) ∧
        ao R M (uB jl.1 i).unop*(ar R M (Y jl.2)*ay R M k (x jl)) =
         ay R M (k+1) ((uB jl.1 i).unop•ap R (Y jl.2) (x jl)):=fun jl=>by
        refine⟨by rw[cf,b9],?_⟩
        rw[bx,bp,cf,b9]
       rw[kY];refine⟨fun n hn=>?_,?_⟩
       · rw[map_sum];refine sum_eq_zero fun jl _=>?_
         rw[map_sub,(k5 jl).1,(k5 jl).2,aC (by omega),aC (by omega),sub_zero]
       · rw[map_sum,←sum_neg_distrib];refine sum_congr rfl fun jl _=>?_
         rw[map_sub,(k5 jl).1,(k5 jl).2,aC (Nat.ne_of_lt (lt_succ_self k)),zero_sub,aJ]
      let w':Fin p->P:=fun i=>aw (k+1) ((f+B) i).unop
      have w2:∑ i,gv R (a i) (w' i)=0:=by
       have kQ:∀ i,gv R (a i) (w' i)=gv R (a i) (w i) -
        ∑ jl,gv R (uB jl.1 i•a i) (ap R (Y jl.2) (x jl)):=fun i=>by
        change gv R (a i) (aw (k+1) ((f i).unop+(B i).unop))=_
        rw[map_add,(k1 i).2,sub_eq_add_neg,aF,dR];congr 2
        have kA:∀ S:gI (Fin F×Fin s),gv R (a i) (∑ jl∈S,(uB jl.1 i).unop•ap R (Y jl.2) (x jl)) =
          ∑ jl∈S,gv R (uB jl.1 i•a i) (ap R (Y jl.2) (x jl)) :=
         fun S=>induction_on S (aH R _) fun jl S hS k3=>by
          rw[iu hS,iu hS,aF,k3];exact i0 (· + _) (bu R (uB jl.1 i).unop (a i) _).symm
        exact kA Finset.univ
       simp only[kQ,sum_sub_distrib];rw[sum_comm]
       have kE:∑ jl,∑ i,gv R (uB jl.1 i•a i) (ap R (Y jl.2) (x jl)) =az k2 (ii:P →ₗ[R] P)
         (∑ jl,gv R (b jl.1) (ap R (Y jl.2) (x jl))):=by
        rw[map_sum];refine sum_congr rfl fun jl _=>?_
        rw[aA,id_apply,←h9 (k4 (k2 (b jl.1)))];change _ = gv R (∑ i,uB jl.1 i•a i) _
        have:∀ S:gI (Fin p),∑ i∈S,gv R (uB jl.1 i•a i) (ap R (Y jl.2) (x jl)) =
          gv R (∑ i∈S,uB jl.1 i•a i) (ap R (Y jl.2) (x jl)) :=
         fun S=>induction_on S (by simp[aO])
          fun i S hi k3=>by
          rw[iu hi,iu hi,aK,k3]
        exact this Finset.univ
       rw[kE,kL,sub_self]
      have ks:az α (ii:P →ₗ[R] P)
       (∑ i,gv R (Pi.single i (1:Rᵐᵒᵖ)) (w' i))=0:=by
       rw[map_sum,←w2];refine sum_congr rfl fun i _=>?_
       rw[aA,id_apply];congr 1
       change ∑ i',(Pi.single i (1:Rᵐᵒᵖ):Fin p->Rᵐᵒᵖ) i'•a i'=a i
       rw[sum_eq_single i (fun i' _ kl=>by rw[Pi.single_eq_of_ne kl,zero_smul])
        (fun h=>False.elim (h (mem_univ i))),Pi.single_eq_same,one_smul]
      have kF:(∑ i,gv R (Pi.single i (1:Rᵐᵒᵖ)) (w' i)) ∈
       (az (ker α).subtype (ii:P →ₗ[R] P)).range:=by
       rw[eF P (ker α).subtype α k4 (range_subtype _)];exact ks
      rcases kF with⟨vK,wg⟩
      have kV:∃ y:Fin W->P,∀ i,w' i=∑ c,(κ c i).unop•y c:=by
       let kb (i:Fin p):BimodTensor R (Fin p->Rᵐᵒᵖ) P →+ P :=cp R
         ⟨⟨fun u =>
          ⟨⟨fun q=>(u i).unop•q,smul_zero _⟩,smul_add _⟩,
          by ext q;exact zero_smul R q⟩,fun wr wp=>by ext q;exact add_smul _ _ q⟩
         (fun r u q=>mul_smul (u i).unop r q)
       have kz:∀ i,kb i (az (ker α).subtype ii vK) =
        w' i:=fun i=>by
        rw[wg,map_sum,sum_eq_single i (fun i' _ kl=>by simp[kb,b0,Pi.single_eq_of_ne (Ne.symm kl)])
         (fun h=>False.elim (h (mem_univ i)))]
        simp[kb,b0]
       rcases bT vK with⟨nK,uk,qk,rfl⟩
       have k7:∀ J:Fin nK,∃ c:Fin W->Rᵐᵒᵖ,(uk J).1=∑ x,c x•κ x:=fun J=>by
        have hm:(uk J).1∈span Rᵐᵒᵖ (sK:Set _):=by rw[kC];exact(uk J).2
        rcases Submodule.mem_span_finset.1 hm with⟨c,_,hc⟩
        exact⟨fun x=>c (eK x).1,(Fintype.sum_equiv eK (fun x=>c (eK x).1•(eK x).1)
          (fun z:sK=>c z.1•z.1) (fun _=>rfl)
          |>.trans (sum_coe_sort sK fun z=>c z•z) |>.trans hc).symm⟩
       let wh:Fin nK->Fin W->Rᵐᵒᵖ:=fun J=>Classical.choose (k7 J)
       refine⟨fun x=>∑ J,(wh J x).unop•qk J,fun i=>?_⟩
       rw[←kz i,map_sum,map_sum]
       simp only[aA,subtype_apply,id_apply,kb,
        b0,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.smul_sum,←mul_smul]
       rw[sum_comm];refine sum_congr rfl fun J _=>?_
       have kM:=congrFun (h9 (k7 J)) i;rw[kM,Finset.sum_apply,o,Finset.sum_smul]
       exact sum_congr rfl fun x _=>rfl
      rcases kV with⟨y,hy⟩
      let U:Fin p->Tᵐᵒᵖ := ∑ c:Fin W,op (ay R M (k+1) (y c))•N c
      have ke:U∈span Tᵐᵒᵖ (H:Set (Fin p->Tᵐᵒᵖ)) :=
       Submodule.sum_mem _ fun c _=>Submodule.smul_mem _ _
        (io (Finset.mem_coe.2 (mem_union_left _ (mem_image_of_mem N (mem_univ c)))))
      have k9:∀ c,N c∈ker Φ:=fun c=>by
       rw[LinearMap.mem_ker];apply i3;apply i2
       rw[G];exact(E (κ c)).symm.trans (i0 Subtype.val (w3 c))
      have kf:f+B-U∈ker Φ :=Submodule.sub_mem _ kr (Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (k9 c))
      have kg:∀ i,be k ((f+B-U) i).unop:=fun i n hn=>by
       have ku:(U i).unop=∑ c,ay R M (k+1) ((κ c i).unop•y c):=by
        dsimp only[U];rw[Finset.sum_apply,o];refine sum_congr rfl fun c _=>?_
        change ao R M (κ c i).unop*ay R M (k+1) (y c)=_;rw[cf,b9]
       change aw n (((f+B) i).unop-(U i).unop)=0;rw[map_sub,ku,map_sum];by_cases km:n=k+1
       · subst km
         have wn:∑ c,aw (k+1) (ay R M (k+1) ((κ c i).unop•y c))=w' i :=
          (sum_congr rfl fun c _=>aJ (k+1) _).trans (hy i).symm
         rw[wn];exact sub_self _
       · change aw n ((f i).unop+(B i).unop)-_ = 0
         rw[map_add,kt i n (by omega),(k1 i).1 n (by omega),add_zero,zero_sub,neg_eq_zero]
         exact sum_eq_zero fun c _=>aC (Ne.symm km) _
      have kW:=ih (f+B-U) kf kg;have:f=(f+B-U)+U-B:=by abel
      rw[this];exact Submodule.sub_mem _ (Submodule.add_mem _ kW ke) kd
    intro f hf;let K:ℕ:=Finset.univ.sup fun i=>Classical.choose (cF (f i).unop)
    exact kN K f hf fun i =>dN (le_sup (mem_univ i)) (h9 (cF (f i).unop))
  · rw[Submodule.span_le];intro g hg
    simp only[Finset.mem_coe,H,Finset.mem_union,Finset.mem_image,mem_univ,true_and] at hg
    rcases hg with⟨c,rfl⟩ | ⟨⟨j,l⟩,rfl⟩
    · change Φ (N c)=0;apply i3;apply i2
      rw[G];exact(E (κ c)).symm.trans (i0 Subtype.val (w3 c))
    · change Φ (L (j,l))=0;apply i3;apply i2
      rw[G];change ∑ i,(a i).1*(ao R M (k6 j l i).unop - ao R M (uB j i).unop*ar R M (Y l))=0
      simp only[mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul]
      have h1:=(E (k6 j l)).symm.trans (i0 Subtype.val (h9 (k4 ⟨_,kK j l⟩)))
      have h2:=(E (uB j)).symm.trans (i0 Subtype.val (h9 (k4 (k2 (b j)))))
      rw[h1,h2];exact sub_self _
 exact Module.finitePresentation_of_surjective Φ kh ⟨H,hkerEq.symm⟩
private lemma c2 :
 ∀(n:ℕ) (R M:Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
  [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M]
  [ip Rᵐᵒᵖ M],IsLeftFlatMod R M ->
  IsRightCoherentRing (gG (gz R M) (ULift.{u} (Fin n)))
 | 0,R,M,_,_,_,_,_,_,_,hF =>(c6 (bj _)).2 (bB R M hF)
 | n+1,R,M,_,_,_,_,_,_,_,hF=>by
  have _:IsNoetherianRing (gs R)ᵐᵒᵖ:=dk R;have _:ip (gs R)ᵐᵒᵖ (bh R M):=f6 R M
  have ih:=c2 n (gs R) (bh R M) (f2 R M hF)
  let eMap:gG (gz (gs R) (bh R M)) (ULift.{u} (Fin n)) ≃+*gG (gs (gz R M)) (ULift.{u} (Fin n)) :=
   cJ (eE R M) (ULift.{u} (Fin n))
  exact(c6 (d9 (gz R M) n)).2 ((c6 eMap).1 ih)
private lemma bq (R M : Type u) [Ring R]
 [IsNoetherianRing Rᵐᵒᵖ] [gq M] [gr R M] [gr Rᵐᵒᵖ M]
 [gw R Rᵐᵒᵖ M] [ip Rᵐᵒᵖ M] (hFlat : IsLeftFlatMod R M) :
 gL (gz R M) :=
 ct fun n =>(aX (fg (gz R M) _)).1 (c2 n R M hFlat)
private lemma bb (R M : Type u) [Ring R]
 [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] [gq M] [gr R M] [gr Rᵐᵒᵖ M] [gw R Rᵐᵒᵖ M]
 [ip Rᵐᵒᵖ M] [gB Rᵐᵒᵖ M] (hFlat : IsLeftFlatMod R M) {g : ℕ} (hgL : gD R g) (hgR : gK R g) :
 IsStablyRegularCoherentRing (gz R M) :=
 ⟨bc R M hgL,aN (bq R M hFlat) (aM R M hgR)⟩
private def ed (R : Type u) [Ring R] (σ : R →+* R) : gy R σ ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ
 where
 toFun m:=op m.val
 invFun r:=⟨r.unop⟩
 left_inv m:=by cases m;rfl
 right_inv r:=op_unop r
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
private def fJ (R : Type u) [Ring R] (σ : R →+* R) :
 Basis (Fin 1) Rᵐᵒᵖ (gy R σ) :=
 Basis.ofRepr ((ed R σ).trans ((Finsupp.linearEquivFunOnFinite Rᵐᵒᵖ Rᵐᵒᵖ (Fin 1)).trans
   (LinearEquiv.funUnique (Fin 1) Rᵐᵒᵖ Rᵐᵒᵖ)).symm)
private instance g4 (R : Type u) [Ring R] (σ : R →+* R) :
 Free Rᵐᵒᵖ (gy R σ) :=
 Free.of_equiv (ed R σ).symm
private instance g5 (R : Type u) [Ring R] (σ : R →+* R) :
 gB Rᵐᵒᵖ (gy R σ) :=
 Projective.of_equiv (ed R σ).symm
private instance g1 (R : Type u) [Ring R] (σ : R →+* R) :
 ip Rᵐᵒᵖ (gy R σ) :=
 Module.Finite.equiv (ed R σ).symm
private lemma ee (k R : Type u) [CommSemiring k] [gS R] [Algebra k R]
 (σ : R →ₐ[k] R) : IsCentralBimodule k R (gy R σ.toRingHom):=fun c m =>
 i0 EndoBimodule.mk ((i0 (· * m.val) (σ.commutes c)).trans (mul_comm _ m.val))
private lemma dn (R : Type u) [Ring R] [NoZeroDivisors R] [Nontrivial R]
 (σ : R →+* R) : IsIndecomposableBimodule R (gy R σ):=by
 refine⟨⟨⟨0⟩,⟨1⟩,fun h=>zero_ne_one (i0 EndoBimodule.val h)⟩,fun e _ f c=>?_⟩
 have b:∀ a:R,e ⟨a⟩=⟨(e ⟨1⟩).val*a⟩:=fun a=>by
  have heq:op a•(⟨1⟩:gy R σ)=⟨a⟩ :=i0 EndoBimodule.mk (one_mul a)
  exact(i0 e heq.symm).trans (f a ⟨1⟩)
 have g:(e ⟨1⟩).val*((e ⟨1⟩).val-1)=0:=by
  have d:(e ⟨1⟩).val*(e ⟨1⟩).val=(e ⟨1⟩).val :=
   i0 EndoBimodule.val (((b (e ⟨1⟩).val).symm.trans (c ⟨1⟩)))
  rw[mul_sub,mul_one,d,sub_self]
 rcases mul_eq_zero.1 g with i | d
 · exact Or.inl fun m=>(b m.val).trans (by rw[i,zero_mul];rfl)
 · exact Or.inr fun m=>(b m.val).trans (by rw[sub_eq_zero.1 d,one_mul])
private lemma fE {R M : Type u} [gS R] [gq M] [gr R M]
 [Flat R M] {q : ℕ} (a : Fin q → R) (x : Fin q → M) (h : ∑ j, a j • x j = 0) :
 ∃(l:ℕ) (c:Fin l->Fin q->R) (y:Fin l->M), (∀ O,∑ j,a j*c O j=0)∧∀ j,x j=∑ O,c O j•y O:=by
 classical
 let φ:(Fin q->R) →ₗ[R] R :=⟨⟨fun v=>∑ j,a j*v j,fun u v=>by simp only[Pi.add_apply,mul_add,iv]⟩,
   fun r v=>by
    simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun j _=>mul_left_comm (a j) r (v j)⟩
 let K:=ker φ;have I:Function.Exact K.subtype φ:=fun v =>⟨fun N=>⟨⟨v,N⟩,rfl⟩,fun⟨u,J⟩=>J▸u.2⟩
 have E:=Flat.lTensor_exact M I;let z:gU R M (Fin q->R):=∑ j,tmul R (x j) (Pi.single j 1)
 have G:φ.lTensor M z=0:=by
  rw[map_sum]
  have k:(∑ j,φ.lTensor M (tmul R (x j) (Pi.single j 1))) =tmul R (∑ j,a j•x j) (1:R):=by
   rw[sum_tmul];refine sum_congr rfl fun j _=>?_
   have p:φ (Pi.single j 1)=a j:=by simp[φ,Pi.single_apply]
   rw[lTensor_tmul,p,←mul_one (a j),←smul_eq_mul,←smul_tmul,smul_eq_mul,mul_one]
  rw[k,h,zero_tmul]
 rcases(E z).1 G with⟨w,hw⟩
 have b:∃(l:ℕ) (u:Fin l->K) (y:Fin l->M),w=∑ O,tmul R (y O) (u O):=by
  clear hw;induction w using TensorProduct.induction_on; · exact⟨0,elim0,elim0,by simp⟩
  · next m u=>exact⟨1,fun _=>u,fun _=>m,by simp⟩
  · next _ _ ih1 ih2=>rcases ih1,ih2 with⟨⟨e,o,f,rfl⟩,⟨D,B,s,rfl⟩⟩
                      refine⟨e+D,addCases o B,addCases f s,?_⟩
                      rw[sum_univ_add];simp
 rcases b with⟨l,u,y,rfl⟩
 refine⟨l,fun O j=>(u O).1 j,y,fun O=>(u O).2,fun j=>?_⟩
 let A:gU R M (Fin q->R) →ₗ[R] M :=TensorProduct.lift
   ⟨⟨fun m =>
    ⟨⟨fun v=>v j•m,fun n t=>add_smul (n j) (t j) m⟩,fun r v=>mul_smul r (v j) m⟩,
    fun g d=>LinearMap.ext fun v=>smul_add (v j) g d⟩,
    fun r m=>LinearMap.ext fun v=>smul_comm (v j) r m⟩
 have F:=i0 A hw.symm
 simp only[z,map_sum,lTensor_tmul,subtype_apply,A,
  TensorProduct.lift.tmul,LinearMap.coe_mk,AddHom.coe_mk] at F
 rw[sum_eq_single j (fun i _ H=>by rw[Pi.single_eq_of_ne (Ne.symm H),zero_smul])
  (fun L=>False.elim (L (mem_univ j))),Pi.single_eq_same,one_smul] at F
 exact F
private lemma bQ [gZ a6]
 {σ : a6 →+* a6} (e : ¬ Injective σ) : ¬Flat a6 (gy a6 σ):=by
 intro g;have b:RingHom.ker σ ≠ ⊥ := fun h=>e ((injective_iff_ker_eq_bot σ).2 h)
 rcases Submodule.exists_mem_ne_zero_of_ne_bot b with⟨r,d,f⟩
 have a:=Flat.isSMulRegular_of_nonZeroDivisors (M:=gy a6 σ) (mem_nonZeroDivisors_of_ne_zero f)
 have c:r•(⟨1⟩:gy a6 σ)=r•⟨0⟩ :=i0 EndoBimodule.mk (by change σ r*1=σ r*0;rw[d,zero_mul,zero_mul])
 exact one_ne_zero (i0 EndoBimodule.val (a c))
private lemma eZ {σ : a6 →+* a6} {a b u v : a6}
 (m : σ a * u = σ b * v) (e : ¬ σ b ∣ u) (k : ∀ x y : a6, a * x = b * y → b ∣ x) :
 ¬Flat a6 (gy a6 σ):=by
 intro t
 have g:∑ j:Fin 2,(![a,-b] j)•(![(⟨u⟩:gy a6 σ),⟨v⟩] j)=0:=by
  rw[sum_univ_two];apply i0 EndoBimodule.mk
  change σ a*u+σ (-b)*v=0;rw[map_neg,neg_mul,m,add_neg_cancel]
 rcases fE ![a,-b] ![(⟨u⟩:gy a6 σ),⟨v⟩] g with⟨l,c,y,p,r⟩
 have h:∀ w,b∣c w 0:=fun w=>k (c w 0) (c w 1) (by
  have n:=p w;rw[sum_univ_two] at n;simp only[cons_val_zero,Matrix.cons_val_one,neg_mul] at n
  exact sub_eq_zero.1 (by rwa[←sub_eq_add_neg] at n))
 choose d o using h;refine e ⟨∑ w,σ (d w)*(y w).val,?_⟩
 have q:u=(∑ w,c w 0•y w).val:=i0 EndoBimodule.val (r 0)
 have i:∀ s:gI (Fin l),(∑ w∈s,c w 0•y w).val=∑ w∈s,σ (c w 0)*(y w).val :=fun s=>by
   classical
   exact induction_on s rfl fun w s f ih=>by rw[iu f,iu f];exact i0 (_ + ·) ih
 rw[q,i Finset.univ,mul_sum];exact sum_congr rfl fun w _=>by rw[o w,map_mul,mul_assoc]
private structure au (R : Type u) [Ring R] (σ : R →+* R) : Type u where
 c:ℕ →₀ R
private instance gp (R : Type u) [Ring R] (σ : R →+* R) :
 gq (au R σ) where
 zero:=⟨0⟩
 add x y:=⟨x.c+y.c⟩
 neg x:=⟨-x.c⟩
 sub x y:=⟨x.c-y.c⟩
 nsmul n x:=⟨n•x.c⟩
 zsmul z x:=⟨z•x.c⟩
 add_assoc a b d:=i0 au.mk (add_assoc a.c b.c d.c)
 zero_add a:=i0 au.mk (zero_add a.c)
 add_zero a:=i0 au.mk (add_zero a.c)
 add_comm a b:=i0 au.mk (add_comm a.c b.c)
 neg_add_cancel a:=i0 au.mk (neg_add_cancel a.c)
 sub_eq_add_neg a b:=i0 au.mk (sub_eq_add_neg a.c b.c)
 nsmul_zero a:=i0 au.mk (zero_nsmul a.c)
 nsmul_succ n a:=i0 au.mk (succ_nsmul a.c n)
 zsmul_zero' a:=i0 au.mk (zero_zsmul a.c)
 zsmul_succ' n a:=i0 au.mk (SubNegMonoid.zsmul_succ' n a.c)
 zsmul_neg' n a:=i0 au.mk (SubNegMonoid.zsmul_neg' n a.c)
private def aG {σ : a0 →+* a0} (n : ℕ) (a : a0) : au a0 σ := ⟨Finsupp.single n a⟩
private lemma cG {x y : au a0 ab}
 (h : ∀ n, x.c n = y.c n) : x=y:=by
 cases x;cases y;exact i0 au.mk (i8 h)
private lemma c0 {a : Type*} (s : gI a)
 (f : a → au a0 ab) (n : ℕ) : (∑ i∈s,f i).c n=∑ i∈s,(f i).c n:=by
 classical
 induction s using induction_on with
 | empty=>rfl
 | insert i s hi ih =>rw[iu hi,iu hi];exact i0 ((f i).c n + ·) ih
private lemma cw (σ : a0 →+* a0) (n : ℕ) : σ^[n] 0=0:=by
 induction n with | zero=>rfl | succ n ih=>rw[iterate_succ_apply',ih,map_zero]
private lemma ds (σ : a0 →+* a0) (n : ℕ) : σ^[n] 1=1:=by
 induction n with | zero=>rfl | succ n ih=>rw[iterate_succ_apply',ih,map_one]
private lemma f7 (σ : a0 →+* a0) (n : ℕ) (a b : a0) :
 σ^[n] (a+b)=σ^[n] a+σ^[n] b:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[iterate_succ_apply',ih,map_add]
private lemma ef (σ : a0 →+* a0) (n : ℕ) (a b : a0) :
 σ^[n] (a*b)=σ^[n] a*σ^[n] b:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[iterate_succ_apply',ih,map_mul]
private def cA {σ : a0 →+* a0} (x y : au a0 σ) :
 au a0 σ :=
 ⟨x.c.sum fun m a=>y.c.sum fun n b=>Finsupp.single (m+n) (σ^[n] a*b)⟩
private lemma dt {σ : a0 →+* a0} (m : ℕ) (a : a0) (n : ℕ) (b : a0) :
 cA (σ:=σ) (aG m a) (aG n b)=aG (m+n) (σ^[n] a*b):=by
 apply i0 au.mk
 dsimp only[cA,aG]
 rw[sum_single_index (sum_eq_zero fun l _=>by
  dsimp only;rw[cw,zero_mul,single_zero]),sum_single_index (by rw[mul_zero,single_zero])]
private lemma cZ (a c y : au a0 ab) :
 cA (a+c) y=cA a y+cA c y :=
 i0 au.mk (sum_add_index' (fun _=>sum_eq_zero fun _ _=>by
   dsimp only;rw[cw,zero_mul,single_zero])
  fun _ d e=>by
   rw[←sum_add];refine Finsupp.sum_congr fun n b=>?_
   rw[f7,add_mul,single_add])
private lemma cH (x b c : au a0 ab) :
 cA x (b+c)=cA x b+cA x c :=
 i0 au.mk (by
  dsimp only[cA];rw[←sum_add];refine Finsupp.sum_congr fun m a=>?_
  exact sum_add_index' (fun _=>by rw[mul_zero,single_zero]) fun n d e=>by rw[mul_add,single_add])
private lemma dZ (y : au a0 ab) : cA 0 y=0:=i0 au.mk sum_zero_index
private lemma dO (x : au a0 ab) : cA x 0=0:=i0 au.mk (sum_eq_zero fun _ _=>sum_zero_index)
private instance fK (R : Type u) [Ring R] (σ : R →+* R) :
 Ring (au R σ) where
 one:=aG 0 1
 mul:=cA
 zero_mul:=dZ
 mul_zero:=dO
 left_distrib:=cH
 right_distrib:=cZ
 one_mul y:=by
  rcases y with⟨y⟩
  induction y using induction_linear with
  | zero=>exact dO _
  | add u v e c=>exact(cH _ ⟨u⟩ ⟨v⟩).trans (i1 (· + ·) e c)
  | single n b=>change cA (aG 0 1) (aG n b)=aG n b;rw[dt,zero_add,ds,one_mul]
 mul_one x:=by
  rcases x with⟨x⟩
  induction x using induction_linear with
  | zero=>exact dZ _
  | add u v e c=>exact(cZ ⟨u⟩ ⟨v⟩ _).trans (i1 (· + ·) e c)
  | single m a=>change cA (aG m a) (aG 0 1)=aG m a;rw[dt,add_zero,iterate_zero_apply,mul_one]
 mul_assoc x y z:=by
  rcases x with⟨x⟩;rcases y with⟨y⟩;rcases z with⟨z⟩
  change cA (cA ⟨x⟩ ⟨y⟩) ⟨z⟩=cA ⟨x⟩ (cA ⟨y⟩ ⟨z⟩)
  induction x using induction_linear with
  | zero=>simp only[show(⟨0⟩:au R σ)=0 from rfl,dZ]
  | add u v e c =>change cA (cA (⟨u⟩+⟨v⟩) ⟨y⟩) ⟨z⟩=cA (⟨u⟩+⟨v⟩) (cA ⟨y⟩ ⟨z⟩);rw[cZ,cZ,cZ,e,c]
  | single m a =>
   induction y using induction_linear with
   | zero=>simp only[show(⟨0⟩:au R σ)=0 from rfl,dZ,dO]
   | add u v e c =>
    change cA (cA (aG m a) (⟨u⟩+⟨v⟩)) ⟨z⟩=cA (aG m a) (cA (⟨u⟩+⟨v⟩) ⟨z⟩);rw[cH,cZ,cZ,cH]
    exact i1 (· + ·) e c
   | single n b =>
    induction z using induction_linear with
    | zero=>simp only[show(⟨0⟩:au R σ)=0 from rfl,dO]
    | add u v e c =>
     change cA (cA (aG m a) (aG n b)) (⟨u⟩+⟨v⟩) =cA (aG m a) (cA (aG n b) (⟨u⟩+⟨v⟩));rw[cH,cH,cH]
     exact i1 (· + ·) e c
    | single p d =>
     change cA (cA (aG m a) (aG n b)) (aG p d) =cA (aG m a) (cA (aG n b) (aG p d))
     rw[dt,dt,dt,dt,add_assoc,ef,←iterate_add_apply,add_comm p n,mul_assoc]
private lemma bg (m : ℕ) (a : a0) (n : ℕ) (b : a0) :
 (aG m a:au a0 ab)*aG n b=aG (m+n) (ab^[n] a*b):=dt m a n b
private lemma e0 (n : ℕ) (a b : a0) :
 (aG n (a+b):au a0 ab)=aG n a+aG n b :=
 i0 au.mk (single_add n a b)
private lemma c8 (n : ℕ) : (aG n 0:au a0 ab)=0:=i0 au.mk (single_zero n)
private lemma dX (x y : au a0 ab) (k : ℕ) :
 (x*y).c k=∑ m∈x.c.support,∑ n∈y.c.support, if m+n=k then ab^[n] (x.c m)*y.c n else 0:=by
 change(x.c.sum fun m a=>y.c.sum fun n b=>Finsupp.single (m+n) (ab^[n] a*b)) k=_
 simp only[Finsupp.sum,Finsupp.finsetSum_apply,single_apply]
private lemma ep (x : au a0 ab) (n : ℕ) :
 (aG 1 1*x).c (n+1)=x.c n:=by
 rcases x with⟨x⟩
 induction x using induction_linear with
 | zero=>rw[show(⟨0⟩:au a0 ab)=0 from rfl,mul_zero];rfl
 | add u v d a =>change(aG 1 1*(⟨u⟩+⟨v⟩)).c (n+1)=u n+v n;rw[mul_add];exact i1 (· + ·) d a
 | single m b =>
  change(aG 1 1*aG m b).c (n+1)=Finsupp.single m b n;rw[bg,ds,one_mul,add_comm 1 m]
  simp only[aG,single_apply,Nat.add_right_cancel_iff]
private lemma e1 (x : au a0 ab) :
 (aG 1 1*x).c 0=0:=by
 rw[dX];refine sum_eq_zero fun m b=>sum_eq_zero fun n _=>?_
 have a:m=1:=Finset.mem_singleton.1 (Finsupp.support_single_subset b);exact if_neg (by omega)
private lemma fB {x y : au a0 ab}
 (h : aG 1 1 * x = aG 1 1 * y) : x=y :=
 cG fun n=>by rw[←ep x n,←ep y n,h]
private def bw (R : Type u) [Ring R] (σ : R →+* R) :
 gA R σ ≃+* au R σ:=by
 let f:R →+* au R σ :={
   toFun:=aG 0,
   map_one':=rfl,
   map_mul':=fun a b=>by rw[bg,zero_add,iterate_zero_apply],
   map_zero':=c8 0,
   map_add':=e0 0}
 let e:gy R σ →+ au R σ :=⟨⟨fun m=>aG 1 m.val,c8 1⟩,fun a b=>e0 1 _ _⟩
 let F:gA R σ →+* au R σ:=bI f e
  (fun r m=>by change aG 1 (σ r*m.val)=aG 0 r*aG 1 m.val;rw[bg];rfl)
  (fun r m=>by change aG 1 (m.val*r)=aG 1 m.val*aG 0 r;rw[bg];rfl)
 let t:gA R σ:=gx R (gy R σ) ⟨1⟩;let d:=gu R (gy R σ)
 let g:ℕ->R →+ gA R σ:=fun n =>
  {
   toFun:=fun a=>t ^ n*d a,
   map_zero':=by rw[map_zero,mul_zero],
   map_add':=fun a b=>by rw[map_add,mul_add]}
 let G:au R σ →+ gA R σ :=⟨⟨fun x=>liftAddHom g x.c,
   map_zero _⟩,fun x y=>map_add _ x.c y.c⟩
 have z:∀ a:R,d a*t=t*d (σ a):=fun a=>by
  rw[←b3,←aS];exact i0 (gx R (gy R σ))
   (i0 EndoBimodule.mk ((mul_one (σ a)).trans (one_mul (σ a)).symm))
 have j:∀(n:ℕ) (a:R),d a*t ^ n=t ^ n*d (σ^[n] a):=fun n=>by
  induction n with
  | zero=>intro a;simp
  | succ n ih =>
   intro a;rw[pow_succ,←mul_assoc,ih a,mul_assoc,z,←mul_assoc,←pow_succ,←iterate_succ_apply' σ n a]
 have h:∀(n:ℕ) (a:R),G (aG n a)=t ^ n*d a:=fun n a=>by
  change liftAddHom g (Finsupp.single n a)=_;simp[g]
 have q:∀ n,F (t ^ n)=aG n 1:=fun n=>by
  induction n with
  | zero=>rw[pow_zero,map_one];rfl
  | succ n ih =>have o:F t=aG 1 1:=aL f e _ _ (⟨1⟩:gy R σ);rw[pow_succ,map_mul,ih,o,bg,ds,mul_one]
 have w:∀ x,F (G x)=x:=fun⟨x⟩=>by
  induction x using induction_linear with
  | zero=>exact map_zero F
  | add u v l k =>change F (G (⟨u⟩+⟨v⟩))=⟨u⟩+⟨v⟩;rw[map_add,map_add,l,k]
  | single n a =>
   change F (G (aG n a))=aG n a;have s:F (d a)=aG 0 a:=aD f e _ _ a
   rw[h,map_mul,q n,s,bg,add_zero,iterate_zero_apply,one_mul]
 have i:∀ x y,G (x*y)=G x*G y:=fun⟨x⟩ ⟨y⟩=>by
  induction x using induction_linear with
  | zero=>change G (0*⟨y⟩)=G 0*G ⟨y⟩;rw[zero_mul,map_zero,zero_mul]
  | add u v l k =>change G ((⟨u⟩+⟨v⟩)*⟨y⟩)=G (⟨u⟩+⟨v⟩)*G ⟨y⟩;rw[add_mul,map_add,map_add,add_mul,l,k]
  | single m a =>
   induction y using induction_linear with
   | zero=>change G (aG m a*0)=G (aG m a)*G 0;rw[mul_zero,map_zero,mul_zero]
   | add u v l k =>
    change G (aG m a*(⟨u⟩+⟨v⟩))=G (aG m a)*G (⟨u⟩+⟨v⟩)
    rw[mul_add,map_add,map_add,mul_add];exact i1 (· + ·) l k
   | single n b =>
    change G (aG m a*aG n b)=G (aG m a)*G (aG n b)
    rw[bg,h,h,h,map_mul,pow_add,mul_assoc (t ^ m) (t ^ n),
     ←mul_assoc (t ^ n),←j n a,mul_assoc,mul_assoc]
 let GR:au R σ →+* gA R σ :=⟨⟨⟨G,
   by change G (aG 0 1)=1;rw[h];simp⟩,i⟩,map_zero G,map_add G⟩
 have p:GR.comp F=RingHom.id _:=bL
  (ib fun r=>by
   change G (F (d r))=d r;rw[show F (d r)=aG 0 r from aD f e _ _ r,h];simp)
  (ia fun m=>by
   change G (F (gx R _ m))=gx R _ m;rw[show F (gx R _ m)=aG 1 m.val from aL f e _ _ m,h,pow_one,←aS]
   exact i0 (gx R _) (i0 EndoBimodule.mk (one_mul m.val)))
 exact
  ⟨⟨F,GR,fun x=>hZ p x,w⟩,
   map_mul F,
   map_add F⟩
private lemma cq (R : Type u) [Ring R] (σ : R →+* R) (r : R) :
 bw R σ (gu R (gy R σ) r)=aG 0 r :=
 aD _ _ _ _ r
private lemma eG (R : Type u) [Ring R] (σ : R →+* R) (m : gy R σ) :
 bw R σ (gx R (gy R σ) m)=aG 1 m.val :=
 aL _ _ _ _ m
private lemma fw (n : ℕ) (z : gA a0 ab) :
 z∈tensorRingHomog a0 (gy a0 ab) n↔∃ a:a0,bw a0 ab z=aG n a:=by
 induction n generalizing z with
 | zero =>
  refine⟨fun⟨r,f⟩=>⟨r,f▸cq a0 ab r⟩,fun⟨a,ha⟩ =>
   ⟨a,(bw a0 ab).injective ((cq a0 ab a).trans ha.symm)⟩⟩
 | succ n ih =>
  refine⟨fun g=>closure_induction (fun w h=>by
    rcases h with⟨m,y,e,rfl⟩
    rcases(ih y).1 e with⟨b,d⟩
    exact⟨ab^[n] m.val*b,by
     rw[map_mul,eG,d,bg,add_comm 1 n]⟩)
   ⟨0,(map_zero _).trans (c8 _).symm⟩
   (fun _ _ _ _ ⟨a,ha⟩ ⟨b,d⟩=>⟨a+b,by rw[map_add,ha,d,e0]⟩)
   (fun _ _ ⟨a,ha⟩=>⟨-a,by
    rw[map_neg,ha];exact i0 au.mk (Finsupp.single_neg (n+1) a).symm⟩) g,
   fun⟨a,ha⟩=>?_⟩
  have c:z=gx a0 (gy a0 ab) ⟨1⟩ *(bw a0 ab).symm (aG n a):=(bw a0 ab).injective (by
   rw[ha,map_mul,eG,apply_symm_apply,bg,ds,one_mul,add_comm 1 n])
  exact c▸subset_closure ⟨⟨1⟩,_,(ih _).2 ⟨a,by simp⟩,rfl⟩
private lemma fG (R : Type u) [Ring R] [gZ R] {σ : R →+* R}
 (hσ : Injective σ) : gZ (au R σ):=by
 have _:Nontrivial (au R σ) :=⟨0,1,fun h=>zero_ne_one (α:=R) (by
   have d:(0:R)=Finsupp.single (0:ℕ) (1:R) 0 :=i0 (fun z:au R σ=>z.c 0) h;rwa[single_eq_same] at d)⟩
 have _:NoZeroDivisors (au R σ):=⟨fun{x y} g=>by
  by_contra h;push Not at h;rcases h with⟨p,j⟩
  have a:x.c.support.Nonempty:=Finsupp.support_nonempty_iff.2 fun h0=>p (cG fun n =>
   by rw[h0];rfl)
  have b:y.c.support.Nonempty:=Finsupp.support_nonempty_iff.2 fun h0=>j (cG fun n =>
   by rw[h0];rfl)
  let M:=x.c.support.max' a;let N:=y.c.support.max' b;have d:=i0 (fun z:au R σ=>z.c (M+N)) g
  change _ = (0:R) at d
  rw[dX,sum_eq_single M (fun m q o=>sum_eq_zero fun n k =>
   if_neg (by have:=le_max' _ m q;have:=le_max' _ n k;omega))
   (fun h=>False.elim (h (max'_mem _ a))),
   sum_eq_single N (fun n _ l=>if_neg (by omega))
    (fun h=>False.elim (h (max'_mem _ b))),if_pos rfl] at d
  have i:x.c M≠0:=Finsupp.mem_support_iff.1 (max'_mem _ a)
  have f:y.c N≠0:=Finsupp.mem_support_iff.1 (max'_mem _ b)
  have e:σ^[N] (x.c M)≠0:=fun h0=>i (hσ.iterate N (h0.trans (cw σ N).symm));exact mul_ne_zero e f d⟩
 exact NoZeroDivisors.to_isDomain _
private lemma cC (R : Type u) [Ring R] [gZ R] {σ : R →+* R}
 (hσ : Injective σ) : gZ (gA R σ) :=
 let _:=fG R hσ
 (bw R σ).toMulEquiv.isDomain (au R σ)
private lemma d0 (c : a4) (x : a4ᵐᵒᵖ) :
 x∈principalRightIdeal c↔∃ u:a4,x.unop=c*u:=by
 rw[principalRightIdeal,Ideal.mem_span_singleton']
 exact⟨fun⟨u,hu⟩=>⟨u.unop,i0 unop hu.symm⟩,fun⟨u,hu⟩=>⟨op u,i2 hu.symm⟩⟩
private lemma bt {σ : a6 →+* a6} (a : a6)
 (z : au a6 σ) :
 op z∈principalRightIdeal (aG (σ:=σ) 0 a)↔∀ n,σ^[n] a∣z.c n:=by
 rw[d0]
 refine⟨fun⟨w,A⟩ n=>⟨w.c n,by
  have D:z.c n=(aG 0 a*w).c n:=i0 (fun u:au a6 σ=>u.c n) A;rw[D,dX];by_cases x:a=0
  · subst x;rw[cw,zero_mul];exact sum_eq_zero fun m f =>
     False.elim ((Finsupp.mem_support_iff.1 f) (by simp[aG]))
  · have o:(aG (σ:=σ) 0 a).c.support={0}:=by
     dsimp only[aG];ext i;simp[x]
    rw[o,sum_singleton];by_cases b:n∈w.c.support
    · rw[sum_eq_single n (fun j _ l=>if_neg (by omega))
       (fun h=>False.elim (h b)),if_pos (zero_add n)]
      dsimp only[aG];rw[single_eq_same]
    · rw[Finsupp.notMem_support_iff.1 b,mul_zero]
      exact sum_eq_zero fun j l=>if_neg fun he=>b (by
       have t:j=n:=by omega
       exact t▸l)⟩,
  fun B=>?_⟩
 choose r v using B
 let w:au a6 σ:=⟨onFinset z.c.support (fun n=>if n∈z.c.support then r n else 0)
  fun n g=>by by_contra h;exact g (if_neg h)⟩
 refine⟨w,(cG fun n=>?_).symm⟩
 change(aG 0 a*w).c n=z.c n
 have y:aG (σ:=σ) 0 a*w=∑ m∈w.c.support,aG m (σ^[m] a*w.c m):=by
  have q:w=∑ m∈w.c.support,aG m (w.c m):=cG fun k=>by
   rw[c0];simp only[aG,single_apply];by_cases p:k∈w.c.support
   · rw[sum_eq_single k (fun j _ l=>if_neg l) (fun h=>False.elim (h p)),if_pos rfl]
   · rw[Finsupp.notMem_support_iff.1 p];exact(sum_eq_zero fun j l=>if_neg fun h:j=k=>p (h▸l)).symm
  conv_lhs=>rw[q,mul_sum]
  exact sum_congr rfl fun m _=>by rw[bg,zero_add]
 rw[y,c0];by_cases g:n∈z.c.support
 · by_cases e:n∈w.c.support
   · rw[sum_eq_single n (fun m _ f=>by simp[aG,f]) (fun h=>False.elim (h e))]
     dsimp only[aG];rw[single_eq_same];simp only[w,Finsupp.onFinset_apply,if_pos g,←v n]
   · rw[sum_eq_zero fun m f=>by
      have d:m≠n:=fun h=>e (h▸f);simp[aG,d]]
     have s:r n=0:=by have:=Finsupp.notMem_support_iff.1 e;simpa[w,if_pos g] using this
     rw[v n,s,mul_zero]
 · rw[Finsupp.notMem_support_iff.1 g];refine sum_eq_zero fun m f=>?_
   have d:m≠n:=fun h=>by subst h;exact(Finsupp.mem_support_iff.1 f) (by simp[w,if_neg g])
   simp[aG,d]
private lemma dY (e : a8 ≃+* a9)
 (a b : a8) (h : (principalRightIdeal a ⊓ principalRightIdeal b).FG) :
 (principalRightIdeal (e a)⊓principalRightIdeal (e b)).FG:=by
 classical
 rcases h with⟨s,n⟩
 let f:a8ᵐᵒᵖ->a9ᵐᵒᵖ:=fun x=>op (e x.unop)
 have d:∀(c:a8) (x:a8ᵐᵒᵖ),x∈principalRightIdeal c↔f x∈principalRightIdeal (e c):=fun c x=>by
  rw[d0,d0]
  exact⟨fun⟨u,m⟩=>⟨e u,by change e x.unop=_;rw[m,map_mul]⟩,
   fun⟨v,l⟩=>⟨e.symm v,e.injective (by simpa[f,map_mul] using l)⟩⟩
 refine⟨s.image f,le_antisymm ?_ fun y hy=>?_⟩
 · rw[Ideal.span_le];intro z i;rcases Finset.mem_image.1 (Finset.mem_coe.1 i) with⟨x,p,rfl⟩
   have hx':x∈principalRightIdeal a⊓principalRightIdeal b :=n▸Ideal.subset_span (Finset.mem_coe.2 p)
   exact⟨(d a x).1 hx'.1,(d b x).1 hx'.2⟩
 · let x:a8ᵐᵒᵖ:=op (e.symm y.unop);have g:f x=y:=i2 (e.apply_symm_apply y.unop)
   have k:x∈Ideal.span (s:Set a8ᵐᵒᵖ) :=n▸⟨(d a x).2 (g▸hy.1),(d b x).2 (g▸hy.2)⟩
   have j:∀ w∈Ideal.span (s:Set a8ᵐᵒᵖ),f w∈Ideal.span (↑(s.image f):Set a9ᵐᵒᵖ) :=
    fun w o=>span_induction
     (fun z i=>Ideal.subset_span (Finset.mem_coe.2 (mem_image_of_mem f (Finset.mem_coe.1 i))))
     (by change op (e 0)∈_;rw[map_zero];exact Submodule.zero_mem _)
     (fun u v _ _ m l=>by
      change op (e (u.unop+v.unop))∈_;rw[map_add];exact Submodule.add_mem _ m l)
     (fun r z _ i=>by
      change op (e (z.unop*r.unop))∈_;rw[map_mul];exact Submodule.smul_mem _ (f r) i) o
   exact g▸j x k
private lemma dK (e : a8 ≃+* a9)
 (a b : a8) :
 (principalRightIdeal a⊓principalRightIdeal b).FG ↔
  (principalRightIdeal (e a)⊓principalRightIdeal (e b)).FG :=
 ⟨dY e a b,fun h=>by
  simpa using dY e.symm (e a) (e b) h⟩
private lemma ei {σ : a6 →+* a6} {a b : a6}
 (r : (principalRightIdeal (aG (σ := σ) 0 a) ⊓ principalRightIdeal (aG 0 b)).FG) :
 ∃ N:ℕ,∀ n ≥ N,∀ h:a6,σ^[n+1] a∣h->σ^[n+1] b∣h ->
  h∈Ideal.span {w:a6 | ∃ g:a6,σ^[n] a∣g∧σ^[n] b∣g∧w=σ g}:=by
 classical
 rcases r with⟨S,F⟩
 let N:ℕ:=S.sup fun s=>s.unop.c.support.sup id;refine⟨N,fun n Q h I P=>?_⟩
 let J:h5 a6:=Ideal.span {w:a6 | ∃ g:a6,σ^[n] a∣g∧σ^[n] b∣g∧w=σ g}
 have o:op (aG (σ:=σ) (n+1) h)∈Ideal.span (S:Set (au a6 σ)ᵐᵒᵖ):=by
  rw[F];refine⟨(bt a _).2 fun k=>?_,(bt b _).2 fun k=>?_⟩
  · by_cases j:k=n+1
    · subst j;simpa[aG] using I
    · simp[aG,Ne.symm j]
  · by_cases j:k=n+1
    · subst j;simpa[aG] using P
    · simp[aG,Ne.symm j]
 rcases Submodule.mem_span_finset.1 o with⟨u,_,hu⟩
 have G:=i0 (fun z:(au a6 σ)ᵐᵒᵖ=>z.unop.c (n+1)) hu.symm
 have d:∀ t:gI (au a6 σ)ᵐᵒᵖ,(∑ s∈t,u s•s).unop=∑ s∈t,s.unop*(u s).unop:=fun t =>
  induction_on t rfl fun s t l O=>by rw[iu l,iu l,unop_add,O];rfl
 have p:h=(∑ s∈S,s.unop*(u s).unop).c (n+1):=by simpa[aG,d S] using G
 rw[p,c0];refine J.sum_mem fun s E=>?_
 have hsI:s∈principalRightIdeal (aG (σ:=σ) 0 a)⊓principalRightIdeal (aG 0 b) :=
  F▸Ideal.subset_span (Finset.mem_coe.2 E)
 have v:=(bt a s.unop).1 hsI.1;have A:=(bt b s.unop).1 hsI.2
 rw[dX];refine J.sum_mem fun k j=>J.sum_mem fun m _=>?_
 split_ifs with K
 · have L:k≤N:=le_trans (le_sup (f:=id) j)
    (le_sup (f:=fun x:(au a6 σ)ᵐᵒᵖ=>x.unop.c.support.sup id) E)
   obtain⟨e,rfl⟩:∃ e,m=e+1:=⟨m-1,by omega⟩;have i:e+k=n:=by omega
   rcases v k with⟨H,q⟩;rcases A k with⟨M,D⟩
   have y:σ^[n] a∣σ^[e] (s.unop.c k) :=⟨σ^[e] H,by rw[q,ef,←iterate_add_apply,i]⟩
   have B:σ^[n] b∣σ^[e] (s.unop.c k) :=⟨σ^[e] M,by rw[D,ef,←iterate_add_apply,i]⟩
   rw[iterate_succ_apply',mul_comm]
   exact J.mul_mem_left _ (Ideal.subset_span ⟨σ^[e] (s.unop.c k),y,B,rfl⟩)
 · exact J.zero_mem
private lemma bN (m : gF a2 a3) (a b : a2) :
 (principalRightIdeal (gu a2 a3 a) ⊓ principalRightIdeal (gu a2 a3 b)).FG:=by
 let d:=gu a2 a3
 have hsyz:=m 2 ![0,0] ![d a,-d b] fun j=>by
  fin_cases j
  · exact⟨a,rfl⟩
  · exact⟨-b,map_neg d b⟩
 let l:(Fin 2->(gz a2 a3)ᵐᵒᵖ) →ₗ[(gz a2 a3)ᵐᵒᵖ] (gz a2 a3)ᵐᵒᵖ :=⟨⟨fun g=>op (d a*(g 0).unop),
   fun i k=>i2 (mul_add _ _ _)⟩,fun c g=>i2 (mul_assoc _ _ _).symm⟩
 have e:Submodule.map l (rightSyzygySubmodule ![d a,-d b]) =
  principalRightIdeal (d a)⊓principalRightIdeal (d b):=by
  ext z;rw[mem_map,mem_inf,d0,d0]
  refine⟨fun⟨g,q,hz⟩=>⟨⟨(g 0).unop,i0 unop hz.symm⟩,⟨(g 1).unop,(i0 unop hz.symm).trans (by
    have h:∑ j:Fin 2,(![d a,-d b] j)*(g j).unop=0:=q;rw[sum_univ_two] at h
    have f:d a*(g 0).unop+-(d b*(g 1).unop)=0:=by
     have n:d a*(g 0).unop+(-d b)*(g 1).unop=0:=h
     have r:(-d b)*(g 1).unop=-(d b*(g 1).unop):=neg_mul (d b) (g 1).unop;rwa[r] at n
    exact eq_of_sub_eq_zero (by rw[sub_eq_add_neg];exact f))⟩⟩,
   fun⟨⟨u,hu⟩,⟨v,o⟩⟩=>⟨![op u,op v],by
    change ∑ j:Fin 2,(![d a,-d b] j)*(![op u,op v] j).unop=0;rw[sum_univ_two]
    change d a*u+(-d b)*v=0;have p:(-d b)*v=-(d b*v):=neg_mul (d b) v;rw[←hu,o,p,add_neg_cancel],
    i2 hu.symm⟩⟩
 exact e▸hsyz.map l
private lemma dp [gZ a6]
 [UniqueFactorizationMonoid a6] {σ : a6 →+* a6} (hσ : Injective σ) {a b : a6}
 (O : a ≠ 0) (hb : b ≠ 0) (E : (principalRightIdeal (gu a6 (gy a6 σ) a) ⊓
  principalRightIdeal (gu a6 (gy a6 σ) b)).FG) :
 ∃ N:ℕ,∀ n ≥ N,∀ g:a6, IsGCD (σ^[n] a) (σ^[n] b) g->IsGCD (σ^[n+1] a) (σ^[n+1] b) (σ g):=by
 classical
 let _:GCDMonoid a6:=toGCDMonoid a6
 have t:(principalRightIdeal (aG (σ:=σ) 0 a)⊓principalRightIdeal (aG 0 b)).FG:=by
  have:=(dK (bw a6 σ) (gu a6 (gy a6 σ) a) (gu a6 (gy a6 σ) b)).1 E;rwa[cq,cq] at this
 rcases ei t with⟨N,V⟩
 have d:∀(k:ℕ) {x:a6},x≠0->σ^[k] x≠0:=fun k {x} T h0 =>T (hσ.iterate k (h0.trans (cw σ k).symm))
 have e:∀ x y:a6,IsGCD x y (gcd x y):=fun x y =>⟨gcd_dvd_left x y,gcd_dvd_right x y,fun _=>dvd_gcd⟩
 have f:∀{x y g:a6},x≠0->IsGCD x y g -> ∃ L:a6,x∣L∧y∣L∧g*L=x*y∧∀ m:a6,x∣m->y∣m->L∣m:=by
  intro x y g T ⟨J,R,D⟩
  have p:Associated g (gcd x y) :=
   associated_of_dvd_dvd (dvd_gcd J R) (D _ (gcd_dvd_left x y) (gcd_dvd_right x y))
  rcases p with⟨u,hu⟩
  rcases gcd_mul_lcm x y with⟨v,Z⟩
  let L:a6:=↑u*↑v*lcm x y;have hlu:Associated (lcm x y) L:=⟨u*v,by simp[L,mul_comm]⟩
  refine⟨L,hlu.dvd_iff_dvd_right.1 (dvd_lcm_left x y),
   hlu.dvd_iff_dvd_right.1 (dvd_lcm_right x y),?_,
   fun m M G=>hlu.dvd_iff_dvd_left.1 (lcm_dvd M G)⟩
  calc g*L=(g*↑u)*lcm x y*↑v:=by simp only[L];ring
   _ = (gcd x y*lcm x y)*↑v:=by rw[hu]
   _ = x*y:=Z
 refine⟨N,fun n hn g hg=>?_⟩
 rcases f (d n O) hg with⟨o,_,_,hgLn,i⟩
 rcases f (d (n+1) O) (e (σ^[n+1] a) (σ^[n+1] b)) with
  ⟨S,F,P,s,_⟩
 have A:=V n hn S F P
 have K:Ideal.span {w:a6 | ∃ B:a6,σ^[n] a∣B∧σ^[n] b∣B∧w=σ B} ≤Ideal.span {σ o}:=by
  rw[Ideal.span_le];rintro _ ⟨B,U,Y,rfl⟩
  rcases i B U Y with⟨q,rfl⟩
  exact Ideal.mem_span_singleton.2 ⟨σ q,map_mul σ o q⟩
 rcases Ideal.mem_span_singleton.1 (K A) with⟨q,hq⟩
 have h:σ o≠0:=by
  intro h0;have z:o=0:=hσ (h0.trans σ.map_zero.symm);rw[z,mul_zero] at hgLn
  exact mul_ne_zero (d n O) (d n hb) hgLn.symm
 have H:gcd (σ^[n+1] a) (σ^[n+1] b)*q*σ o=σ g*σ o:=by
  calc gcd (σ^[n+1] a) (σ^[n+1] b)*q*σ o
   = gcd (σ^[n+1] a) (σ^[n+1] b)*(σ o*q):=by ring
   _ = σ^[n+1] a*σ^[n+1] b:=by rw[←hq,s]
   _ = σ (σ^[n] a*σ^[n] b):=by rw[map_mul,iterate_succ_apply' σ n a,iterate_succ_apply' σ n b]
   _ = σ g*σ o:=by rw[←hgLn,map_mul]
 have l:gcd (σ^[n+1] a) (σ^[n+1] b)∣σ g:=⟨q,(mul_right_cancel₀ h H).symm⟩
 have j:∀{x y:a6},x∣y->σ x∣σ y:=fun⟨r,W⟩=>⟨σ r,by rw[W,map_mul]⟩
 exact⟨by rw[iterate_succ_apply'];exact j hg.1,
  by rw[iterate_succ_apply'];exact j hg.2.1,
  fun c Q I=>dvd_trans (dvd_gcd Q I) l⟩
private lemma cn [gZ a6]
 [UniqueFactorizationMonoid a6] {σ : a6 →+* a6} (hσ : Injective σ) {a b : a6}
 (ha : a ≠ 0) (hb : b ≠ 0) (g : ℕ → a6) (hg : ∀ n, IsGCD (σ^[n] a) (σ^[n] b) (g n))
 (hfail : ∀ n, ¬ g (n + 1) ∣ σ (g n)) :
 ¬(principalRightIdeal (gu a6 (gy a6 σ) a) ⊓
  principalRightIdeal (gu a6 (gy a6 σ) b)).FG:=fun hfg=>by
 rcases dp hσ ha hb hfg with⟨N,hN⟩
 exact hfail N ((hN N le_rfl (g N) (hg N)).2.2 (g (N+1)) (hg (N+1)).1 (hg (N+1)).2.1)
private inductive cQ (S K : Type u) [Ring S] [Ring K] [Nontrivial K] (χ : S →+* K) :
 ∀ (_ : ℕ) (M : Type u) [gq M] [gr S M], Prop
 | zero (b : ℕ) : 0 < b → cQ S K χ 0 (Fin b → S)
 | succ {m : ℕ} (M : Type u) [gq M] [gr S M] (b : ℕ)
  (N : Type u) [gq N] [gr S N]
  (i : N →ₗ[S] (Fin b → S)) (p : (Fin b → S) →ₗ[S] M) :
  Injective i → Surjective p → range i = ker p →
  (∀ (x : N) (j : Fin b), χ (i x j) = 0) →
  cQ S K χ m N → cQ S K χ (m + 1) M
private lemma dC {S K : Type u} [Ring S] [Ring K] [Nontrivial K]
 (q : S →+* K) : ∀{m:ℕ} {M:Type u} [gq M] [gr S M], cQ S K q (m+1) M->¬gC S m M
 | 0,M,_,_,hres,hpd=>by
  cases hres with
  | succ _ b N i p hi hp hex haug h0 =>
   cases h0 with
   | zero b₀ hb₀ =>
    have hP:gB S M:=by cases hpd with | zero _ hP=>exact hP
    rcases projective_lifting_property p ii hp with⟨s,z⟩
    have k:∀ v:Fin b->S,v-s (p v)∈range i:=fun v=>by
     rw[hex,LinearMap.mem_ker,map_sub];have y:p (s (p v))=p v:=LinearMap.congr_fun z (p v)
     rw[y];exact sub_self (p v)
    choose n d using k
    let f:(Fin b->S) →ₗ[S] (Fin b₀->S) :={
      toFun:=n,
      map_add':=fun u v=>hi (by
       rw[map_add,d (u+v),d u,d v,map_add,map_add];abel),
      map_smul':=fun r v=>hi (by
       change i (n (r•v))=i (r•n v);rw[map_smul,d (r•v),d v,map_smul,map_smul,smul_sub])}
    have h:∀ x,f (i x)=x:=fun x=>hi (by
     have o:i (n (i x))=i x-s (p (i x)):=d (i x);have t:p (i x)=0:=LinearMap.mem_ker.1 (hex▸⟨x,rfl⟩)
     rwa[t,map_zero,sub_zero] at o)
    let c:Fin b₀:=⟨0,hb₀⟩;let a:Fin b₀->S:=Pi.single c 1
    have e:i a=∑ j:Fin b,i a j•Pi.single j (1:S):=by ext l;simp[Finset.sum_apply,Pi.single_apply]
    have o:(1:S)=∑ j:Fin b,i a j*f (Pi.single j 1) c:=by
     have w:(1:S)=f (i a) c:=by
      have:=congrFun (h a).symm c;simpa only[a,Pi.single_eq_same] using this
     calc (1:S)=f (i a) c:=w
      _ = f (∑ j:Fin b,i a j•Pi.single j (1:S)) c :=i0 (fun v=>f v c) e
      _ = ∑ j:Fin b,i a j*f (Pi.single j 1) c:=by
       rw[map_sum,Finset.sum_apply]
       exact sum_congr rfl fun j _=>by rw[map_smul,Pi.smul_apply,smul_eq_mul]
    have g:=i0 q o
    rw[map_one,map_sum,sum_eq_zero fun j _=>by
     rw[map_mul,haug a j,zero_mul]] at g
    exact one_ne_zero g
 | m+1,M,_,_,hres,hpd=>by
  cases hres with
  | succ _ b N i p hi hp hex _ A =>exact dC q A ((ce (S:=S) i p hi hp hex).1 hpd)
private lemma fm {S K : Type u} [Ring S] [Ring K] [Nontrivial K] (s : S →+* K) :
 ∀(d:ℕ) (b:ℕ->ℕ) (a:∀ q,Fin (b (q+1))->Fin (b q)->S), 0<b d ->(∀ q<d,∀ i j,s (a q i j)=0) ->
  (∀ q,q+1<d->∀ i l,∑ j,a (q+1) i j*a q j l=0) ->
  (∀ q,q+1<d->∀ v:Fin (b (q+1))->S,(∀ l,∑ j,v j*a q j l=0) ->
   ∃ u:Fin (b (q+2))->S,∀ j,v j=∑ i,u i*a (q+1) i j) ->
  (∀ q,q+1=d->∀ u:Fin (b (q+1))->S,(∀ j,∑ i,u i*a q i j=0)->u=0) ->
  ∀ k≤d,(G:k<d) ->
   let D:(Fin (b (k+1))->S) →ₗ[S] (Fin (b k)->S) :=⟨⟨fun u j=>∑ i:Fin (b (k+1)),u i*a k i j,
     fun u v=>funext fun j=>by
      simp only[Pi.add_apply,add_mul,iv]⟩,
     fun r u=>funext fun j=>by
      simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]⟩
   cQ S K s (d-k) ((Fin (b k)->S) ⧸ range D):=by
 intro d b a p g o F z k _ G;obtain⟨t,H⟩:∃ t,d-k=t+1:=⟨d-k-1,by omega⟩
 induction t generalizing k with
 | zero =>
  have e:k+1=d:=by omega
  subst e;intro D
  have m:Injective D :=fun u v A=>sub_eq_zero.1 (z k rfl (u-v) fun j=>by
   simpa[D,sub_mul,sum_sub_distrib,sub_eq_zero] using congrFun A j)
  refine H▸cQ.succ _ (b k) (Fin (b (k+1))->S) D
   (mkQ (range D)) m (mkQ_surjective _)
   (ker_mkQ _).symm (fun u j=>?_) (cQ.zero _ p)
  change s (∑ i,u i*a k i j)=0
  rw[map_sum];exact sum_eq_zero fun i _=>by rw[map_mul,g k (lt_succ_self k) i j,mul_zero]
 | succ t ih =>
  have e:k+1<d:=by omega
  intro D
  let f:(Fin (b (k+2))->S) →ₗ[S] (Fin (b (k+1))->S) :=⟨⟨fun u j=>∑ i,u i*a (k+1) i j,
    fun u v=>funext fun j=>by
     simp only[Pi.add_apply,add_mul,iv]⟩,
    fun r u=>funext fun j=>by
     simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]⟩
  have E:range f≤ker D:=by
   rintro _ ⟨u,rfl⟩;ext l
   change ∑ j,(∑ i,u i*a (k+1) i j)*a k j l=0;simp_rw [sum_mul,mul_assoc];rw[sum_comm]
   exact sum_eq_zero fun i _=>by rw[←mul_sum,o k e i l,mul_zero]
  let c:=liftQ (range f) D E
  have n:Injective c:=fun x y B=>by
   rcases mkQ_surjective _ x with⟨u,rfl⟩
   rcases mkQ_surjective _ y with⟨v,rfl⟩
   have J:D (u-v)=0:=by rw[map_sub];exact sub_eq_zero.2 B
   rcases F k e (u-v) (fun l=>congrFun J l) with⟨w,I⟩
   exact sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 ⟨w,(funext I).symm⟩)
  have h:∀ x j,s (c x j)=0:=fun x j=>by
   rcases mkQ_surjective _ x with⟨u,rfl⟩
   change s (∑ i,u i*a k i j)=0
   rw[map_sum];exact sum_eq_zero fun i _=>by rw[map_mul,g k G i j,mul_zero]
  have hiRange:range c=range D :=Submodule.range_liftQ _ _ _
  exact H▸cQ.succ _ (b k) _ c (mkQ (range D))
   n (mkQ_surjective _) (hiRange.trans (ker_mkQ _).symm) h
   (by simpa[show d-(k+1) =t+1 from by omega] using ih (k+1) (le_of_lt e) e (by omega))
private lemma cc {S K : Type u} [Ring S] [Ring K] [Nontrivial K]
 (χ : S →+* K) (d : ℕ) (rk : ℕ → ℕ) (mat : ∀ q, Fin (rk (q + 1)) → Fin (rk q) → S)
 (htop : 0 < rk (d + 1)) (haug : ∀ q < d + 1, ∀ i j, χ (mat q i j) = 0)
 (hcomp : ∀ q, q + 1 < d + 1 → ∀ i l, ∑ j, mat (q + 1) i j * mat q j l = 0)
 (hex : ∀ q, q + 1 < d + 1 → ∀ v : Fin (rk (q + 1)) → S, (∀ l, ∑ j, v j * mat q j l = 0) →
  ∃ u : Fin (rk (q + 2)) → S, ∀ j, v j = ∑ i, u i * mat (q + 1) i j)
 (hinj : ∀ u : Fin (rk (d + 1)) → S, (∀ j, ∑ i, u i * mat d i j = 0) → u = 0) :
 ¬gD S d:=fun hg =>
 dC χ
  (fm χ (d+1) rk mat htop haug hcomp hex (fun q hq=>by cases Nat.succ.inj hq;exact hinj) 0
   (zero_le _) (zero_lt_succ d)) (hg _)
private structure dL (R K : Type u) [gS R] [h4 K] (χ₀ : R →+* K) (d : ℕ) where
 rk:ℕ->ℕ
 rk_top:0<rk d
 rk_gt:∀ q,d<q->rk q=0
 mat:∀ q,Fin (rk (q+1))->Fin (rk q)->R
 mat_aug:∀ q i j,χ₀ (mat q i j)=0
 comp_zero:∀ q i l,∑ j,mat (q+1) i j*mat q j l=0
 exact_pos:∀ q (v:Fin (rk (q+1))->R),(∀ l,∑ j,v j*mat q j l=0) ->
  ∃ u:Fin (rk (q+2))->R,∀ j,v j=∑ i,u i*mat (q+1) i j
 exact_zero:∀ v:Fin (rk 0)->R,(∀ l,χ₀ (v l)=0)->∃ u:Fin (rk 1)->R,∀ l,v l=∑ j,u j*mat 0 j l
private def f9 (K : Type u) [h4 K] : dL K K (RingHom.id K) 0 where
 rk | 0=>1 | _+1=>0
 rk_top:=Nat.zero_lt_one
 rk_gt q hq:=by cases q with | zero=>omega | succ _=>rfl
 mat _ i:=elim0 i
 mat_aug _ i:=elim0 i
 comp_zero _ i:=elim0 i
 exact_pos _ _ _:=⟨elim0,fun j=>elim0 j⟩
 exact_zero v a:=⟨elim0,fun l=>by simpa using a l⟩
private def fa {R K : Type u} [gS R] [h4 K] {χ₀ : R →+* K}
 {d : ℕ} (C₉ : dL R K χ₀ d) (c : R) :
 dL (gs R) K (χ₀.comp (Polynomial.evalRingHom c)) (d+1):=by
 let u:gs R:=X-C c;have hu_monic:u.Monic:=Polynomial.monic_X_sub_C c
 have w:∀ p:gs R,p*u=0->p=0:=fun p I=>by by_contra J;exact hu_monic.mul_left_ne_zero J I
 have n:∀ p:gs R,p.eval c=0->∃ a,p=a*u:=fun p I=>by
  rcases Polynomial.dvd_iff_isRoot.2 I with⟨a,N⟩;exact⟨a,by rw[N,mul_comm]⟩
 let F:ℕ->ℕ | 0=>C₉.rk 0 | q+1=>C₉.rk q+C₉.rk (q+1)
 let b:∀ q,Fin (F (q+1))->Fin (F q)->gs R
  | 0=>addCases
   (fun i j=>if i=j then u else 0)
   (fun i j=>C (C₉.mat 0 i j))
  | q+1=>addCases
   (fun i=>addCases (fun j=>-C (C₉.mat q i j)) (fun j=>if i=j then u else 0))
   (fun i=>addCases (fun _=>0) (fun j=>C (C₉.mat (q+1) i j)))
 refine
  {
   rk:=F,
   rk_top:=by have:=C₉.rk_top;change 0<C₉.rk d+C₉.rk (d+1);omega
   rk_gt:=fun q O=>by
    cases q with
    | zero=>omega
    | succ q=>change C₉.rk q+C₉.rk (q+1)=0;rw[C₉.rk_gt q (by omega),C₉.rk_gt (q+1) (by omega)],
   mat:=b
   mat_aug:=fun q i j=>by
    cases q with
    | zero =>
     refine addCases (fun y=>?_) (fun z=>?_) i
     · simp only[b,addCases_left];split_ifs <;> simp[u]
     · simp[b,C₉.mat_aug]
    | succ q =>
     refine addCases (fun y=>?_) (fun z=>?_) i <;>
      refine addCases (fun s=>?_) (fun t=>?_) j
     · simp[b,C₉.mat_aug]
     · simp only[b,addCases_left,addCases_right];split_ifs <;> simp[u]
     · simp[b]
     · simp[b,C₉.mat_aug],
   comp_zero:=fun q i l=>by
    cases q with
    | zero =>
     rw[sum_univ_add];refine addCases (fun y=>?_) (fun z=>?_) i
     · simp[b,mul_ite,mul_comm u]
     · simp only[b,addCases_right,addCases_left,zero_mul,sum_const_zero,zero_add,←C.map_mul]
       rw[←map_sum C,C₉.comp_zero,map_zero]
    | succ q =>
     rw[sum_univ_add];refine addCases (fun y=>?_) (fun z=>?_) i <;>
      refine addCases (fun L=>?_) (fun M=>?_) l
     · simp only[b,addCases_left,addCases_right,mul_neg,neg_mul,neg_neg,
        mul_zero,sum_const_zero,add_zero,←C.map_mul]
       rw[←map_sum C,C₉.comp_zero,map_zero]
     · simp[b,mul_ite,mul_comm u]
     · simp[b]
     · simp only[b,addCases_right,addCases_left,zero_mul,sum_const_zero,zero_add,←C.map_mul]
       rw[←map_sum C,C₉.comp_zero,map_zero]
   exact_pos:=fun q v H=>by
    cases q with
    | zero =>
     let f:Fin (C₉.rk 0)->gs R:=fun j=>v (castAdd _ j)
     let g:Fin (C₉.rk 1)->gs R:=fun j=>v (natAdd _ j)
     have B:∀ l,f l*u+∑ j,g j*C (C₉.mat 0 j l)=0:=fun l=>by
      have D:=H l;rw[sum_univ_add] at D;simpa[b,f,g,mul_ite] using D
     have E:∀ l,∑ j,(g j).eval c*C₉.mat 0 j l=0:=fun l=>by
      have:=i0 (Polynomial.eval c) (B l);simpa[u,eval_finsetSum] using this
     rcases C₉.exact_pos 0 (fun j=>(g j).eval c) E with⟨k,m⟩
     have o:∀ j,∃ e,g j - ∑ i,C (k i) *C (C₉.mat 1 i j)=e*u:=fun j =>
      n _ (by simp[eval_finsetSum,m j])
     choose e h using o
     have r:∀ l,f l=∑ i,e i*(-C (C₉.mat 0 i l)):=fun l=>by
      apply eq_of_sub_eq_zero;apply w
      have A:(f l - ∑ i,e i*(-C (C₉.mat 0 i l)))*u =f l*u+∑ j,(e j*u)*C (C₉.mat 0 j l):=by
       rw[sub_mul,sub_eq_add_neg,sum_mul,←sum_neg_distrib]
       exact i0 (f l*u + ·) (sum_congr rfl fun j _=>by ring)
      rw[A];simp_rw [←h,sub_mul,sum_sub_distrib,sum_mul,mul_assoc]
      have G:∑ x,∑ i,C (k i) *(C (C₉.mat 1 i x)*C (C₉.mat 0 x l))=0:=by
       rw[sum_comm];refine sum_eq_zero fun i _=>?_
       rw[←mul_sum];simp_rw [←C.map_mul]
       rw[←map_sum C,C₉.comp_zero,map_zero,mul_zero]
      rw[G,sub_zero,B l]
     refine⟨addCases e (fun i=>C (k i)),fun j=>?_⟩
     refine addCases (fun s=>?_) (fun t=>?_) j
     · rw[sum_univ_add];simpa[b] using r s
     · rw[sum_univ_add]
       simp only[b,addCases_left,addCases_right,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
       exact eq_add_of_sub_eq (h t)
    | succ q =>
     let f:Fin (C₉.rk (q+1))->gs R:=fun j=>v (castAdd _ j)
     let g:Fin (C₉.rk (q+2))->gs R:=fun j=>v (natAdd _ j)
     have B:∀ l,f l*u+∑ j,g j*C (C₉.mat (q+1) j l)=0 :=fun l=>by
       have D:=H (natAdd _ l);rw[sum_univ_add] at D;simpa[b,f,g,mul_ite] using D
     have E:∀ l,∑ j,(g j).eval c*C₉.mat (q+1) j l=0:=fun l=>by
      have:=i0 (Polynomial.eval c) (B l);simpa[u,eval_finsetSum] using this
     rcases C₉.exact_pos (q+1) (fun j=>(g j).eval c) E with⟨k,m⟩
     have o:∀ j,∃ e,g j - ∑ i,C (k i) *C (C₉.mat (q+2) i j)=e*u:=fun j =>
      n _ (by simp[eval_finsetSum,m j])
     choose e h using o
     have r:∀ l,f l=∑ i,e i*(-C (C₉.mat (q+1) i l)):=fun l=>by
      apply eq_of_sub_eq_zero;apply w
      have A:(f l - ∑ i,e i*(-C (C₉.mat (q+1) i l)))*u =f l*u+∑ j,(e j*u)*C (C₉.mat (q+1) j l):=by
       rw[sub_mul,sub_eq_add_neg,sum_mul,←sum_neg_distrib]
       exact i0 (f l*u + ·) (sum_congr rfl fun j _=>by ring)
      rw[A];simp_rw [←h,sub_mul,sum_sub_distrib,sum_mul,mul_assoc]
      have G:∑ x,∑ i,C (k i) *(C (C₉.mat (q+2) i x)*C (C₉.mat (q+1) x l))=0:=by
       rw[sum_comm];refine sum_eq_zero fun i _=>?_
       rw[←mul_sum];simp_rw [←C.map_mul]
       rw[←map_sum C,C₉.comp_zero,map_zero,mul_zero]
      rw[G,sub_zero,B l]
     refine⟨addCases e (fun i=>C (k i)),fun j=>?_⟩
     refine addCases (fun s=>?_) (fun t=>?_) j
     · rw[sum_univ_add];simpa[b] using r s
     · rw[sum_univ_add]
       simp only[b,addCases_left,addCases_right,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
       exact eq_add_of_sub_eq (h t)
   exact_zero:=fun v H=>by
    rcases C₉.exact_zero (fun l=>(v l).eval c) H with⟨k,m⟩
    have o:∀ l,∃ e,v l-C ((v l).eval c)=e*u:=fun l =>n _ (by simp)
    choose e h using o;refine⟨addCases e (fun j=>C (k j)),fun l=>?_⟩
    rw[sum_univ_add]
    simp only[b,addCases_left,addCases_right,mul_ite,
     mul_zero,sum_ite_eq',mem_univ,if_true,←C.map_mul]
    rw[←map_sum C,←m l];exact eq_add_of_sub_eq (h l)}
private def f3 {R c K : Type u} [gS R] [gS c] [h4 K]
 {χ₀ : R →+* K} {a : c →+* K} {d : ℕ} (e : c ≃+* R)
 (b : χ₀.comp e.toRingHom = a) (C₉ : dL R K χ₀ d) : dL c K a d where
 rk:=C₉.rk
 rk_top:=C₉.rk_top
 rk_gt:=C₉.rk_gt
 mat q i j:=e.symm (C₉.mat q i j)
 mat_aug q i j:=by
  rw[←b,RingHom.comp_apply];change χ₀ (e (e.symm _))=0;rw[e.apply_symm_apply,C₉.mat_aug]
 comp_zero q i l:=e.injective (by simp[map_sum,map_mul,C₉.comp_zero])
 exact_pos q v f:=by
  rcases C₉.exact_pos q (fun j=>e (v j)) (fun l=>by
   simpa[map_sum,map_mul] using i0 e (f l)) with⟨u,g⟩
  exact⟨fun i=>e.symm (u i),fun j=>e.injective (by simp[map_sum,map_mul,g j])⟩
 exact_zero v f:=by
  rcases C₉.exact_zero (fun l=>e (v l)) (fun l=>by rw[←f l,←b];rfl) with⟨u,g⟩
  exact⟨fun j=>e.symm (u j),fun l=>e.injective (by simp[map_sum,map_mul,g l])⟩
private def eg (k : Type u) [h4 k] :
 ∀(d:ℕ) (c:Fin d->k), dL (gH (Fin d) k) k (eval c) d
 | 0,c=>f3 (isEmptyAlgEquiv k (Fin 0)).toRingEquiv
  (MvPolynomial.ringHom_ext (fun r=>by
   simpa using AlgEquiv.commutes (isEmptyAlgEquiv k (Fin 0)) r)
   fun i=>elim0 i) (f9 k)
 | d+1,c =>
  f3 (finSuccEquiv k d).toRingEquiv
   (MvPolynomial.ringHom_ext (fun r=>by
     change eval (tail c)
      (Polynomial.eval (MvPolynomial.C (c 0)) ((finSuccEquiv k d) (MvPolynomial.C r)))=_
     rw[show(finSuccEquiv k d) (MvPolynomial.C r) =C (MvPolynomial.C r) from by
       simpa using i0 (finSuccEquiv k d)
        (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R:=k) d) r).symm]
     simp)
    fun j=>Fin.cases
     (by
      change eval (tail c)
       (Polynomial.eval (MvPolynomial.C (c 0)) ((finSuccEquiv k d) (MvPolynomial.X 0)))=_
      rw[MvPolynomial.finSuccEquiv_X_zero];simp)
     (fun i=>by
      change eval (tail c)
       (Polynomial.eval (MvPolynomial.C (c 0)) ((finSuccEquiv k d) (MvPolynomial.X i.succ)))=_
      rw[MvPolynomial.finSuccEquiv_X_succ];simp[tail]) j)
   (fa (eg k d (tail c)) (MvPolynomial.C (c 0)))
private lemma dM {R K : Type u} [gS R] [h4 K] {g : R →+* K}
 {d : ℕ} (C₉ : dL R K g d) (σ : R →+* R) (ke : ∀ r, g (σ r) = 0 ↔ g r = 0) :
 ¬gD (au R σ) d:=by
 let χ:au R σ →+* K :={
   toFun:=fun z=>g (z.c 0),
   map_one':=by change g (Finsupp.single (0:ℕ) (1:R) 0)=1;simp,
   map_mul':=fun x y=>by
    have h0:(x*y).c 0=x.c 0*y.c 0:=by
     rw[dX];by_cases hx:0∈x.c.support <;> by_cases hy:0∈y.c.support
     · rw[sum_eq_single 0 (fun m _ hm=>sum_eq_zero fun n _ =>
        if_neg (by omega)) (fun h=>False.elim (h hx)),sum_eq_single 0 (fun n _ W=>if_neg (by omega))
         (fun h=>False.elim (h hy)),if_pos rfl,iterate_zero_apply]
     · rw[Finsupp.notMem_support_iff.1 hy,mul_zero]
       refine sum_eq_zero fun m _=>sum_eq_zero fun n W=>if_neg fun h=>?_
       have kl:n=0:=by omega
       exact hy (kl▸W)
     · rw[Finsupp.notMem_support_iff.1 hx,zero_mul]
       refine sum_eq_zero fun m hm=>sum_eq_zero fun n _=>if_neg fun h=>?_
       have kd:m=0:=by omega
       exact hx (kd▸hm)
     · rw[Finsupp.notMem_support_iff.1 hx,zero_mul]
       refine sum_eq_zero fun m hm=>sum_eq_zero fun n _=>if_neg fun h=>?_
       have kd:m=0:=by omega
       exact hx (kd▸hm)
    rw[h0,map_mul],
   map_zero':=map_zero g,
   map_add':=fun x y=>map_add g (x.c 0) (y.c 0)}
 have k:∀(z:au R σ) (r:R) (n:ℕ),(z*aG 0 r).c n=z.c n*r :=fun⟨z⟩ r n=>by
   induction z using induction_linear with
   | zero=>change((0:au R σ)*aG 0 r).c n=0*r;rw[zero_mul,zero_mul];rfl
   | add u v hu hv =>
    change(((⟨u⟩:au R σ)+(⟨v⟩:au R σ))*aG 0 r).c n=(u n+v n)*r
    rw[add_mul,add_mul];exact i1 (· + ·) hu hv
   | single m a =>
    change((aG m a:au R σ)*aG 0 r).c n=Finsupp.single m a n*r;rw[bg,add_zero,iterate_zero_apply]
    simp only[aG,single_apply];split_ifs <;> simp
 have V:∀(z:au R σ) (n:ℕ),(z*aG 1 1).c 0=0 ∧(z*aG 1 1).c (n+1)=σ (z.c n):=fun⟨z⟩ n=>by
  induction z using induction_linear with
  | zero =>
   change((0:au R σ)*aG 1 1).c 0=0∧((0:au R σ)*aG 1 1).c (n+1)=σ 0
   rw[zero_mul,σ.map_zero];exact⟨rfl,rfl⟩
  | add u v hu hv =>
   change(((⟨u⟩:au R σ)+(⟨v⟩:au R σ))*aG 1 1).c 0=0 ∧
    (((⟨u⟩:au R σ)+(⟨v⟩:au R σ))*aG 1 1).c (n+1)=σ (u n+v n)
   rw[add_mul,σ.map_add]
   exact⟨by
    change((⟨u⟩:au R σ)*aG 1 1).c 0+((⟨v⟩:au R σ)*aG 1 1).c 0=0;rw[hu.1,hv.1,add_zero],
    by
     change((⟨u⟩:au R σ)*aG 1 1).c (n+1)+((⟨v⟩:au R σ)*aG 1 1).c (n+1)=σ (u n)+σ (v n)
     exact i1 (· + ·) hu.2 hv.2⟩
  | single m a =>
   change((aG m a:au R σ)*aG 1 1).c 0=0 ∧((aG m a:au R σ)*aG 1 1).c (n+1)=σ (Finsupp.single m a n)
   rw[bg,iterate_one,mul_one];refine⟨by simp[aG],?_⟩
   simp only[aG,single_apply,Nat.add_right_cancel_iff];split_ifs <;> simp
 have kz:∀ z:au R σ,χ z=g (z.c 0):=fun _=>rfl
 have Q:∀(q:ℕ) (A:Fin (C₉.rk q)->Fin (C₉.rk q)->au R σ),(∀ j l,(A j l).c 0=0) ->(match q with
   | 0=>∀(i:Fin (C₉.rk 1)) (l:Fin (C₉.rk 0)) (n:ℕ),g ((∑ j,aG 0 (C₉.mat 0 i j)*A j l).c n)=0
   | q'+1=>∀(i:Fin (C₉.rk (q'+2))) (m:Fin (C₉.rk q')),
    ∑ l',(∑ j,aG 0 (C₉.mat (q'+1) i j)*A j l')*aG 0 (C₉.mat q' l' m)=0) ->
  ∃ ψ:Fin (C₉.rk (q+1))->Fin (C₉.rk (q+1))->au R σ,(∀ i j,(ψ i j).c 0=0) ∧
   ∀ i l,∑ j,ψ i j*aG 0 (C₉.mat q j l)=∑ j,aG 0 (C₉.mat q i j)*A j l:=by
  classical
  intro q A k5 kc
  have kj:∀ i:Fin (C₉.rk (q+1)),∃ k7:Fin (C₉.rk (q+1))->au R σ,(∀ j,(k7 j).c 0=0) ∧
   ∀ l,∑ j,k7 j*aG 0 (C₉.mat q j l)=∑ j,aG 0 (C₉.mat q i j)*A j l:=fun i=>by
   let b:Fin (C₉.rk q)->au R σ:=fun l=>∑ j,aG 0 (C₉.mat q i j)*A j l
   let S:gI ℕ:=Finset.univ.biUnion fun l=>(b l).c.support
   have ky:∀ l,(b l).c 0=0:=fun l=>by
    dsimp only[b];rw[c0];refine sum_eq_zero fun j _=>?_
    rw[dX];refine sum_eq_zero fun m _=>sum_eq_zero fun n W=>?_
    split_ifs with kC
    · have kl:n=0:=by omega
      exact False.elim ((Finsupp.mem_support_iff.1 W) (kl▸k5 j l))
    · rfl
   have k0:∀ n:ℕ,∃ w:Fin (C₉.rk (q+1))->R,
    (n=0∨n∉S->w=0)∧∀ l,(b l).c n=∑ j,w j*C₉.mat q j l:=fun n=>by
    by_cases W:n=0∨n∉S
    · refine⟨0,fun _=>rfl,fun l=>?_⟩
      simp only[Pi.zero_apply,zero_mul,sum_const_zero];rcases W with rfl | kA
      · exact ky l
      · exact Finsupp.notMem_support_iff.1 fun h =>kA (Finset.mem_biUnion.2 ⟨l,mem_univ l,h⟩)
    · cases q with
       | zero =>
        rcases C₉.exact_zero (fun l=>(b l).c n) (fun l=>kc i l n) with⟨w,U⟩
        exact⟨w,fun h=>False.elim (W h),U⟩
       | succ q' =>
        have ka:∀ m,∑ l,(b l).c n*C₉.mat q' l m=0:=fun m=>by
         have:=i0 (fun z:au R σ=>z.c n) (kc i m);rw[c0] at this
         exact(sum_congr rfl fun l _=>(k _ _ _).symm).trans this
        rcases C₉.exact_pos q' (fun l=>(b l).c n) ka with⟨w,U⟩
        exact⟨w,fun h=>False.elim (W h),U⟩
   choose w U using k0
   let k7:Fin (C₉.rk (q+1))->au R σ:=fun j =>
    ⟨onFinset S (fun n=>w n j) fun n W=>by
     by_contra hS;exact W (congrFun ((U n).1 (Or.inr hS)) j)⟩
   refine⟨k7,fun j=>congrFun ((U 0).1 (Or.inl rfl)) j,fun l=>cG fun n=>?_⟩
   rw[c0];exact(sum_congr rfl fun j _=>k (k7 j) _ n).trans ((U n).2 l).symm
  choose ψ kt using kj;exact⟨ψ,fun i=>(kt i).1,fun i=>(kt i).2⟩
 have J:=Q;clear Q;have kk:((aG 1 1:au R σ).c 0)=0:=by simp[aG]
 have k9:∃ A:∀ q,Fin (C₉.rk q)->Fin (C₉.rk q)->au R σ,(∀ q j l,(A q j l).c 0=0) ∧
  (∀ j l,A 0 j l=if j=l then aG 1 1 else 0) ∧
  ∀ q i l,∑ j,A (q+1) i j*aG 0 (C₉.mat q j l) = ∑ j,aG 0 (C₉.mat q i j)*A q j l:=by
  have kv:∀ N:ℕ,∃ A:∀ q,Fin (C₉.rk q)->Fin (C₉.rk q)->au R σ,(∀ q≤N,∀ j l,(A q j l).c 0=0) ∧
   (∀ j l,A 0 j l=if j=l then aG 1 1 else 0) ∧
   ∀ q<N,∀ i l,∑ j,A (q+1) i j*aG 0 (C₉.mat q j l) = ∑ j,aG 0 (C₉.mat q i j)*A q j l:=fun N=>by
   induction N with
   | zero =>
    exact⟨fun q j l=>if q=0 then (if j=l then aG 1 1 else 0) else 0,fun q hq j l=>by
      cases Nat.le_zero.1 hq;dsimp only[↓reduceIte];by_cases ko:j=l
      · rw[if_pos ko];exact kk
      · rw[if_neg ko];rfl,
     fun _ _=>rfl,fun _ hq=>by omega⟩
   | succ N ih =>
    rcases ih with⟨A,h0,hz,hc⟩
    have km:∃ ψ:Fin (C₉.rk (N+1))->Fin (C₉.rk (N+1))->au R σ,(∀ i j,(ψ i j).c 0=0) ∧
     ∀ i l,∑ j,ψ i j*aG 0 (C₉.mat N j l)=∑ j,aG 0 (C₉.mat N i j)*A N j l:=by
     cases N with
     | zero =>
      refine J 0 (A 0) (h0 0 (zero_le 0)) fun i l n=>?_
      simp only[hz,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,bg,zero_add,iterate_one,mul_one]
      dsimp only[aG];rw[single_apply];split_ifs
      · exact(ke _).2 (C₉.mat_aug 0 i l)
      · exact map_zero g
     | succ M =>
      refine J (M+1) (A (M+1)) (h0 (M+1) (le_refl _)) fun i m=>?_
      have k8:∑ l',(∑ j,aG 0 (C₉.mat (M+1) i j)*A (M+1) j l') *aG 0 (C₉.mat M l' m) =
       ∑ l',aG 0 (∑ j,C₉.mat (M+1) i j*C₉.mat M j l')*A M l' m:=by
       simp_rw [sum_mul,mul_assoc];rw[sum_comm]
       simp_rw [←mul_sum,hc M (lt_succ_self M),mul_sum,←mul_assoc]
       rw[sum_comm];refine sum_congr rfl fun l' _=>?_
       rw[←sum_mul];congr 1
       induction (Finset.univ:gI (Fin (C₉.rk (M+1)))) using
        induction_on with
       | empty=>exact(c8 0).symm
       | insert j s hj ihs =>rw[iu hj,iu hj,e0,ihs,bg,zero_add,iterate_zero_apply]
      rw[k8];exact sum_eq_zero fun l' _=>by rw[C₉.comp_zero,c8,zero_mul]
    rcases km with⟨ψ,kp,ku⟩
    let kg:∀ q,Fin (C₉.rk q)->Fin (C₉.rk q)->au R σ :=fun q=>if h:q=N+1 then h▸ψ else A q
    have k4:kg (N+1)=ψ:=dif_pos rfl;have F:∀ q,q≠N+1->kg q=A q:=fun q hq=>dif_neg hq
    refine⟨kg,fun q hq j l=>?_,fun j l=>by rw[F 0 (zero_ne_add_one N),hz],fun q hq i l=>?_⟩
    · by_cases he:q=N+1
      · subst he;rw[k4];exact kp j l
      · rw[F q he];exact h0 q (by omega) j l
    · by_cases he:q=N
      · subst he;rw[k4,F q (Nat.ne_of_lt (lt_succ_self q))];exact ku i l
      · rw[F (q+1) (by omega),F q (by omega)];exact hc q (by omega) i l
  rcases kv (d+1) with⟨A,h0,hz,hc⟩
  refine⟨A,fun q j l=>?_,hz,fun q i l=>?_⟩
  · by_cases hq:q≤d+1
    · exact h0 q hq j l
    · exact elim0 (C₉.rk_gt q (by omega)▸j)
  · by_cases hq:q<d+1
    · exact hc q hq i l
    · exact elim0 (C₉.rk_gt (q+1) (by omega)▸i)
 rcases k9 with⟨A,k5,G,B⟩
 let ki:ℕ->ℕ | 0=>C₉.rk 0 | q+1=>C₉.rk q+C₉.rk (q+1)
 let e:∀ q,Fin (ki (q+1))->Fin (ki q)->au R σ
  | 0=>addCases (A 0) (fun i j=>aG 0 (C₉.mat 0 i j))
  | q+1=>addCases
   (fun i=>addCases (fun j=>-aG 0 (C₉.mat q i j)) (A (q+1) i))
   (fun i=>addCases (fun _=>0) (fun j=>aG 0 (C₉.mat (q+1) i j)))
 have k6:∀ a b:R,(aG 0 (a+b):au R σ)=aG 0 a+aG 0 b:=e0 0
 have H:∀{ι:Type} (s:gI ι) (f:ι->R),(aG 0 (∑ i∈s,f i):au R σ)=∑ i∈s,aG 0 (f i):=fun s f=>by
  classical
  induction s using induction_on with
  | empty=>exact c8 0
  | insert i s hi ih=>rw[iu hi,iu hi,k6,ih]
 have P:∀ r:R,((aG 0 r:au R σ).c 0)=r:=fun r=>by simp[aG]
 have D:∀ q (v:Fin (C₉.rk (q+1))->au R σ),(∀ l,∑ j,v j*aG 0 (C₉.mat q j l)=0) ->
  ∃ u:Fin (C₉.rk (q+2))->au R σ,∀ j,v j=∑ i,u i*aG 0 (C₉.mat (q+1) i j):=by
  classical
  intro q v hv;let S:gI ℕ:=Finset.univ.biUnion fun j=>(v j).c.support
  have k0:∀ n:ℕ,∃ w:Fin (C₉.rk (q+2))->R,
   (n∉S->w=0)∧∀ j,(v j).c n=∑ i,w i*C₉.mat (q+1) i j:=fun n=>by
   by_cases W:n∈S
   · rcases C₉.exact_pos q (fun j=>(v j).c n) (fun l=>by
      have:=i0 (fun z:au R σ=>z.c n) (hv l);rw[c0] at this
      exact(sum_congr rfl fun j _=>(k _ _ _).symm).trans this) with⟨w,U⟩
     exact⟨w,fun h=>False.elim (h W),U⟩
   · exact⟨0,fun _=>rfl,fun j=>by
      simpa using Finsupp.notMem_support_iff.1 fun h =>
       W (Finset.mem_biUnion.2 ⟨j,mem_univ j,h⟩)⟩
  choose w U using k0
  refine⟨fun i=>⟨onFinset S (fun n=>w n i) fun n W=>by
   by_contra hS;exact W (congrFun ((U n).1 hS) i)⟩,fun j=>cG fun n=>?_⟩
  rw[c0];refine((U n).2 j).trans (sum_congr rfl fun i _=>?_);rw[k];rfl
 have k2:∀ v:Fin (C₉.rk 0)->au R σ,(∀ l n,g ((v l).c n)=0) ->
  ∃ u:Fin (C₉.rk 1)->au R σ,∀ l,v l=∑ j,u j*aG 0 (C₉.mat 0 j l):=by
  classical
  intro v hv;let S:gI ℕ:=Finset.univ.biUnion fun l=>(v l).c.support
  have k0:∀ n:ℕ,∃ w:Fin (C₉.rk 1)->R,(n∉S->w=0)∧∀ l,(v l).c n=∑ j,w j*C₉.mat 0 j l:=fun n=>by
   by_cases W:n∈S
   · rcases C₉.exact_zero (fun l=>(v l).c n) (fun l=>hv l n) with⟨w,U⟩
     exact⟨w,fun h=>False.elim (h W),U⟩
   · exact⟨0,fun _=>rfl,fun l=>by
      simpa using Finsupp.notMem_support_iff.1 fun h =>
       W (Finset.mem_biUnion.2 ⟨l,mem_univ l,h⟩)⟩
  choose w U using k0
  refine⟨fun j=>⟨onFinset S (fun n=>w n j) fun n W=>by
   by_contra hS;exact W (congrFun ((U n).1 hS) j)⟩,fun l=>cG fun n=>?_⟩
  rw[c0];refine((U n).2 l).trans (sum_congr rfl fun j _=>?_);rw[k];rfl
 refine cc χ d ki e
  (by have:=C₉.rk_top;change 0<C₉.rk d+C₉.rk (d+1);omega)
  (fun q _ i j=>by
   rw[kz];cases q with
   | zero =>
    refine addCases (fun o=>?_) (fun L=>?_) i
    · simp only[e,addCases_left,k5,map_zero]
    · simp only[e,addCases_right,P,C₉.mat_aug]
   | succ q =>
    refine addCases (fun o=>?_) (fun L=>?_) i <;>
     refine addCases (fun Z=>?_) (fun I=>?_) j
    · simp only[e,addCases_left];change g (-(aG 0 (C₉.mat q o Z):au R σ).c 0)=0
      rw[P,map_neg,C₉.mat_aug,neg_zero]
    · simp only[e,addCases_left,addCases_right,k5,map_zero]
    · simp only[e,addCases_right,addCases_left];exact map_zero g
    · simp only[e,addCases_right,P,C₉.mat_aug])
  (fun q _ i l=>by
   cases q with
   | zero =>
    rw[sum_univ_add];refine addCases (fun o=>?_) (fun L=>?_) i
    · simp only[e,addCases_left,addCases_right,neg_mul,sum_neg_distrib];rw[B 0 o l,neg_add_cancel]
    · simp only[e,addCases_right,addCases_left,zero_mul,
       sum_const_zero,zero_add];simp_rw [bg,zero_add,
       iterate_zero_apply];rw[←H,C₉.comp_zero,c8]
   | succ q =>
    rw[sum_univ_add];refine addCases (fun o=>?_) (fun L=>?_) i <;>
     refine addCases (fun kB=>?_) (fun kr=>?_) l
    · simp only[e,addCases_left,addCases_right,mul_neg,neg_mul,neg_neg,
       mul_zero,sum_const_zero,add_zero];simp_rw [bg,zero_add,
       iterate_zero_apply];rw[←H,C₉.comp_zero,c8]
    · simp only[e,addCases_left,addCases_right,neg_mul,
       sum_neg_distrib];rw[B (q+1) o kr,neg_add_cancel]
    · simp[e]
    · simp only[e,addCases_right,addCases_left,zero_mul,
       sum_const_zero,zero_add];simp_rw [bg,zero_add,
       iterate_zero_apply];rw[←H,C₉.comp_zero,c8])
  (fun q _ v hv=>by
   cases q with
   | zero =>
    let p:Fin (C₉.rk 0)->au R σ:=fun j=>v (castAdd _ j)
    let t:Fin (C₉.rk 1)->au R σ:=fun j=>v (natAdd _ j)
    have kq:∀ l,p l*aG 1 1+∑ j,t j*aG 0 (C₉.mat 0 j l)=0:=fun l=>by
     have Y:=hv l;rw[sum_univ_add] at Y;simpa[e,p,t,G,mul_ite] using Y
    have k3:∀ l n,g ((p l).c n)=0:=fun l n=>by
     have h0:((p l*aG 1 1:au R σ).c (n+1) +(∑ j,t j*aG 0 (C₉.mat 0 j l):au R σ).c (n+1))=0 :=
      i0 (fun z:au R σ=>z.c (n+1)) (kq l)
     have kw:=i0 g h0
     rw[(V (p l) n).2,c0,map_add,map_sum,map_zero,sum_eq_zero fun j _=>by
       rw[k,map_mul,C₉.mat_aug,mul_zero],add_zero] at kw
     exact(ke _).1 kw
    rcases k2 p k3 with⟨O,T⟩
    have E:∀ l,∑ j,(t j+∑ i,O i*A 1 i j)*aG 0 (C₉.mat 0 j l)=0 :=fun l=>by
      simp only[add_mul,iv,sum_mul,mul_assoc]
      have k8:∑ x,∑ i,O i*(A 1 i x*aG 0 (C₉.mat 0 x l)) =p l*aG 1 1:=by
       rw[sum_comm]
       simp_rw [←mul_sum,B 0,G,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,←mul_assoc,←sum_mul]
       rw[←T l]
      rw[k8,add_comm];exact kq l
    rcases D 0 _ E with⟨kb,k1⟩
    refine⟨addCases (-O) kb,fun j=>addCases (fun Z=>?_) (fun I=>?_) j⟩
    · rw[sum_univ_add]
      simp only[e,addCases_left,addCases_right,Pi.neg_apply,mul_neg,
       neg_mul,neg_neg,mul_zero,sum_const_zero,add_zero]
      exact T Z
    · rw[sum_univ_add]
      simp only[e,addCases_left,addCases_right,Pi.neg_apply,neg_mul,sum_neg_distrib]
      rw[←k1 I,add_comm (t I)];exact(neg_add_cancel_left _ (t I)).symm
   | succ q =>
    let p:Fin (C₉.rk (q+1))->au R σ:=fun j=>v (castAdd _ j)
    let t:Fin (C₉.rk (q+2))->au R σ:=fun j=>v (natAdd _ j)
    have h1:∀ l,∑ j,p j*aG 0 (C₉.mat q j l)=0:=fun l=>by
     have Y:=hv (castAdd _ l);rw[sum_univ_add] at Y
     simp only[e,addCases_left,addCases_right,mul_neg,
      sum_neg_distrib,mul_zero,sum_const_zero,add_zero,
      neg_eq_zero] at Y
     exact Y
    have h2:∀ l,∑ j,p j*A (q+1) j l+∑ j,t j*aG 0 (C₉.mat (q+1) j l)=0 :=fun l=>by
      have Y:=hv (natAdd _ l);rw[sum_univ_add] at Y;simpa[e,p,t] using Y
    rcases D q p h1 with⟨O,T⟩
    have E:∀ l,∑ j,(t j+∑ i,O i*A (q+2) i j) *aG 0 (C₉.mat (q+1) j l)=0:=fun l=>by
     simp only[add_mul,iv,sum_mul,mul_assoc]
     have k8:∑ x,∑ i,O i*(A (q+2) i x*aG 0 (C₉.mat (q+1) x l)) = ∑ j,p j*A (q+1) j l:=by
      rw[sum_comm];simp_rw [←mul_sum,B (q+1),mul_sum,←mul_assoc]
      rw[sum_comm];simp_rw [←sum_mul,←T]
     rw[k8,add_comm];exact h2 l
    rcases D (q+1) _ E with⟨kb,k1⟩
    refine⟨addCases (-O) kb,fun j=>addCases (fun Z=>?_) (fun I=>?_) j⟩
    · rw[sum_univ_add]
      simp only[e,addCases_left,addCases_right,Pi.neg_apply,mul_neg,
       neg_mul,neg_neg,mul_zero,sum_const_zero,add_zero]
      exact T Z
    · rw[sum_univ_add]
      simp only[e,addCases_left,addCases_right,Pi.neg_apply,neg_mul,sum_neg_distrib]
      rw[←k1 I,add_comm (t I)];exact(neg_add_cancel_left _ (t I)).symm)
  fun u hu=>by
   have h0:C₉.rk (d+1)=0:=C₉.rk_gt (d+1) (lt_succ_self d)
   cases d with
   | zero =>
    funext i;refine addCases (fun o=>cG fun n=>?_) (fun L=>elim0 (h0▸L)) i
    have kn:u (castAdd _ o)*aG 1 1=0:=by
     have kf:=hu o;rw[sum_univ_add] at kf
     rw[sum_eq_zero (s:=(Finset.univ:gI (Fin (C₉.rk 1)))) fun x _=>elim0 (h0▸x),add_zero] at kf
     simpa[e,G,mul_ite] using kf
    have ks:(u (castAdd _ o)*aG 1 1:au R σ).c (n+1)=0 :=i0 (fun z:au R σ=>z.c (n+1)) kn
    rw[(V _ n).2] at ks;rcases C₉.exact_zero (fun _=>(u (castAdd _ o)).c n)
     (fun _=>(ke _).1 (by rw[ks];exact map_zero g)) with⟨w,U⟩
    rw[U o];exact sum_eq_zero fun x _=>elim0 (h0▸x)
   | succ d =>
    have ka:∀ l,∑ i:Fin (C₉.rk (d+1)),u (castAdd _ i)*aG 0 (C₉.mat d i l)=0:=fun l=>by
     have kh:=hu (castAdd _ l);rw[sum_univ_add] at kh
     simp only[e,addCases_left,addCases_right,mul_neg,
      sum_neg_distrib,mul_zero,sum_const_zero,add_zero,
      neg_eq_zero] at kh
     exact kh
    rcases D d (fun i=>u (castAdd _ i)) ka with⟨w,U⟩
    have kx:C₉.rk (d+2)=0:=C₉.rk_gt (d+2) (by omega)
    funext i;refine addCases (fun o=>?_) (fun L=>elim0 (h0▸L)) i
    rw[U o];exact sum_eq_zero fun x _=>elim0 (kx▸x)
private lemma dD {R K : Type u} [gS R] [h4 K] {e : R →+* K}
 {d : ℕ} (C₉ : dL R K e d) (σ : R →+* R) (ka : ∀ r, e r = 0 → e (σ r) = 0) :
 ¬gK (au R σ) d:=by
 let T:=au R σ
 let χ:Tᵐᵒᵖ →+* Kᵐᵒᵖ :={
   toFun:=fun z=>op (e (z.unop.c 0)),
   map_one':=i2 (by
    change e (Finsupp.single (0:ℕ) (1:R) 0)=1;simp),
   map_mul':=fun x y=>i2 (by
    change e ((y.unop*x.unop).c 0)=e (y.unop.c 0)*e (x.unop.c 0)
    have h0:(y.unop*x.unop).c 0=y.unop.c 0*x.unop.c 0:=by
     rw[dX];by_cases hy:0∈y.unop.c.support <;> by_cases hx:0∈x.unop.c.support
     · rw[sum_eq_single 0 (fun m _ hm=>sum_eq_zero fun n _ =>
        if_neg (by omega)) (fun h=>False.elim (h hy)),
        sum_eq_single 0 (fun n _ hn=>if_neg (by omega))
         (fun h=>False.elim (h hx)),if_pos rfl,iterate_zero_apply]
     · rw[Finsupp.notMem_support_iff.1 hx,mul_zero]
       refine sum_eq_zero fun m _=>sum_eq_zero fun n hn=>if_neg fun h=>?_
       have kc:n=0:=by omega
       exact hx (kc▸hn)
     · rw[Finsupp.notMem_support_iff.1 hy,zero_mul]
       refine sum_eq_zero fun m hm=>sum_eq_zero fun n _=>if_neg fun h=>?_
       have k2:m=0:=by omega
       exact hy (k2▸hm)
     · rw[Finsupp.notMem_support_iff.1 hy,zero_mul]
       refine sum_eq_zero fun m hm=>sum_eq_zero fun n _=>if_neg fun h=>?_
       have k2:m=0:=by omega
       exact hy (k2▸hm)
    rw[h0,map_mul]),
   map_zero':=i2 (map_zero e),
   map_add':=fun x y=>i2 (map_add e _ _)}
 have t:∀(r:R) (z:T) (n:ℕ),(aG 0 r*z).c n=σ^[n] r*z.c n :=fun r ⟨z⟩ n=>by
   induction z using induction_linear with
   | zero=>change(aG 0 r*(0:T)).c n=_;rw[mul_zero];exact(mul_zero _).symm
   | add u v hu hv =>
    change(aG 0 r*(⟨u⟩+⟨v⟩)).c n=σ^[n] r*(u n+v n);rw[mul_add,mul_add];exact i1 (· + ·) hu hv
   | single m b =>
    change(aG 0 r*aG m b).c n=σ^[n] r*Finsupp.single m b n
    rw[bg,zero_add];simp only[aG,single_apply];split_ifs with h
    · subst h;rfl
    · rw[mul_zero]
 let G:T->T:=fun z =>
  ⟨onFinset (z.c.support.image Nat.pred) (fun n=>z.c (n+1)) fun n hn =>
   Finset.mem_image.2 ⟨n+1,Finsupp.mem_support_iff.2 hn,rfl⟩⟩
 have W:∀(z:T) (n:ℕ),(G z).c n=z.c (n+1):=fun _ _=>rfl
 have M:∀ z:T,z.c 0=0->aG 1 1*G z=z:=fun z k9=>cG fun n=>by
  cases n with
  | zero=>rw[e1,k9]
  | succ n=>rw[ep,W]
 let k5:ℕ->ℕ | 0=>C₉.rk 0 | q+1=>C₉.rk q+C₉.rk (q+1);let opS:R->Tᵐᵒᵖ:=fun r=>op (aG 0 r)
 let opT:Tᵐᵒᵖ:=op (aG 1 1)
 let o:∀ q,Fin (k5 (q+1))->Fin (k5 q)->Tᵐᵒᵖ
  | 0=>addCases
   (fun i j=>if i=j then opT else 0)
   (fun i j=>opS (C₉.mat 0 i j))
  | q+1=>addCases
   (fun i=>addCases (fun j=>-opS (σ (C₉.mat q i j))) (fun j=>if i=j then opT else 0))
   (fun i=>addCases (fun _=>0) (fun j=>opS (C₉.mat (q+1) i j)))
 have H:∀ a b:R,opS a*opS b=opS (b*a):=fun a b =>i2 (by change aG 0 b*aG 0 a=aG 0 (b*a);rw[bg];rfl)
 have I:∀{ι:Type} (s:gI ι) (f:ι->R),∑ i∈s,opS (f i)=opS (∑ i∈s,f i):=fun s f=>by
  classical
  induction s using induction_on with
  | empty=>exact i2 (c8 0).symm
  | insert i s hi ih =>rw[iu hi,iu hi,ih];exact i2 (e0 0 _ _).symm
 have J:∀ r:R,opS (σ r)*opT=opT*opS r:=fun r =>
  i2 (by
   change aG 1 1*aG 0 (σ r)=aG 0 r*aG 1 1
   rw[bg,bg,add_zero,zero_add,iterate_zero_apply,iterate_one,one_mul,mul_one])
 have F:∀ r:R,((aG 0 r:T).c 0)=r:=fun r=>by simp[aG]
 have P:((aG 1 1:T).c 0)=0:=by simp[aG]
 have kb:∀ z:Tᵐᵒᵖ,(χ z).unop=e (z.unop.c 0):=fun _=>rfl;have Q:opS 0=0:=i2 (c8 0);refine cc χ d k5 o
  (by have:=C₉.rk_top;change 0<C₉.rk d+C₉.rk (d+1);omega)
  (fun q _ i j=>i2 (by
   rw[kb,unop_zero]
   cases q with
   | zero =>
    refine addCases (fun D=>?_) (fun O=>?_) i
    · simp only[o,addCases_left];split_ifs
      · exact(i0 e P).trans (map_zero e)
      · exact map_zero e
    · simp only[o,addCases_right,opS,unop_op,F,C₉.mat_aug]
   | succ q =>
    refine addCases (fun D=>?_) (fun O=>?_) i <;>
     refine addCases (fun A=>?_) (fun E=>?_) j
    · simp only[o,addCases_left,opS];change e (-(aG 0 (σ (C₉.mat q D A)):T).c 0)=0
      rw[F,map_neg,ka _ (C₉.mat_aug q D A),neg_zero]
    · simp only[o,addCases_left,addCases_right];split_ifs
      · exact(i0 e P).trans (map_zero e)
      · exact map_zero e
    · simp only[o,addCases_right,addCases_left];exact map_zero e
    · simp only[o,addCases_right,opS,unop_op,F,C₉.mat_aug]))
  (fun q _ i l=>by
   cases q with
   | zero =>
    rw[sum_univ_add];refine addCases (fun D=>?_) (fun O=>?_) i
    · simp only[o,addCases_left,addCases_right,mul_ite,ite_mul,mul_zero,
       zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
      rw[neg_mul,J,neg_add_cancel]
    · simp only[o,addCases_right,addCases_left,zero_mul,sum_const_zero,zero_add,H,I]
      simp_rw [mul_comm (C₉.mat 0 _ l)];rw[C₉.comp_zero,Q]
   | succ q =>
    rw[sum_univ_add];refine addCases (fun D=>?_) (fun O=>?_) i <;>
     refine addCases (fun Y=>?_) (fun k8=>?_) l
    · simp only[o,addCases_left,addCases_right,mul_zero,sum_const_zero,add_zero]
      have Z:∑ x,(-opS (σ (C₉.mat (q+1) D x)))*(-opS (σ (C₉.mat q x Y))) =
       opS (σ (∑ x,C₉.mat (q+1) D x*C₉.mat q x Y)):=by
       rw[map_sum σ,←I Finset.univ (fun x=>σ (C₉.mat (q+1) D x*C₉.mat q x Y))]
       refine sum_congr rfl fun x _=>?_
       rw[neg_mul_neg,H,←map_mul,mul_comm]
      rw[Z,C₉.comp_zero,map_zero,Q]
    · simp only[o,addCases_left,addCases_right,mul_ite,ite_mul,mul_zero,
       zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
      rw[neg_mul,J,neg_add_cancel]
    · simp[o]
    · simp only[o,addCases_right,addCases_left,zero_mul,sum_const_zero,zero_add,H,I]
      simp_rw [mul_comm (C₉.mat (q+1) _ k8)];rw[C₉.comp_zero,Q])
  (fun q _ v hv=>by
   have p:∀{ι:Type} (s:gI ι) (f:ι->Tᵐᵒᵖ),(∑ x∈s,f x).unop=∑ x∈s,(f x).unop:=fun s f=>by
    classical
    induction s using induction_on with
    | empty=>rfl
    | insert x s hx ih=>rw[iu hx,iu hx,unop_add,ih]
   cases q with
   | zero =>
    let B:Fin (C₉.rk 0)->T:=fun j=>(v (castAdd _ j)).unop
    let g:Fin (C₉.rk 1)->T:=fun j=>(v (natAdd _ j)).unop
    have k0:∀ l,aG 1 1*B l+∑ j,aG 0 (C₉.mat 0 j l)*g j=0:=fun l=>by
     have k1:=hv l;rw[sum_univ_add] at k1;have:=i0 unop k1;simpa[o,opS,opT,p,B,g,mul_ite] using this
    have k6:∀ l,∑ j,(g j).c 0*C₉.mat 0 j l=0:=fun l=>by
     have:=i0 (fun z:T=>z.c 0) (k0 l)
     change(aG 1 1*B l).c 0+(∑ j,aG 0 (C₉.mat 0 j l)*g j).c 0=0 at this;rw[e1,zero_add,c0] at this
     simpa[t,mul_comm] using this
    rcases C₉.exact_pos 0 (fun j=>(g j).c 0) k6 with⟨w,U⟩
    let L:Fin (C₉.rk 1)->T:=fun j=>g j - ∑ i,aG 0 (C₉.mat 1 i j)*aG 0 (w i)
    have N:∀ j,(L j).c 0=0:=fun j=>by
     change(g j).c 0-(∑ i,aG 0 (C₉.mat 1 i j)*aG 0 (w i)).c 0=0
     rw[c0,show(∑ i,(aG 0 (C₉.mat 1 i j)*aG 0 (w i):T).c 0) =
      ∑ i,w i*C₉.mat 1 i j from sum_congr rfl fun i _=>by
       rw[bg,zero_add,iterate_zero_apply,F,mul_comm],
      ←U j,sub_self]
    let k:Fin (C₉.rk 1)->T:=fun j=>G (L j)
    have V:∀ l,B l=-∑ j,aG 0 (σ (C₉.mat 0 j l))*k j:=fun l=>cG fun n=>by
     have hc:=i0 (fun z:T=>z.c (n+1)) (k0 l);change(aG 1 1*B l).c (n+1)+_ = 0 at hc;rw[ep,c0] at hc
     have k3:∀ j,(k j).c n=(g j).c (n+1):=fun j=>by
      change(g j).c (n+1)-(∑ i,aG 0 (C₉.mat 1 i j)*aG 0 (w i)).c (n+1)=_
      rw[c0,sum_eq_zero fun i _=>by
       rw[bg,zero_add];simp[aG],sub_zero]
     change(B l).c n=-(∑ j,aG 0 (σ (C₉.mat 0 j l))*k j).c n
     have k4:(∑ j,aG 0 (σ (C₉.mat 0 j l))*k j).c n = ∑ j,(aG 0 (C₉.mat 0 j l)*g j).c (n+1):=by
      rw[c0];refine sum_congr rfl fun j _=>?_
      rw[t,t,k3,←iterate_succ_apply σ n]
     rw[k4];exact eq_neg_of_add_eq_zero_left hc
    refine⟨addCases (fun j=>op (k j)) (fun i=>opS (w i)),fun j=>i2
      (addCases (fun A=>?_) (fun E=>?_) j)⟩
    · rw[sum_univ_add]
      simp only[o,opS,addCases_left,addCases_right,mul_zero,sum_const_zero,add_zero]
      have k7:(∑ x,op (k x)*-op (aG 0 (σ (C₉.mat 0 x A)))).unop
        = -(∑ x,aG 0 (σ (C₉.mat 0 x A))*k x):=by
       have hm:∀ x,op (k x)*-op (aG 0 (σ (C₉.mat 0 x A))) =
        -op (aG 0 (σ (C₉.mat 0 x A))*k x):=fun x=>by
        rw[mul_neg];exact i0 Neg.neg rfl
       rw[sum_congr rfl fun x _=>hm x,sum_neg_distrib,unop_neg,p]
       rfl
      rw[k7];exact V A
    · rw[sum_univ_add]
      simp only[o,opS,opT,addCases_left,addCases_right,mul_ite,
       mul_zero,sum_ite_eq',mem_univ,if_true,unop_add,
       p]
      change g E=aG 1 1*k E+∑ i,aG 0 (C₉.mat 1 i E)*aG 0 (w i)
      rw[M (L E) (N E)];exact(sub_add_cancel _ _).symm
   | succ q =>
    let B:Fin (C₉.rk (q+1))->T:=fun j=>(v (castAdd _ j)).unop
    let g:Fin (C₉.rk (q+2))->T:=fun j=>(v (natAdd _ j)).unop
    have k0:∀ l,aG 1 1*B l+∑ j,aG 0 (C₉.mat (q+1) j l)*g j=0:=fun l=>by
     have k1:=hv (natAdd _ l);rw[sum_univ_add] at k1;have:=i0 unop k1
     simpa[o,opS,opT,p,B,g,mul_ite] using this
    have k6:∀ l,∑ j,(g j).c 0*C₉.mat (q+1) j l=0:=fun l=>by
     have:=i0 (fun z:T=>z.c 0) (k0 l);change(aG 1 1*B l).c 0+_ = 0 at this
     rw[e1,zero_add,c0] at this;simpa[t,mul_comm] using this
    rcases C₉.exact_pos (q+1) (fun j=>(g j).c 0) k6 with⟨w,U⟩
    let L:Fin (C₉.rk (q+2))->T :=fun j=>g j - ∑ i,aG 0 (C₉.mat (q+2) i j)*aG 0 (w i)
    have N:∀ j,(L j).c 0=0:=fun j=>by
     change(g j).c 0-(∑ i,aG 0 (C₉.mat (q+2) i j)*aG 0 (w i)).c 0=0
     rw[c0,show(∑ i,(aG 0 (C₉.mat (q+2) i j)*aG 0 (w i):T).c 0) =
      ∑ i,w i*C₉.mat (q+2) i j from sum_congr rfl fun i _=>by
       rw[bg,zero_add,iterate_zero_apply,F,mul_comm],
      ←U j,sub_self]
    let k:Fin (C₉.rk (q+2))->T:=fun j=>G (L j)
    have V:∀ l,B l=-∑ j,aG 0 (σ (C₉.mat (q+1) j l))*k j :=fun l=>cG fun n=>by
      have hc:=i0 (fun z:T=>z.c (n+1)) (k0 l);change(aG 1 1*B l).c (n+1)+_ = 0 at hc;rw[ep,c0] at hc
      have k3:∀ j,(k j).c n=(g j).c (n+1):=fun j=>by
       change(g j).c (n+1) - (∑ i,aG 0 (C₉.mat (q+2) i j)*aG 0 (w i)).c (n+1)=_
       rw[c0,sum_eq_zero fun i _=>by
        rw[bg,zero_add];simp[aG],sub_zero]
      change(B l).c n=-(∑ j,aG 0 (σ (C₉.mat (q+1) j l))*k j).c n
      have k4:(∑ j,aG 0 (σ (C₉.mat (q+1) j l))*k j).c n =
       ∑ j,(aG 0 (C₉.mat (q+1) j l)*g j).c (n+1):=by
       rw[c0];refine sum_congr rfl fun j _=>?_
       rw[t,t,k3,←iterate_succ_apply σ n]
      rw[k4];exact eq_neg_of_add_eq_zero_left hc
    refine⟨addCases (fun j=>op (k j)) (fun i=>opS (w i)),fun j=>i2
      (addCases (fun A=>?_) (fun E=>?_) j)⟩
    · rw[sum_univ_add]
      simp only[o,opS,addCases_left,addCases_right,mul_zero,sum_const_zero,add_zero]
      have k7:(∑ x,op (k x)*-op (aG 0 (σ (C₉.mat (q+1) x A)))).unop
        = -(∑ x,aG 0 (σ (C₉.mat (q+1) x A))*k x):=by
       have hm:∀ x,op (k x)*-op (aG 0 (σ (C₉.mat (q+1) x A))) =
        -op (aG 0 (σ (C₉.mat (q+1) x A))*k x):=fun x=>by
        rw[mul_neg];exact i0 Neg.neg rfl
       rw[sum_congr rfl fun x _=>hm x,sum_neg_distrib,unop_neg,p]
       rfl
      rw[k7];exact V A
    · rw[sum_univ_add]
      simp only[o,opS,opT,addCases_left,addCases_right,mul_ite,
       mul_zero,sum_ite_eq',mem_univ,if_true,unop_add,
       p]
      change g E=aG 1 1*k E+∑ i,aG 0 (C₉.mat (q+2) i E)*aG 0 (w i)
      rw[M (L E) (N E)];exact(sub_add_cancel _ _).symm)
  fun u hu=>by
   have h0:C₉.rk (d+1)=0:=C₉.rk_gt (d+1) (lt_succ_self d);funext i;refine addCases (fun D=>i2 ?_)
    (fun O=>elim0 (h0▸O)) i
   apply fB;change aG 1 1*(u (castAdd _ D)).unop=aG 1 1*0;rw[mul_zero]
   cases d with
   | zero =>
    have S:=hu D;rw[sum_univ_add] at S
    rw[sum_eq_zero (s:=(Finset.univ:gI (Fin (C₉.rk 1)))) fun x _=>elim0 (h0▸x),add_zero] at S
    simpa[o,opT,mul_ite] using i0 unop S
   | succ d =>
    have S:=hu (natAdd _ D);rw[sum_univ_add] at S
    rw[sum_eq_zero (s:=(Finset.univ:gI (Fin (C₉.rk (d+2))))) fun x _=>elim0 (h0▸x),add_zero] at S
    simpa[o,opT,mul_ite] using i0 unop S
private lemma bR (d : ℕ) (c : Fin d → ak)
 (σ : gH (Fin d) ak →+* gH (Fin d) ak) (a : ∀ p, eval c (σ p) = 0 ↔ eval c p = 0) :
 gP (gA (gH (Fin d) ak) σ) (d+1) ∧ gN (gA (gH (Fin d) ak) σ) (d+1):=by
 have i:gD (gA (gH (Fin d) ak) σ) (d+1) :=aE _ _ (bi ak d)
 have g:gK (gA (gH (Fin d) ak) σ) (d+1) :=aM _ _ (b8 (bi ak d))
 have b:¬gD (gA (gH (Fin d) ak) σ) d:=fun h =>dM (eg ak d c) σ a ((br (bw _ σ) d).1 h)
 have f:¬gK (gA (gH (Fin d) ak) σ) d:=fun h =>
  dD (eg ak d c) σ (fun p=>(a p).2) ((cL (bw _ σ) d).1 h)
 exact⟨⟨i,fun h j=>fun e=>b (ck (by omega) e)⟩,⟨g,fun h j=>fun e=>f (ck (by omega) e)⟩⟩
private lemma cI (c : ak)
 (σ : gs ak →+* gs ak) (a : ∀ p : gs ak, (σ p).eval c = 0 ↔ p.eval c = 0) :
 gP (gA (gs ak) σ) 2 ∧ gN (gA (gs ak) σ) 2:=by
 have i:gD (gA (gs ak) σ) 2 :=aE _ _ (b1 ak)
 have g:gK (gA (gs ak) σ) 2 :=aM _ _ (b8 (b1 ak));let f:=fa (f9 ak) c
 have b:¬gD (gA (gs ak) σ) 1:=fun h =>dM f σ a ((br (bw _ σ) 1).1 h)
 have e:¬gK (gA (gs ak) σ) 1:=fun h =>dD f σ (fun p=>(a p).2) ((cL (bw _ σ) 1).1 h)
 exact⟨⟨i,fun h j=>fun d=>b (ck (by omega) d)⟩,⟨g,fun h j=>fun d=>e (ck (by omega) d)⟩⟩
private lemma fn (k : Type u) [gS k] {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ)
 (j : Fin d) :
 monomialEndo k A (MvPolynomial.X j) = monomial (equivFunOnFinite.symm fun i=>A i j) 1:=by
 rw[monomialEndo,aeval_X]
 have b:∀ s:gI (Fin d),(∏ i∈s,(MvPolynomial.X i:gH (Fin d) k) ^ A i j) =
   monomial (equivFunOnFinite.symm fun i=>if i∈s then A i j else 0) 1:=fun s=>by
  induction s using induction_on with
  | empty =>
   simp only[prod_empty,Finset.notMem_empty,if_false]
   exact(C_1 (R:=k) (σ:=Fin d)).symm.trans (i0 (fun f=>monomial f (1:k)) (i8 fun _=>rfl))
  | insert a s e ih =>
   rw[prod_insert e,ih,MvPolynomial.X_pow_eq_monomial,monomial_mul,one_mul]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   change Finsupp.single a (A a j) i+(if i∈s then A i j else 0) =if i∈insert a s then A i j else 0
   by_cases c:i=a
   · subst c;simp[e]
   · simp[c]
 simpa using b Finset.univ
private lemma aQ (k : Type u) [gS k] {d : ℕ}
 (A : Matrix (Fin d) (Fin d) ℕ) (α : Fin d →₀ ℕ) (r : k) :
 monomialEndo k A (monomial α r) = monomial (equivFunOnFinite.symm fun i=>∑ j,A i j*α j) r:=by
 rw[monomial_eq,map_mul,show monomialEndo k A (MvPolynomial.C r) =
  MvPolynomial.C r from commutes _ r,Finsupp.prod,map_prod]
 simp_rw [map_pow]
 have b:∀ s:gI (Fin d),(∏ j∈s,monomialEndo k A (MvPolynomial.X j) ^ α j) =monomial
    (equivFunOnFinite.symm fun i=>∑ j∈s,A i j*α j) 1:=fun s=>by
  induction s using induction_on with
  | empty =>
   simp only[prod_empty,sum_empty]
   exact(C_1 (R:=k) (σ:=Fin d)).symm.trans (i0 (fun f=>monomial f (1:k)) (i8 fun _=>rfl))
  | insert a s c ih =>
   rw[prod_insert c,ih,fn,monomial_pow,one_pow,monomial_mul,one_mul]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   change α a*A i a+∑ j∈s,A i j*α j=∑ j∈insert a s,A i j*α j;rw[iu c,mul_comm]
 rw[b,MvPolynomial.C_mul_monomial,mul_one];refine i0 (fun f=>monomial f r) (i8 fun i=>?_)
 change ∑ j∈α.support,A i j*α j=∑ j:Fin d,A i j*α j
 exact sum_subset (Finset.subset_univ _) fun j _ e=>by rw[Finsupp.notMem_support_iff.1 e,mul_zero]
private lemma d3 (k : Type u) [gS k] {d : ℕ}
 (A : Matrix (Fin d) (Fin d) ℕ) (p : gH (Fin d) k) :
 eval (fun _=>(1:k)) (monomialEndo k A p) = eval (fun _=>(1:k)) p:=by
 induction p using MvPolynomial.induction_on' with
 | monomial α r =>rw[aQ,eval_monomial,eval_monomial];simp[Finsupp.prod]
 | add p q b a=>rw[map_add,map_add,map_add,b,a]
private lemma bS {k : Type u} [gS k] {d : ℕ}
 {A : Matrix (Fin d) (Fin d) ℕ} (m : Injective fun α : Fin d → ℕ => fun i => ∑ j, A i j * α j) :
 Injective (monomialEndo k A):=by
 change Injective (monomialEndo k A).toRingHom
 rw[injective_iff_ker_eq_bot (monomialEndo k A).toRingHom,Submodule.eq_bot_iff]
 intro p l;change monomialEndo k A p=0 at l
 ext α;rw[MvPolynomial.coeff_zero]
 let g:(Fin d →₀ ℕ)->(Fin d →₀ ℕ):=fun β =>equivFunOnFinite.symm fun i=>∑ j,A i j*β j
 have a:Injective g:=fun β₁ β₂ h=>i8 fun j =>
  congrFun (m (funext fun i=>i0 (fun f:Fin d →₀ ℕ=>f i) h)) j
 have heq:monomialEndo k A p=∑ β∈p.support,monomial (g β) (p.coeff β):=by
  conv_lhs=>rw[p.as_sum,map_sum]
  exact sum_congr rfl fun β _=>aQ k A β (p.coeff β)
 have e:=i0 (·.coeff (g α)) (heq.symm.trans l);rw[MvPolynomial.coeff_zero,coeff_sum] at e
 by_cases b:α∈p.support
 · rw[sum_eq_single α (fun β _ c=>by
    rw[coeff_monomial,if_neg (fun h=>c (a h))])
    (fun h=>False.elim (h b)),
    coeff_monomial,if_pos rfl] at e
   exact e
 · exact Finsupp.notMem_support_iff.1 b
private lemma cR {d : ℕ} (α β : Fin d →₀ ℕ) :
 (monomial α (1:a7))∣monomial β 1↔α≤β:=by
 refine⟨fun⟨q,b⟩=>?_,fun c=>⟨monomial (β-α) 1,by
  rw[monomial_mul,mul_one,add_tsub_cancel_of_le c]⟩⟩
 have f:q≠0:=fun e=>by
  rw[e,mul_zero] at b;have a:=i0 (·.coeff β) b
  simp only[coeff_monomial,↓reduceIte,MvPolynomial.coeff_zero] at a;exact one_ne_zero a
 have a:=i0 (·.coeff β) b;rw[coeff_monomial,if_pos rfl,MvPolynomial.coeff_monomial_mul'] at a
 split_ifs at a with h
 · exact h
 · exact False.elim (one_ne_zero a)
private lemma dP {d : ℕ} {c : gH (Fin d) a7}
 {α : Fin d →₀ ℕ} (h : c ∣ monomial α 1) :
 ∃(γ:Fin d →₀ ℕ) (u:a7),u≠0∧γ≤α∧c=monomial γ u:=by
 classical
 rcases h with⟨q,T⟩
 have k3:c≠0:=fun h0=>one_ne_zero (α:=a7) (by
  rw[h0,zero_mul] at T;simpa using i0 (·.coeff α) T)
 have k4:q≠0:=fun h0=>one_ne_zero (α:=a7) (by
  rw[h0,mul_zero] at T;simpa using i0 (·.coeff α) T)
 let toLex:(Fin d →₀ ℕ)->Lex (Fin d->ℕ):=fun f=>toLex (f:Fin d->ℕ)
 let k5:Lex (Fin d->ℕ)->(Fin d →₀ ℕ):=fun f=>equivFunOnFinite.symm (ofLex f)
 have r:Injective toLex:=fun e b h=>i8 (congrFun h)
 have t:∀ e b n m:Fin d →₀ ℕ,toLex e<toLex n->toLex b≤toLex m->toLex (e+b)<toLex (n+m):=by
  intro e b n m ⟨i,O,hi⟩ k2;rcases lt_or_eq_of_le k2 with⟨j,M,hj⟩ | k1
  · by_cases R:i≤j
    · refine⟨i,fun l P=>by
       have F:e l=n l:=O l P;have G:b l=m l:=M l (lt_of_lt_of_le P R)
       change e l+b l=n l+m l;rw[F,G],?_⟩
      change e i+b i<n i+m i;rcases eq_or_lt_of_le R with rfl | W
      · exact Nat.add_lt_add hi hj
      · have G:b i=m i:=M i W;rw[G];exact Nat.add_lt_add_right hi _
    · have V : j < i :=lt_of_not_ge R
      exact⟨j,fun l P=>by
       have F:e l=n l:=O l (lt_trans P V);have G:b l=m l:=M l P;change e l+b l=n l+m l;rw[F,G],
       by
        have F:e j=n j:=O j V;change e j+b j<n j+m j;rw[F];exact Nat.add_lt_add_left hj _⟩
  · have k0:b=m:=r k1;subst k0;exact⟨i,fun l P=>i0 (· + b l) (O l P),Nat.add_lt_add_right hi _⟩
 have Y:(c.support.image toLex).Nonempty :=
  Finset.image_nonempty.2 (MvPolynomial.support_nonempty.2 k3)
 have Z:(q.support.image toLex).Nonempty :=
  Finset.image_nonempty.2 (MvPolynomial.support_nonempty.2 k4)
 rcases Finset.mem_image.1 (max'_mem _ Y) with⟨a,s,B⟩
 rcases Finset.mem_image.1 (min'_mem _ Y) with⟨k,E,H⟩
 rcases Finset.mem_image.1 (max'_mem _ Z) with⟨g,N,L⟩
 rcases Finset.mem_image.1 (min'_mem _ Z) with⟨o,D,Q⟩
 have A:(c*q).coeff (a+g)≠0:=by
  rw[coeff_mul,sum_eq_single (a,g) (fun p hp K=>by
    have J:p.1+p.2=a+g:=Finset.mem_antidiagonal.1 hp
    by_cases F:p.1∈c.support <;> by_cases G:p.2∈q.support
    · exfalso
      have z:toLex p.1≤toLex a:=B▸le_max' _ _ (mem_image_of_mem toLex F)
      have w:toLex p.2≤toLex g:=L▸le_max' _ _ (mem_image_of_mem toLex G)
      rcases lt_or_eq_of_le z with x | v
      · exact ne_of_lt (t _ _ _ _ x w) (i0 toLex J)
      · have I:=r v;exact K (Prod.ext I (add_left_cancel (I▸J)))
    · rw[MvPolynomial.notMem_support_iff.1 G,mul_zero]
    · rw[MvPolynomial.notMem_support_iff.1 F,zero_mul]
    · rw[MvPolynomial.notMem_support_iff.1 F,zero_mul])
   (fun h=>False.elim (h (Finset.mem_antidiagonal.2 rfl)))]
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 s) (MvPolynomial.mem_support_iff.1 N)
 have y:(c*q).coeff (k+o)≠0:=by
  rw[coeff_mul,sum_eq_single (k,o) (fun p hp K=>by
    have J:p.1+p.2=k+o:=Finset.mem_antidiagonal.1 hp
    by_cases F:p.1∈c.support <;> by_cases G:p.2∈q.support
    · exfalso
      have z:toLex k≤toLex p.1:=H▸min'_le _ _ (mem_image_of_mem toLex F)
      have w:toLex o≤toLex p.2:=Q▸min'_le _ _ (mem_image_of_mem toLex G)
      rcases lt_or_eq_of_le z with x | v
      · exact ne_of_gt (t _ _ _ _ x w) (i0 toLex J)
      · have I:=(r v).symm;exact K (Prod.ext I (add_left_cancel (I▸J)))
    · rw[MvPolynomial.notMem_support_iff.1 G,mul_zero]
    · rw[MvPolynomial.notMem_support_iff.1 F,zero_mul]
    · rw[MvPolynomial.notMem_support_iff.1 F,zero_mul])
   (fun h=>False.elim (h (Finset.mem_antidiagonal.2 rfl)))]
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 E) (MvPolynomial.mem_support_iff.1 D)
 have htop_eq:a+g=α:=by
  rw[←T,coeff_monomial] at A;by_cases h:α=a+g
  · exact h.symm
  · exact False.elim (A (if_neg h))
 have hbot_eq:k+o=α:=by
  rw[←T,coeff_monomial] at y;by_cases h:α=k+o
  · exact h.symm
  · exact False.elim (y (if_neg h))
 have S:k=a:=by
  have z:toLex k≤toLex a:=B▸le_max' _ _ (mem_image_of_mem toLex E)
  have w:toLex o≤toLex g:=L▸le_max' _ _ (mem_image_of_mem toLex D)
  rcases lt_or_eq_of_le z with x | v
  · exact False.elim (ne_of_lt (t _ _ _ _ x w) (i0 toLex (hbot_eq.trans htop_eq.symm)))
  · exact r v
 refine⟨a,c.coeff a,MvPolynomial.mem_support_iff.1 s,fun i=>by
   have hi:a i+g i=α i:=i0 (fun f:Fin d →₀ ℕ=>f i) htop_eq;exact hi▸Nat.le_add_right _ _,?_⟩
 conv_lhs=>rw[c.as_sum]
 rw[sum_eq_single a (fun γ U K=>False.elim (K (r (le_antisymm
  (B▸le_max' _ _ (mem_image_of_mem toLex U))
  (S▸H▸min'_le _ _ (mem_image_of_mem toLex U))))))
  (fun h=>False.elim (h s))]
private lemma eW {k : Type u} [h4 k] {d : ℕ} (α β : Fin d →₀ ℕ) :
 IsGCD (monomial α (1:k)) (monomial β 1) (monomial (α⊓β) 1) :=
 ⟨(cR _ _).2 inf_le_left,(cR _ _).2 inf_le_right,fun c hca hcb=>by
  rcases dP hca with⟨e,u,hu,hγα,rfl⟩
  rcases dP hcb with⟨γ',u',_,hγ'β,heq⟩
  have hγeq:e=γ':=by
   by_contra a
   have b:=i0 (·.coeff e) heq
   rw[coeff_monomial,if_pos rfl,coeff_monomial,if_neg (Ne.symm a)] at b;exact hu b
  exact⟨monomial (α⊓β-e) u⁻¹,by
   rw[monomial_mul,mul_inv_cancel₀ hu,add_tsub_cancel_of_le (le_inf hγα (hγeq▸hγ'β))]⟩⟩
private lemma eX {k : Type u} [h4 k] {d : ℕ} {j₁ j₂ : Fin d} (o : j₁ ≠ j₂)
 (p q : ℕ) (x y : gH (Fin d) k) (h : MvPolynomial.X j₁ ^ p * x = MvPolynomial.X j₂ ^ q * y) :
 MvPolynomial.X j₂ ^ q∣x:=by
 have hrel:IsRelPrime (MvPolynomial.X j₁:gH (Fin d) k) (MvPolynomial.X j₂) :=fun u s t=>by
   have A:u∣monomial (Finsupp.single j₁ 1) (1:k):=by simpa[MvPolynomial.X] using s
   have B:u∣monomial (Finsupp.single j₂ 1) (1:k):=by simpa[MvPolynomial.X] using t
   rcases dP A with⟨j,c,w,f,rfl⟩
   rcases dP B with⟨v,_,_,g,r⟩
   have l:j=v:=by
    by_contra z
    have e:=i0 (·.coeff j) r
    rw[coeff_monomial,if_pos rfl,coeff_monomial,if_neg (Ne.symm z)] at e;exact w e
   have b:j=0:=i8 fun i=>by
    by_cases hi:i=j₁
    · have a:j i≤Finsupp.single j₂ 1 i:=l▸g i
      rw[hi,single_eq_of_ne o] at a;exact Nat.eq_zero_of_le_zero (hi▸a)
    · have a:j i≤Finsupp.single j₁ 1 i:=f i
      rw[single_eq_of_ne hi] at a;exact Nat.eq_zero_of_le_zero a
   subst b;exact isUnit_iff_exists_inv.2 ⟨MvPolynomial.C c⁻¹,by
    change MvPolynomial.C c*MvPolynomial.C c⁻¹=1;rw[←map_mul,mul_inv_cancel₀ w,map_one]⟩
 exact(hrel.pow (m:=p) (n:=q)).symm.dvd_of_dvd_mul_left ⟨y,h⟩
private lemma dz {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) :
 Flat (gH (Fin d) ak) (gy _ (monomialEndo ak A).toRingHom) ↔ ∃(π:Perm (Fin d)) (e:Fin d->ℕ),
   (∀ j,1≤e j)∧∀ i j,A i j=if i=π j then e j else 0:=by
 let R:=gH (Fin d) ak;let σ:=(monomialEndo ak A).toRingHom;let M:=gy R σ
 refine⟨fun hF=>?_,fun⟨π,e,he,hA⟩=>?_⟩
 · have k3:∀ j:Fin d,∃ i:Fin d,1≤A i j:=fun j=>by
    by_contra V
    have h0:∀ i,A i j=0:=fun i=>by by_contra hi;exact V ⟨i,Nat.one_le_iff_ne_zero.2 hi⟩
    refine bQ (σ:=σ) (fun k2=>?_) hF
    have heq:σ (MvPolynomial.X j-1)=σ 0:=by
     rw[map_zero,map_sub,map_one];change monomialEndo ak A (MvPolynomial.X j)-1=0
     rw[fn];simp only[h0]
     have O:monomial (equivFunOnFinite.symm fun _:Fin d=>0)
      (1:ak)=1:=by
      have hz:(equivFunOnFinite.symm fun _:Fin d=>(0:ℕ))=0 :=i8 fun _=>rfl;rw[hz];rfl
     rw[O,sub_self]
    have k7:(MvPolynomial.X j:R)=1:=sub_eq_zero.1 (k2 heq)
    have hc:=i0 (·.coeff (Finsupp.single j 1)) k7
    rw[coeff_X,coeff_one,if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm] at hc
    rw[if_pos rfl] at hc;exact one_ne_zero hc
   have I:∀(i c k:Fin d),1≤A i c->1≤A i k->c=k:=by
    intro t c k h1 h2;by_contra k9
    let p:=A t c;let q:=A t k;let T:Fin d →₀ ℕ:=equivFunOnFinite.symm fun i=>A i c*q
    let β:Fin d →₀ ℕ:=equivFunOnFinite.symm fun i=>A i k*p;let μ:Fin d →₀ ℕ:=T⊔β
    have Z:σ (MvPolynomial.X c ^ q)=monomial T 1:=by
     rw[MvPolynomial.X_pow_eq_monomial];change monomialEndo ak A _ = _;rw[aQ]
     refine i0 (fun f=>monomial f (1:ak)) (i8 fun i=>?_)
     change ∑ j,A i j*Finsupp.single c q j=A i c*q
     rw[sum_eq_single c (fun j _ hj=>by simp[single_eq_of_ne hj])
      (fun h=>False.elim (h (mem_univ c))),single_eq_same]
    have K:σ (MvPolynomial.X k ^ p)=monomial β 1:=by
     rw[MvPolynomial.X_pow_eq_monomial];change monomialEndo ak A _ = _;rw[aQ]
     refine i0 (fun f=>monomial f (1:ak)) (i8 fun i=>?_)
     change ∑ j,A i j*Finsupp.single k p j=A i k*p
     rw[sum_eq_single k (fun j _ hj=>by simp[single_eq_of_ne hj])
      (fun h=>False.elim (h (mem_univ k))),single_eq_same]
    refine eZ (σ:=σ) (a:=MvPolynomial.X c ^ q)
     (b:=MvPolynomial.X k ^ p) (u:=monomial (μ-T) 1)
     (v:=monomial (μ-β) 1) ?_ ?_ (eX k9 q p) hF
    · rw[Z,K,monomial_mul,monomial_mul,mul_one,
       add_tsub_cancel_of_le le_sup_left,add_tsub_cancel_of_le le_sup_right]
    · rw[K,cR];intro k5;have hi:=k5 t;have U:T t=p*q:=rfl;have J:β t=q*p:=rfl
      have Y:(μ-T) t=0:=by change max (T t) (β t)-T t=0;rw[U,J,mul_comm q p,max_self,tsub_self]
      rw[Y,J] at hi;exact Nat.not_succ_le_zero _ (le_trans (Nat.mul_pos h2 h1) hi)
   choose τ H using k3;have F:Injective τ:=fun c k he =>I (τ c) c k (H c) (he▸H k)
   let π:Perm (Fin d):=Equiv.ofBijective τ ((Fintype.bijective_iff_injective_and_card τ).2 ⟨F,rfl⟩)
   refine⟨π,fun j=>A (τ j) j,H,fun i j=>?_⟩
   by_cases G:i=π j
   · rw[if_pos G,G];rfl
   · rw[if_neg G];by_contra k4
     rcases π.surjective i with⟨j',hj'⟩
     have k6:j=j':=I i j j' (Nat.one_le_iff_ne_zero.2 k4) (hj'▸H j');exact G (k6▸hj'.symm)
 · let w:=∀ i:Fin d,Fin (e (π.symm i));have W:∀ i,0<e (π.symm i):=fun i=>he (π.symm i)
   let modIdx:(Fin d →₀ ℕ)->w:=fun l i=>⟨l i % e (π.symm i),mod_lt _ (W i)⟩
   let n:(Fin d →₀ ℕ)->(Fin d →₀ ℕ):=fun l =>equivFunOnFinite.symm fun j=>l (π j) / e j
   let idxExp:w->(Fin d →₀ ℕ):=fun ρ=>equivFunOnFinite.symm fun i=>(ρ i).1
   have z:∀(q:Fin d →₀ ℕ) (r:ak) (ρ:w),σ (monomial q r)*monomial (idxExp ρ) 1 =
     monomial (equivFunOnFinite.symm fun i =>
      e (π.symm i)*q (π.symm i)+(ρ i).1) r:=fun q r ρ=>by
    change monomialEndo ak A (monomial q r)*_ = _;rw[aQ,monomial_mul,mul_one]
    refine i0 (fun f=>monomial f r) (i8 fun i=>?_)
    change(∑ j,A i j*q j)+(ρ i).1=e (π.symm i)*q (π.symm i)+(ρ i).1
    congr 1;simp_rw [hA,ite_mul,zero_mul]
    rw[sum_eq_single (π.symm i) (fun j _ hj=>if_neg fun h=>hj (π.injective (by simpa using h.symm)))
     (fun h=>False.elim (h (mem_univ _))),if_pos (π.apply_symm_apply i).symm]
   let o:M->(w->R):=fun m ρ =>
    ∑ l∈m.val.support,if modIdx l=ρ then
     monomial (n l) (m.val.coeff l) else 0
   let L:(w->R) →ₗ[R] M :=⟨⟨fun f=>⟨∑ ρ:w,σ (f ρ)*monomial (idxExp ρ) 1⟩,
     fun f g=>i0 EndoBimodule.mk (by
      simp only[Pi.add_apply,map_add,add_mul,iv])⟩,
     fun p f=>i0 EndoBimodule.mk (by
      simp only[Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,RingHom.id_apply]
      exact(mul_sum _ _ _).symm)⟩
   have Q:∀ f:w->R,o (L f)=f:=fun f=>funext fun ρ=>by
    have D:∀(ρ':w) (q:Fin d →₀ ℕ) (r:ak),o ⟨σ (monomial q r)*monomial (idxExp ρ') 1⟩ ρ =
      if ρ'=ρ then monomial q r else 0:=fun ρ' q r=>by
     rw[z];by_cases hr:r=0
     · subst hr;simp[o]
     · let l:Fin d →₀ ℕ:=equivFunOnFinite.symm fun i =>
        e (π.symm i)*q (π.symm i)+(ρ' i).1
       have k1:modIdx l=ρ':=funext fun i=>Fin.ext (by
        change(e (π.symm i)*q (π.symm i)+(ρ' i).1) % e (π.symm i)=(ρ' i).1
        rw[Nat.mul_add_mod,Nat.mod_eq_of_lt (ρ' i).2])
       have P:n l=q:=i8 fun j=>by
        change(e (π.symm (π j))*q (π.symm (π j))+(ρ' (π j)).1) / e j=q j
        simp only[Equiv.symm_apply_apply]
        rw[Nat.mul_add_div (he j),Nat.div_eq_of_lt (by simpa using (ρ' (π j)).2),add_zero]
       have k0:(monomial l r).support={l}:=by classical rw[MvPolynomial.support_monomial,if_neg hr]
       change ∑ x∈(monomial l r).support,_ = _;rw[k0,sum_singleton,k1,P,coeff_monomial,if_pos rfl]
    have y:∀ a b:R,o ⟨a+b⟩ ρ=o ⟨a⟩ ρ+o ⟨b⟩ ρ:=fun a b=>by
     classical
     let S:=a.support ∪ b.support
     have ha:o ⟨a⟩ ρ=∑ l∈S,if modIdx l=ρ then
      monomial (n l) (a.coeff l) else 0 :=
      sum_subset Finset.subset_union_left fun l _ h=>by
       rw[MvPolynomial.notMem_support_iff.1 h,monomial_zero,ite_self]
     have hb:o ⟨b⟩ ρ=∑ l∈S,if modIdx l=ρ then
      monomial (n l) (b.coeff l) else 0 :=
      sum_subset Finset.subset_union_right fun l _ h=>by
       rw[MvPolynomial.notMem_support_iff.1 h,monomial_zero,ite_self]
     have k8:o ⟨a+b⟩ ρ=∑ l∈S,if modIdx l=ρ then
      monomial (n l) ((a+b).coeff l) else 0 :=
      sum_subset MvPolynomial.support_add fun l _ h=>by
       rw[MvPolynomial.notMem_support_iff.1 h,monomial_zero,ite_self]
     rw[ha,hb,k8,←iv];refine sum_congr rfl fun l _=>?_
     split_ifs
     · rw[MvPolynomial.coeff_add,map_add]
     · rw[add_zero]
    have B:∀(s:gI w) (g:w->R),o ⟨∑ x∈s,g x⟩ ρ=∑ x∈s,o ⟨g x⟩ ρ:=fun s g=>by
     classical
     induction s using induction_on with
     | empty=>simp[o]
     | insert x s hx ih=>rw[iu hx,iu hx,y,ih]
    change o ⟨∑ ρ':w,σ (f ρ')*monomial (idxExp ρ') 1⟩ ρ=f ρ;rw[B]
    have N:∀ ρ':w,o ⟨σ (f ρ')*monomial (idxExp ρ') 1⟩ ρ =if ρ'=ρ then f ρ' else 0:=fun ρ'=>by
     induction f ρ' using MvPolynomial.induction_on' with
     | monomial q r=>exact D ρ' q r
     | add a b ha hb=>rw[map_add,add_mul,y,ha,hb];split_ifs <;> simp
    simp_rw [N];simp
   have E:∀ m:M,L (o m)=m:=fun m=>i0 EndoBimodule.mk (by
    simp only[o,map_sum,sum_mul];rw[sum_comm];conv_rhs=>rw[m.val.as_sum]
    refine sum_congr rfl fun l _=>?_
    rw[sum_eq_single (modIdx l) (fun ρ _ hρ=>by rw[if_neg hρ.symm,map_zero,zero_mul])
     (fun h=>False.elim (h (mem_univ _))),if_pos rfl,z]
    refine i0 (fun f=>monomial f (m.val.coeff l)) (i8 fun i=>?_)
    change e (π.symm i)*(l (π (π.symm i)) / e (π.symm i))+l i % e (π.symm i)=l i
    rw[π.apply_symm_apply,Nat.div_add_mod])
   have heq:(w->R) ≃ₗ[R] M :={L with invFun:=o,left_inv:=Q,right_inv:=E}
   exact Flat.of_linearEquiv heq.symm
private lemma dm {k : Type u} [h4 k] {d : ℕ}
 {A : Matrix (Fin d) (Fin d) ℕ} {i j₁ j₂ : Fin d} (hne : j₁ ≠ j₂)
 (h1 : 1 ≤ A i j₁) (h2 : 1 ≤ A i j₂) :
 ¬Flat (gH (Fin d) k) (gy _ (monomialEndo k A).toRingHom) :=
 fun hF=>by
  rcases(dz k A).1 hF with⟨π,e,_,hA⟩
  have ha:=hA i j₁;have hb:=hA i j₂;split_ifs at ha with ha'
  · split_ifs at hb with hb'
    · exact hne (π.injective (ha'.symm.trans hb'))
    · omega
  · omega
private lemma fo (k : Type u) [h4 k] {a b c : ℕ} (z : c < a) (P : 1 ≤ c)
 (K : 1 ≤ b) :
 let R:=gH (Fin 2) k
 let σ:=(upperTriEndo k a b c).toRingHom;let m:=b / (a-c)+1
 Injective (upperTriEndo k a b c) ∧ ¬Flat R (gy R σ) ∧gZ (gA R σ) ∧
  ¬(principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 0 ^ m)) ⊓
   principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 1))).FG ∧
  ¬gF R (gy R σ) ∧
  ¬IsRightCoherentRing (gA R σ) ∧
  ¬gY (gA R σ):=by
 intro R σ m;let A:Matrix (Fin 2) (Fin 2) ℕ:=Matrix.of ![![a,b],![0,c]]
 have g:Injective (upperTriEndo k a b c) :=bS fun α₁ α₂ h=>by
   have B:=congrFun h 0;have E:=congrFun h 1
   simp only[sum_univ_two,Matrix.of_apply,cons_val_zero,Matrix.cons_val_one,
    zero_mul,zero_add] at B E
   have D:α₁ 1=α₂ 1:=Nat.eq_of_mul_eq_mul_left (by omega) E
   rw[D] at B;have H:α₁ 0=α₂ 0:=Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel B)
   funext j;fin_cases j;exacts[H,D]
 have G:¬Flat R (gy R σ) :=
  dm (A:=A) (i:=0) (j₁:=0) (j₂:=1) Fin.zero_ne_one (show 1≤a from by omega) K
 let d:ℕ->ℕ:=fun n=>Nat.rec 0 (fun k y=>a*y+b*c ^ k) n;have q:d 0=0:=rfl
 have e:∀ n,d (n+1)=a*d n+b*c ^ n:=fun _=>rfl
 have l:∀ n,d n<m*a ^ n:=fun n=>by
  have J:(a-c)*d n+b*c ^ n=b*a ^ n:=by
   induction n with
   | zero=>simp[q]
   | succ n ih =>
    have E:(a-c)*(a*d n+b*c ^ n)+b*c ^ (n+1) =a*((a-c)*d n+b*c ^ n):=by
     rw[mul_add,add_assoc,pow_succ,show(a-c)*(b*c ^ n)+b*(c ^ n*c) =
      ((a-c)+c)*(b*c ^ n) from by ring,Nat.sub_add_cancel (le_of_lt z)]
     ring
    rw[e,E,ih,pow_succ];ring
  have F:b<m*(a-c):=by
   change b<(b / (a-c)+1)*(a-c);have w:0<a-c:=Nat.sub_pos_of_lt z
   have:=Nat.div_add_mod b (a-c);have:=mod_lt b w;rw[add_mul,one_mul,mul_comm (b / (a-c))];omega
  have M:(a-c)*d n<(a-c)*(m*a ^ n):=by
   have v:0<a ^ n:=pow_pos (by omega)
   calc (a-c)*d n≤b*a ^ n:=by omega
    _<m*(a-c)*a ^ n:=Nat.mul_lt_mul_of_pos_right F v
    _ = (a-c)*(m*a ^ n):=by ring
  exact lt_of_mul_lt_mul_left M (zero_le _)
 have p:∀ n,σ^[n] (MvPolynomial.X 0 ^ m) =monomial (Finsupp.single 0 (m*a ^ n)) 1:=fun n=>by
  induction n with
  | zero=>rw[iterate_zero_apply,pow_zero,mul_one,MvPolynomial.X_pow_eq_monomial]
  | succ n ih =>
   rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp[A,sum_univ_two,pow_succ];ring
 have o:∀ n,σ^[n] (MvPolynomial.X 1) =monomial (equivFunOnFinite.symm ![d n,c ^ n]) 1:=fun n=>by
  induction n with
  | zero =>
   rw[iterate_zero_apply,MvPolynomial.X];refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp[q]
  | succ n ih =>
   rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp[A,sum_univ_two,e,pow_succ,mul_comm c]
 have r:¬(principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 0 ^ m)) ⊓
  principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 1))).FG:=by
  refine cn g
   (pow_ne_zero m (MvPolynomial.X_ne_zero 0)) (MvPolynomial.X_ne_zero 1)
   (fun n=>monomial (Finsupp.single 0 (d n)) 1) (fun n=>?_) (fun n=>?_)
  · rw[p,o]
    have x:Finsupp.single (0:Fin 2) (m*a ^ n) ⊓
     equivFunOnFinite.symm ![d n,c ^ n]=Finsupp.single 0 (d n):=by
     ext i;fin_cases i
     · simp[min_eq_right (le_of_lt (l n))]
     · simp
    have L:=eW (k:=k) (Finsupp.single (0:Fin 2) (m*a ^ n)) (equivFunOnFinite.symm ![d n,c ^ n])
    rwa[x] at L
  · change ¬_∣monomialEndo k A _;rw[aQ,cR];intro I
    have B:d (n+1)≤a*d n:=by simpa[A,sum_univ_two] using I 0
    rw[e] at B;have:0<b*c ^ n:=Nat.mul_pos K (pow_pos (by omega))
    omega
 have t:¬gF R (gy R σ):=fun N =>r (bN N _ _)
 have s:¬IsRightCoherentRing (gA R σ):=fun O =>t (bD R _ O);exact⟨g,G,cC R g,r,t,s,fun h=>s h.2.1⟩
private lemma fd (k : Type u) [h4 k] :
 let R:=gH (Fin 2) k
 let σ:=(upperTriEndo k 2 2 1).toRingHom
 (principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 0)) ⊓
  principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 1))).FG:=by
 classical
 intro R σ;let A:Matrix (Fin 2) (Fin 2) ℕ:=Matrix.of ![![2,2],![0,1]];rw[dK (bw R σ),cq,cq]
 have H:∀ n,σ^[n] (MvPolynomial.X 0) =monomial (Finsupp.single 0 (2 ^ n)) 1:=fun n=>by
  induction n with
  | zero=>rw[iterate_zero_apply,pow_zero,MvPolynomial.X]
  | succ n ih =>
   rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp[A,sum_univ_two,pow_succ,mul_comm 2]
 have E:∀ n,σ^[n] (MvPolynomial.X 1) =monomial (equivFunOnFinite.symm ![2*(2 ^ n-1),1]) 1:=fun n=>by
  induction n with
  | zero =>
   rw[iterate_zero_apply,MvPolynomial.X];refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp
  | succ n ih =>
   rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i
   · change 2*(2*(2 ^ n-1))+2*1=2*(2 ^ (n+1)-1);have:1≤2 ^ n:=Nat.one_le_two_pow;rw[pow_succ];omega
   · simp[A,sum_univ_two]
 let d:(au R σ)ᵐᵒᵖ:=op (aG 0 (MvPolynomial.X 0*MvPolynomial.X 1))
 let b:(au R σ)ᵐᵒᵖ:=op (aG 1 (σ (MvPolynomial.X 1)));refine⟨{d,b},le_antisymm ?_ fun z hz=>?_⟩
 · rw[Ideal.span_le];intro w B
   simp only[Finset.coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at B
   rcases B with rfl | rfl
   · refine⟨(bt _ _).2 fun n=>?_,(bt _ _).2 fun n=>?_⟩
     · by_cases e:n=0
       · subst e;exact⟨MvPolynomial.X 1,by simp[aG]⟩
       · simp[aG,Ne.symm e]
     · by_cases e:n=0
       · subst e;exact⟨MvPolynomial.X 0,by simp[aG,mul_comm]⟩
       · simp[aG,Ne.symm e]
   · refine⟨(bt _ _).2 fun n=>?_,(bt _ _).2 fun n=>?_⟩
     · by_cases e:n=1
       · subst e;dsimp only[aG]
         rw[single_eq_same,H 1,show σ (MvPolynomial.X 1) =σ^[1] (MvPolynomial.X 1) from rfl,E 1,cR]
         intro i;fin_cases i <;> simp
       · simp[aG,Ne.symm e]
     · by_cases e:n=1
       · subst e;dsimp only[aG];rw[single_eq_same];exact dvd_refl _
       · simp[aG,Ne.symm e]
 · have v:=(bt (MvPolynomial.X 0) z.unop).1 hz.1;have t:=(bt (MvPolynomial.X 1) z.unop).1 hz.2
   let I:=Ideal.span ({d,b}:Set (au R σ)ᵐᵒᵖ)
   have j:z=∑ n∈z.unop.c.support,op (aG n (z.unop.c n)):=by
    apply i2;apply cG;intro m
    have o:(∑ n∈z.unop.c.support,op (aG (σ:=σ) n (z.unop.c n))).unop =
     ∑ n∈z.unop.c.support,aG n (z.unop.c n):=by
     induction z.unop.c.support using induction_on with
     | empty=>rfl
     | insert a s D ih =>rw[iu D,iu D,unop_add,ih];rfl
    rw[o,c0];simp only[aG,single_apply];by_cases y:m∈z.unop.c.support
    · rw[sum_eq_single m (fun n _ e=>if_neg e) (fun h=>False.elim (h y)),if_pos rfl]
    · rw[Finsupp.notMem_support_iff.1 y];exact(sum_eq_zero fun n e=>if_neg fun h:n=m=>y (h▸e)).symm
   rw[j];refine Submodule.sum_mem _ fun n _=>?_
   cases n with
   | zero =>
    rcases v 0 with⟨p,hp⟩;rcases t 0 with⟨q,F⟩
    have G:=eX (k:=k) (j₁:=(0:Fin 2)) (j₂:=1) Fin.zero_ne_one 1 1 p q
     (by simpa using hp.symm.trans F)
    rcases G with⟨r,x⟩
    have l:op (aG (σ:=σ) 0 (z.unop.c 0)) =op (aG 0 r)•d:=i2 (by
     have g:(op (aG (σ:=σ) 0 r)•d).unop =aG 0 (MvPolynomial.X 0*MvPolynomial.X 1)*aG 0 r:=rfl
     change aG 0 (z.unop.c 0)=(op (aG (σ:=σ) 0 r)•d).unop
     rw[g,bg,zero_add,iterate_zero_apply,hp,iterate_zero_apply,x,pow_one,mul_assoc])
    rw[l];exact Submodule.smul_mem _ _ (Ideal.subset_span (by simp))
   | succ n =>
    rcases t (n+1) with⟨r,x⟩
    have l:op (aG (σ:=σ) (n+1) (z.unop.c (n+1))) =op (aG n r)•b:=i2 (by
     have g:(op (aG (σ:=σ) n r)•b).unop =aG 1 (σ (MvPolynomial.X 1))*aG n r:=rfl
     change aG (n+1) (z.unop.c (n+1))=(op (aG (σ:=σ) n r)•b).unop
     rw[g,bg,add_comm 1 n,x,←iterate_succ_apply])
    rw[l];exact Submodule.smul_mem _ _ (Ideal.subset_span (by simp))
private lemma fN (k : Type u) [h4 k] :
 let R:=gH (Fin 2) k
 let σ:=(symToricEndo k).toRingHom
 Injective (symToricEndo k) ∧ ¬Flat R (gy R σ) ∧gZ (gA R σ) ∧gP (gA R σ) 3 ∧gN (gA R σ) 3 ∧
  ¬(principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 0)) ⊓
   principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 1))).FG ∧
  ¬gF R (gy R σ) ∧
  ¬IsRightCoherentRing (gA R σ) ∧
  ¬gY (gA R σ):=by
 intro R σ;let A:Matrix (Fin 2) (Fin 2) ℕ:=Matrix.of ![![2,1],![1,2]]
 have c:Injective (symToricEndo k) :=bS fun α₁ α₂ h=>by
   have z:2*α₁ 0+1*α₁ 1=2*α₂ 0+1*α₂ 1:=by simpa[A,sum_univ_two] using congrFun h 0
   have B:1*α₁ 0+2*α₁ 1=1*α₂ 0+2*α₂ 1:=by simpa[A,sum_univ_two] using congrFun h 1
   have t:α₁ 0=α₂ 0:=by omega
   have w:α₁ 1=α₂ 1:=by omega
   funext j;fin_cases j;exacts[t,w]
 have s:¬Flat R (gy R σ) :=
  dm (A:=A) (i:=0) (j₁:=0) (j₂:=1) Fin.zero_ne_one
   (by change 1≤(2:ℕ);omega) (by change 1≤(1:ℕ);omega)
 have hgd:=bR k 2 (fun _=>1) σ fun p=>by change eval _ (monomialEndo k A p)=0↔_;rw[d3]
 let a:ℕ->ℕ:=fun n=>Nat.rec 0 (fun _ o=>3*o+1) n;have d:a 0=0:=rfl
 have b:∀ n,a (n+1)=3*a n+1:=fun _=>rfl
 have q:∀ n,σ^[n] (MvPolynomial.X 0) =monomial (equivFunOnFinite.symm ![a n+1,a n]) 1:=fun n=>by
  induction n with
  | zero =>
   rw[iterate_zero_apply,MvPolynomial.X];exact i0 (fun f=>monomial f (1:k))
    (i8 fun i=>by fin_cases i <;> simp[d])
  | succ n ih =>
   rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp[A,sum_univ_two,b] <;> omega
 have r:∀ n,σ^[n] (MvPolynomial.X 1) =monomial (equivFunOnFinite.symm ![a n,a n+1]) 1:=fun n=>by
  induction n with
  | zero =>
   rw[iterate_zero_apply,MvPolynomial.X];exact i0 (fun f=>monomial f (1:k))
    (i8 fun i=>by fin_cases i <;> simp[d])
  | succ n ih =>
   rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
   refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
   fin_cases i <;> simp[A,sum_univ_two,b] <;> omega
 have e:¬(principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 0)) ⊓
  principalRightIdeal (gu R (gy R σ) (MvPolynomial.X 1))).FG:=by
  refine cn c (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
   (fun n=>monomial (equivFunOnFinite.symm ![a n,a n]) 1)
   (fun n=>?_) fun n=>?_
  · rw[q,r]
    have m:(equivFunOnFinite.symm ![a n+1,a n]:Fin 2 →₀ ℕ) ⊓equivFunOnFinite.symm ![a n,a n+1] =
     equivFunOnFinite.symm ![a n,a n]:=by
     ext i;fin_cases i
     · exact min_eq_right (le_succ _)
     · exact min_eq_left (le_succ _)
    exact m▸eW _ _
  · change ¬_∣monomialEndo k A _;rw[aQ,cR];intro v
    have z:3*a n+1≤2*a n+1*a n:=by simpa[A,sum_univ_two,b] using v 0
    omega
 have l:¬gF R (gy R σ):=fun x =>e (bN x _ _)
 have g:¬IsRightCoherentRing (gA R σ):=fun y =>l (bD R _ y)
 exact⟨c,s,cC R c,hgd.1,hgd.2,e,l,g,fun h=>g h.2.1⟩
private lemma d1
 {σ : gs a7 →+* gs a7} {e : ℕ} (he : 2 ≤ e) (k0 : σ X = X ^ e)
 (k5 : ∀ (a : gs a7) (n : ℕ), (σ a).coeff n ≠ 0 → e ∣ n) :
 ¬IsNoetherianRing (gA (gs a7) σ) ∧ ¬IsNoetherianRing (gA (gs a7) σ)ᵐᵒᵖ:=by
 let R:=gs a7;let T:=au R σ
 have B:∀ m,σ^[m] X=X ^ (e ^ m):=fun m=>by
  induction m with
  | zero=>simp
  | succ m ih=>rw[iterate_succ_apply',ih,map_pow,k0,←pow_mul,pow_succ']
 have f:∀ m (a:R) n,(σ^[m] a).coeff n≠0->e ^ m∣n:=fun m=>by
  induction m with
  | zero=>intro _ n _;simp
  | succ m ih =>
   intro a n hn;rw[iterate_succ_apply] at hn
   have Z:σ^[m] (σ a)=∑ k∈(σ a).support,σ^[m] (C ((σ a).coeff k))*(σ^[m] X) ^ k:=by
    conv_lhs=>rw[(σ a).as_sum_support]
    have:∀ s:gI ℕ,σ^[m] (∑ k∈s,Polynomial.monomial k ((σ a).coeff k)) =
     ∑ k∈s,σ^[m] (C ((σ a).coeff k))*(σ^[m] X) ^ k :=
     fun s=>by
      classical
      induction s using induction_on with
      | empty=>exact cw σ m
      | insert k s U ihs =>
       rw[iu U,iu U,f7,ihs,←C_mul_X_pow_eq_monomial,ef]
       have Y:∀ t,σ^[m] (X ^ t)=(σ^[m] X) ^ t:=fun t =>
        by induction t with
         | zero=>rw[pow_zero,pow_zero,ds σ m]
         | succ t iht=>rw[pow_succ,pow_succ,ef σ m,iht]
       rw[Y k]
    exact this _
   have M:∀(c:a7) j,j≠0->(σ^[m] (C c)).coeff j=0:=by
    intro c j hj
    have hc:∀ l (c:a7),∃ G:a7,σ^[l] (C c)=C G:=fun l=>by
     induction l with
     | zero=>exact fun c=>⟨c,rfl⟩
     | succ l ihl =>
      intro c;rcases ihl c with⟨G,I⟩
      rw[iterate_succ_apply',I];refine⟨(σ (C G)).coeff 0,Polynomial.ext fun i=>?_⟩
      cases i with
      | zero=>simp
      | succ i =>
       rw[coeff_C,if_neg (succ_ne_zero i)];by_contra p
       have:(σ (C G)).natDegree=0:=by
        by_cases k3:G=0
        · subst k3;simp
        · have hu:IsUnit (σ (C G)) :=(IsUnit.mk0 G k3).map (σ.comp C)
          exact Polynomial.natDegree_eq_zero_of_isUnit hu
       exact succ_ne_zero i (le_antisymm (this▸Polynomial.le_natDegree_of_ne_zero p) (zero_le _))
    rcases hc m c with⟨G,I⟩;rw[I,coeff_C,if_neg hj]
   rw[Z,finsetSum_coeff] at hn;obtain⟨k,U,E⟩:∃ k∈(σ a).support,
    (σ^[m] (C ((σ a).coeff k))*(σ^[m] X) ^ k).coeff n≠0:=by
    by_contra W;exact hn (sum_eq_zero fun k U =>
     Classical.not_not.1 fun h=>W ⟨k,U,h⟩)
   have k2:e∣k:=k5 a k (Polynomial.mem_support_iff.1 U);rw[B,←pow_mul,coeff_mul_X_pow'] at E
   split_ifs at E with kg
   · have ke:n-e ^ m*k=0:=by
      by_contra p;exact E (M _ _ p)
     have K:n=e ^ m*k:=by omega
     rcases k2 with⟨q,rfl⟩
     exact⟨q,by rw[K,pow_succ,mul_assoc]⟩
   · exact False.elim (E rfl)
 have d:∀{S:Type u} [Ring S] (J:ℕ->h5 S),
  Monotone J->(∀ N,J N≠J (N+1))->¬IsNoetherianRing S:=fun J L kd hN=>by
  rcases monotone_stabilizes_iff_noetherian.2 hN ⟨J,L⟩ with⟨N,kc⟩
  have heq:J N=J (N+1):=kc (N+1) (le_succ N);exact kd N heq
 constructor
 · intro hN
   have Q:IsNoetherianRing T:=isNoetherianRing_of_surjective _ _
    (bw R σ).toRingHom (bw R σ).surjective
   let g:ℕ->T:=fun m=>aG (m+1) (X ^ (e ^ m));let J:ℕ->h5 T:=fun N=>Ideal.span {z | ∃ m<N,z=g m}
   refine d J (fun a b P=>Ideal.span_mono fun _ ⟨m,V,hz⟩ =>
    ⟨m,lt_of_lt_of_le V P,hz⟩) (fun N heq=>?_) Q
   have A:g N∈J N:=heq.symm▸Ideal.subset_span ⟨N,lt_succ_self N,rfl⟩
   have k1:∀ x∈J N,∀ v:T,((v*x).c (N+1)).coeff (e ^ N)=0:=fun x hx =>
    span_induction
     (fun y hy v=>by
      rcases hy with⟨m,V,rfl⟩;rcases v with⟨v⟩
      induction v using induction_linear with
      | zero=>change((0*g m:T).c (N+1)).coeff _ = 0;rw[zero_mul];rfl
      | add a b O F =>
       change((((⟨a⟩:T)+(⟨b⟩:T))*g m).c (N+1)).coeff _ = 0;rw[add_mul]
       change(((⟨a⟩:T)*g m).c _+((⟨b⟩:T)*g m).c _).coeff _ = 0;rw[coeff_add,O,F,add_zero]
      | single k a =>
       change((aG k a*aG (m+1) (X ^ (e ^ m)):T).c (N+1)).coeff (e ^ N)=0
       rw[bg];simp only[aG,single_apply];split_ifs with k8
       · rw[coeff_mul_X_pow',if_pos (Nat.pow_le_pow_right (by omega) (le_of_lt V))]
         by_contra p
         have H:=f (m+1) a _ p;obtain⟨r,hr⟩:∃ r,N=m+1+r:=⟨N-m-1,by omega⟩
         have k6:e ^ N-e ^ m=e ^ m*(e*e ^ r-1):=by
          rw[hr,show m+1+r=m+(1+r) from by omega,pow_add,pow_add,
           pow_one,Nat.mul_sub_left_distrib,mul_one]
         rw[k6,pow_succ] at H
         have kb:e∣e*e ^ r-1 :=(Nat.mul_dvd_mul_iff_left (pow_pos (by omega))).1 H
         have k4:1≤e*e ^ r:=Nat.mul_pos (by omega) (pow_pos (by omega))
         have ka:e∣1:=by
          have:=Nat.dvd_sub (dvd_mul_right e (e ^ r)) kb;rwa[Nat.sub_sub_self k4] at this
         exact absurd (Nat.le_of_dvd Nat.one_pos ka) (by omega)
       · exact coeff_zero _)
     (fun v=>by rw[mul_zero];exact coeff_zero _)
     (fun a b _ _ O F v=>by
      rw[mul_add];change((v*a).c _+(v*b).c _).coeff _ = 0;rw[coeff_add,O v,F v,add_zero])
     (fun a b _ F v=>by rw[smul_eq_mul,←mul_assoc];exact F (v*a)) hx
   have D:=k1 (g N) A 1;rw[one_mul] at D
   dsimp only[g,aG] at D;rw[single_eq_same,Polynomial.coeff_X_pow_self] at D;exact one_ne_zero D
 · intro hN
   have hopE:(gA R σ)ᵐᵒᵖ ≃+* Tᵐᵒᵖ :=⟨⟨fun z=>op (bw R σ z.unop),fun z=>op ((bw R σ).symm z.unop),
     fun z=>i2 ((bw R σ).symm_apply_apply z.unop),
     fun z=>i2 ((bw R σ).apply_symm_apply z.unop)⟩,fun x y=>i2 (map_mul (bw R σ) y.unop x.unop),
     fun x y =>
      i2 (map_add (bw R σ) x.unop y.unop)⟩
   have Q:IsNoetherianRing Tᵐᵒᵖ :=isNoetherianRing_of_surjective _ _ hopE.toRingHom hopE.surjective
   let g:ℕ->Tᵐᵒᵖ:=fun m=>op (aG (m+1) X);let J:ℕ->h5 Tᵐᵒᵖ:=fun N=>Ideal.span {z | ∃ m<N,z=g m}
   refine d J (fun a b P=>Ideal.span_mono fun _ ⟨m,V,hz⟩ =>
    ⟨m,lt_of_lt_of_le V P,hz⟩) (fun N heq=>?_) Q
   have A:g N∈J N:=heq.symm▸Ideal.subset_span ⟨N,lt_succ_self N,rfl⟩
   have o:∀ z∈J N,∀ v:T,((z.unop*v).c (N+1)).coeff 1=0:=fun z hz =>
    span_induction
     (fun w hw v=>by
      rcases hw with⟨m,V,rfl⟩;rcases v with⟨v⟩
      induction v using induction_linear with
      | zero=>change((aG (m+1) X*0:T).c _).coeff 1=0;rw[mul_zero];rfl
      | add a b O F =>
       change((aG (m+1) X*((⟨a⟩:T)+(⟨b⟩:T))).c (N+1)).coeff 1=0;rw[mul_add]
       change(((aG (m+1) X*(⟨a⟩:T)).c (N+1)) +((aG (m+1) X*(⟨b⟩:T)).c (N+1))).coeff 1=0
       have k9:((aG (m+1) X*(⟨a⟩:T)).c (N+1)).coeff 1=0:=O
       have k7:((aG (m+1) X*(⟨b⟩:T)).c (N+1)).coeff 1=0:=F;rw[coeff_add,k9,k7,add_zero]
      | single k a =>
       change((aG (m+1) X*aG k a:T).c (N+1)).coeff 1=0;rw[bg];simp only[aG,single_apply]
       split_ifs with k8
       · have kf:1≤k:=by omega
         have k2:2≤e ^ k:=le_trans he (le_self_pow₀ (by omega) (by omega))
         rw[B k,mul_comm,coeff_mul_X_pow',if_neg (by omega)]
       · exact coeff_zero 1)
     (fun v=>by change((0*v:T).c _).coeff 1=0;rw[zero_mul];rfl)
     (fun a b _ _ O F v=>by
      change(((a.unop+b.unop)*v).c (N+1)).coeff 1=0;rw[add_mul]
      change(((a.unop*v).c (N+1))+((b.unop*v).c (N+1))).coeff 1=0;rw[coeff_add,O v,F v,add_zero])
     (fun u w _ hw v=>by
      change((w.unop*u.unop*v).c _).coeff 1=0;rw[mul_assoc];exact hw (u.unop*v)) hz
   have D:=o (g N) A 1;rw[mul_one] at D;change((Finsupp.single (N+1) (X:R)) (N+1)).coeff 1=0 at D
   rw[single_eq_same,coeff_X_one] at D;exact one_ne_zero D
private lemma fP (k : Type u) [h4 k] {e : ℕ} (he : 2 ≤ e) :
 let R:=gs k
 let σ:=(polyPowEndo k e).toRingHom
 Injective (polyPowEndo k e) ∧Flat R (gy R σ) ∧ip R (gy R σ) ∧gZ (gA R σ) ∧
  IsStablyRegularCoherentRing (gA R σ) ∧
  gP (gA R σ) 2 ∧
  gN (gA R σ) 2 ∧
  ¬IsNoetherianRing (gA R σ) ∧
  ¬IsNoetherianRing (gA R σ)ᵐᵒᵖ:=by
 intro R σ
 have c:∀ n (r:k),σ (Polynomial.monomial n r)=Polynomial.monomial (e*n) r :=fun n r=>by
   change polyPowEndo k e _ = _
   rw[←C_mul_X_pow_eq_monomial,map_mul,show polyPowEndo k e (C r) =C r from commutes _ r,map_pow,
    show polyPowEndo k e X=X ^ e from Polynomial.aeval_X _,
    ←pow_mul,C_mul_X_pow_eq_monomial]
 have d:Injective (polyPowEndo k e):=by
  change Injective σ;rw[injective_iff_ker_eq_bot σ,Submodule.eq_bot_iff]
  intro p G;ext n;rw[coeff_zero]
  have heq:σ p=∑ m∈p.support,Polynomial.monomial (e*m) (p.coeff m):=by
   conv_lhs=>rw[p.as_sum_support,map_sum]
   exact sum_congr rfl fun m _=>c m (p.coeff m)
  have A:=i0 (fun q:R=>q.coeff (e*n)) (heq.symm.trans G);rw[coeff_zero,finsetSum_coeff] at A
  by_cases w:n∈p.support
  · rw[sum_eq_single n (fun m _ E=>by
     rw[Polynomial.coeff_monomial,if_neg fun h=>E (Nat.eq_of_mul_eq_mul_left (by omega) h)])
     (fun h=>False.elim (h w)),Polynomial.coeff_monomial_same] at A
    exact A
  · exact Finsupp.notMem_support_iff.1 w
 have g:Flat R (gy R σ):=by
  rw[IsDedekindDomain.flat_iff_torsion_eq_bot,Submodule.eq_bot_iff]
  rintro⟨a⟩ D;rcases D with⟨⟨r,H⟩,z⟩
  have x:σ r≠0:=fun h0=>nonZeroDivisors.ne_zero H (d (h0.trans σ.map_zero.symm))
  exact i0 EndoBimodule.mk ((mul_eq_zero.1 (i0 EndoBimodule.val z)).resolve_left x)
 have y:ip R (gy R σ):=by
  classical
  refine Module.Finite.of_fg_top ⟨Finset.univ.image fun j:Fin e =>
   (⟨X ^ j.1⟩:gy R σ),le_antisymm le_top fun⟨a⟩ _=>?_⟩
  let f:Fin e->R:=fun j =>
   ∑ n∈a.support,if n % e=j.1 then Polynomial.monomial (n / e) (a.coeff n) else 0
  have I:a=∑ j:Fin e,σ (f j)*X ^ j.1:=by
   simp only[f,map_sum,sum_mul];rw[sum_comm];conv_lhs=>rw[a.as_sum_support]
   refine sum_congr rfl fun n _=>?_
   let F:Fin e:=⟨n % e,mod_lt n (by omega)⟩
   rw[sum_eq_single F (fun j _ B=>by
    rw[if_neg (fun h=>B (Fin.ext h.symm)),map_zero,zero_mul])
    (fun h=>False.elim (h (mem_univ F))),
    if_pos rfl,c,Polynomial.monomial_mul_X_pow,Nat.div_add_mod]
  have t:∀ s:gI (Fin e),(⟨∑ j∈s,σ (f j)*X ^ j.1⟩:gy R σ) ∈span R (↑(Finset.univ.image fun j:Fin e =>
     (⟨X ^ j.1⟩:gy R σ))):=fun s=>by
   induction s using induction_on with
   | empty=>exact Submodule.zero_mem _
   | insert j s B ih =>
    rw[iu B]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (f j) (io (Finset.mem_coe.2
      (mem_image_of_mem _ (mem_univ j))))) ih
  exact I▸t Finset.univ
 have _:IsNoetherianRing Rᵐᵒᵖ:=isNoetherianRing_of_surjective R Rᵐᵒᵖ
  (b7 R).toRingHom (b7 R).surjective
 have o:IsStablyRegularCoherentRing (gA R σ) :=bb R _
   ((c5 R _).2 g) (b1 k)
   (b8 (b1 k))
 have hgd:=cI k 0 σ fun p=>by
  have:(σ p).eval 0=p.eval 0:=by
   induction p using induction_on' with
   | add a b D J=>rw[map_add,eval_add,eval_add,D,J]
   | monomial n r =>
    rw[c];cases n with
    | zero=>simp
    | succ n =>
     have v:e*(n+1)≠0:=Nat.mul_ne_zero (by omega) (succ_ne_zero n)
     simp only[Polynomial.eval_monomial,zero_pow (succ_ne_zero n),zero_pow v,mul_zero]
  rw[this]
 have hnN:=d1 (σ:=σ) he
  (show polyPowEndo k e X=X ^ e from Polynomial.aeval_X _)
  fun a n w=>by
   have heq:σ a=∑ m∈a.support,Polynomial.monomial (e*m) (a.coeff m):=by
    conv_lhs=>rw[a.as_sum_support,map_sum]
    exact sum_congr rfl fun m _=>c m (a.coeff m)
   rw[heq,finsetSum_coeff] at w
   obtain⟨m,_,i⟩:∃ m∈a.support,(Polynomial.monomial (e*m) (a.coeff m)).coeff n≠0 :=
    by by_contra l;exact w (sum_eq_zero fun m E =>
     Classical.not_not.1 fun h=>l ⟨m,E,h⟩)
   rw[Polynomial.coeff_monomial] at i;by_cases h:e*m=n
   · exact⟨m,h.symm⟩
   · exact False.elim (i (if_neg h))
 exact⟨d,g,y,cC R d,o,hgd.1,hgd.2,hnN.1,hnN.2⟩
private lemma fp (p : ℕ) [hp : Fact (Nat.Prime p)] :
 let F:=InfRatField p
 let R:=gs F;let σ:=infRatPolyFrobEndo p
 Injective σ ∧Flat R (gy R σ) ∧ ¬ip R (gy R σ) ∧gZ (gA R σ) ∧IsStablyRegularCoherentRing (gA R σ) ∧
  gP (gA R σ) 2 ∧
  gN (gA R σ) 2 ∧
  ¬IsNoetherianRing (gA R σ) ∧
  ¬IsNoetherianRing (gA R σ)ᵐᵒᵖ:=by
 intro F R σ;have kw:2≤p:=hp.out.two_le;have O:p≠0:=hp.out.ne_zero
 have i:∀ q:R,σ q=q ^ p:=fun _=>rfl
 have Y:Injective σ:=by
  rw[injective_iff_ker_eq_bot σ,Submodule.eq_bot_iff]
  intro q hq;exact eq_zero_of_pow_eq_zero (show q ^ p=0 from hq)
 have I:Flat R (gy R σ):=by
  rw[IsDedekindDomain.flat_iff_torsion_eq_bot,Submodule.eq_bot_iff]
  rintro⟨a⟩ ha;rcases ha with⟨⟨r,hr⟩,kq⟩
  have ki:σ r≠0:=pow_ne_zero p (nonZeroDivisors.ne_zero hr)
  exact i0 EndoBimodule.mk ((mul_eq_zero.1 (i0 EndoBimodule.val kq)).resolve_left ki)
 have k6:¬ip R (gy R σ):=by
  classical
  intro kA;rcases(Module.Finite.fg_top (R:=R) (M:=gy R σ)) with⟨S,hS⟩
  let A:=gH ℕ (ZMod p);have k5:Injective (iE A F):=injective A F
  have L:CharP F p:=charP_of_injective_algebraMap' (ZMod p) p
  let k4:F →+* F := @frobenius F _ p (@ExpChar.prime F _ p hp.out L)
  have kB:∀ q:R,(σ q).eval 0=k4 (q.eval 0):=fun q=>by rw[i,eval_pow];rfl
  have k8:∀ x:F,∃ d:A,d≠0∧∃ n:A,x*iE A F d=iE A F n:=fun x=>by
   rcases surj (gW A) x with⟨⟨n,d⟩,kv⟩
   exact⟨d.1,nonZeroDivisors.ne_zero d.2,n,kv⟩
  let s0:gI F:=S.image fun m=>m.val.eval 0;choose dFun W nFun kk using k8
  let U:gI ℕ:=s0.biUnion fun x=>(dFun x).vars ∪ (nFun x).vars;let N:ℕ:=U.sup id+1
  have k7:N∉U:=fun h=>by have ko:N≤U.sup id:=le_sup (f:=id) h;change U.sup id+1≤U.sup id at ko;omega
  let uN:F:=iE A F (MvPolynomial.X N);have kj:(⟨C uN⟩:gy R σ)∈span R (S:Set _):=by rw[hS];trivial
  rcases Submodule.mem_span_finset.1 kj with⟨c,_,hc⟩
  have kg:∀ T':gI (gy R σ),(∑ m∈T',c m•m).val=∑ m∈T',σ (c m)*m.val:=fun T'=>by
   induction T' using induction_on with
   | empty=>rfl
   | insert m t kb ih=>rw[iu kb,iu kb];exact i0 ((σ (c m)*m.val) + ·) ih
  have ky:uN=∑ m∈S,(c m).eval 0 ^ p*m.val.eval 0:=by
   have:=i0 (Polynomial.eval 0) (i0 EndoBimodule.val hc.symm);rw[eval_C,kg S,eval_finsetSum] at this
   refine this.trans (sum_congr rfl fun m _=>?_)
   rw[eval_mul,i,eval_pow]
  let K:gy R σ->A:=fun m=>dFun ((c m).eval 0);have kr:∀ m,K m≠0:=fun m=>W ((c m).eval 0)
  let nc:gy R σ->A:=fun m=>nFun ((c m).eval 0)
  have kd:∀ m,(c m).eval 0*iE A F (K m)=iE A F (nc m) :=fun m=>kk ((c m).eval 0)
  let D:A:=(∏ m∈S,K m ^ p)*∏ m∈S,dFun (m.val.eval 0)
  have kf:D≠0:=mul_ne_zero
   (Finset.prod_ne_zero_iff.2 fun m _=>pow_ne_zero p (kr m))
   (Finset.prod_ne_zero_iff.2 fun m _=>W _)
  have T:∀ m∈S,∃ qm:A,(∀ α∈qm.support,p∣α N) ∧(c m).eval 0 ^ p*m.val.eval 0*iE A F D=iE A F qm:=by
   intro m H;let P1:A:=∏ x∈S.erase m,K x ^ p;let P2:A:=∏ x∈S.erase m,dFun (x.val.eval 0)
   have kn:∏ x∈S,K x ^ p=K m ^ p*P1:=(Finset.mul_prod_erase S _ H).symm
   have ks:∏ x∈S,dFun (x.val.eval 0)=dFun (m.val.eval 0)*P2 :=(Finset.mul_prod_erase S _ H).symm
   let qm:A:=(nc m ^ p*P1)*(nFun (m.val.eval 0)*P2)
   have k0:∀ a:A,a ^ p=∑ α∈a.support,monomial (p•α) (a.coeff α ^ p):=fun a=>by
    let _:CharP A p:=charP_of_injective_algebraMap' (ZMod p) p
    have h1:∀(t:gI (ℕ →₀ ℕ)) (f:(ℕ →₀ ℕ)->A),(∑ k∈t,f k) ^ p=∑ k∈t,f k ^ p:=fun t f=>by
     induction t using induction_on with
     | empty=>simp[zero_pow O]
     | insert k t v iht=>rw[iu v,iu v,add_pow_char,iht]
    conv_lhs=>rw[a.as_sum]
    rw[h1];exact sum_congr rfl fun k _=>monomial_pow
   have o:∀ a:A,∀ α∈(a ^ p).support,p∣α N:=fun a α e=>by
    rw[k0 a] at e;rcases Finset.mem_biUnion.1 (support_sum e) with⟨k,_,v⟩
    have P:α=p•k:=by
     by_contra E
     refine(MvPolynomial.mem_support_iff.1 v) ?_
     rw[coeff_monomial,if_neg (Ne.symm E)]
    rw[P];exact⟨k N,rfl⟩
   have g:∀ a b:A,(∀ α∈a.support,p∣α N)->(∀ α∈b.support,p∣α N) ->
    ∀ α∈(a*b).support,p∣α N:=fun a b ha hb α e=>by
    have hc:=MvPolynomial.mem_support_iff.1 e;rw[coeff_mul] at hc
    obtain⟨⟨k,γ⟩,B,w⟩:∃ x∈Finset.antidiagonal α,a.coeff x.1*b.coeff x.2≠0:=by
     by_contra z;exact hc (sum_eq_zero fun x hx =>
      Classical.not_not.1 fun h=>z ⟨x,hx,h⟩)
    have P:=i0 (fun f:ℕ →₀ ℕ=>f N) (Finset.mem_antidiagonal.1 B);change k N+γ N=α N at P;rw[←P]
    exact dvd_add (ha k (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul w)))
     (hb γ (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul w)))
   have l:∀ a:A,N∉a.vars->∀ α∈a.support,p∣α N:=fun a ha α e=>by
    have h0:α N=0:=by
     by_contra w
     exact ha ((MvPolynomial.mem_vars_iff_mem_support N).2 ⟨α,e,Finsupp.mem_support_iff.2 w⟩)
    rw[h0];exact dvd_zero p
   have j:∀(t:gI (gy R σ)) (f:gy R σ->A),(∀ x∈t,∀ α∈(f x).support,p∣α N) ->
    ∀ α∈(∏ x∈t,f x).support,p∣α N:=fun t f hf=>by
    induction t using induction_on with
    | empty =>
     intro α e
     have h0:α=0:=by
      by_contra E;exact(MvPolynomial.mem_support_iff.1 e)
       (by rw[prod_empty,coeff_one,if_neg (Ne.symm E)])
     rw[h0];exact dvd_zero p
    | insert x t k2 ih =>
     rw[prod_insert k2];exact g _ _ (hf x (mem_insert_self x t))
      (ih fun y hy=>hf y (Finset.mem_insert_of_mem hy))
   have hnN:∀ x∈S,N∉(nFun (x.val.eval 0)).vars∧N∉(dFun (x.val.eval 0)).vars :=
    fun x hx=>⟨fun h=>k7 (Finset.mem_biUnion.2 ⟨_,mem_image_of_mem _ hx,mem_union_right _ h⟩),
     fun h=>k7 (Finset.mem_biUnion.2 ⟨_,mem_image_of_mem _ hx,mem_union_left _ h⟩)⟩
   refine⟨qm,g _ _ (g _ _ (o _) (j _ _ fun x _=>o _)) (g _ _ (l _ (hnN m H).1) (j _ _ fun x hx =>
     l _ (hnN x (Finset.mem_of_mem_erase hx)).2)),?_⟩
   have h1:(c m).eval 0 ^ p*iE A F (K m ^ p)=iE A F (nc m ^ p):=by rw[map_pow,map_pow,←mul_pow,kd m]
   have h2:=kk (m.val.eval 0);simp only[D,kn,ks,qm,map_mul]
   calc (c m).eval 0 ^ p*m.val.eval 0 *
    (iE A F (K m ^ p)*iE A F P1 *(iE A F (dFun (m.val.eval 0))*iE A F P2))
    = ((c m).eval 0 ^ p*iE A F (K m ^ p))*iE A F P1 *
     ((m.val.eval 0*iE A F (dFun (m.val.eval 0)))*iE A F P2):=by ring
    _ = _:=by rw[h1,h2]
  choose qm J V using fun m (H:m∈S)=>T m H
  let Q:A:=∑ m∈S.attach,qm m.1 m.2
  have ke:MvPolynomial.X N*D=Q:=k5 (by
   rw[map_mul,show iE A F (MvPolynomial.X N)=uN from rfl,ky,sum_mul,
    map_sum,←sum_attach S]
   exact sum_congr rfl fun m _=>V m.1 m.2)
  have k1:∀ α∈D.support,p∣α N:=by
   have Z:∀ a b:A,(∀ α∈a.support,p∣α N)->(∀ α∈b.support,p∣α N) ->
    ∀ α∈(a*b).support,p∣α N:=fun a b ha hb α e=>by
    have hc:=MvPolynomial.mem_support_iff.1 e;rw[coeff_mul] at hc
    obtain⟨⟨k,γ⟩,B,w⟩:∃ x∈Finset.antidiagonal α,a.coeff x.1*b.coeff x.2≠0:=by
     by_contra z;exact hc (sum_eq_zero fun x hx =>
      Classical.not_not.1 fun h=>z ⟨x,hx,h⟩)
    have he:=i0 (fun f:ℕ →₀ ℕ=>f N) (Finset.mem_antidiagonal.1 B);change k N+γ N=α N at he;rw[←he]
    exact dvd_add (ha k (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul w)))
     (hb γ (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul w)))
   have _:CharP A p:=charP_of_injective_algebraMap' (ZMod p) p
   have kh:∀ a:A,∀ α∈(a ^ p).support,p∣α N:=fun a α e=>by
    have kx:a ^ p=∑ k∈a.support,monomial (p•k) (a.coeff k ^ p):=by
     conv_lhs=>rw[a.as_sum]
     induction a.support using induction_on with
     | empty=>simp[zero_pow O]
     | insert k t v iht=>rw[iu v,iu v,add_pow_char,iht,monomial_pow]
    rw[kx] at e;rcases Finset.mem_biUnion.1 (support_sum e) with⟨k,_,v⟩
    have he:α=p•k:=by
     by_contra E;refine(MvPolynomial.mem_support_iff.1 v) ?_
     rw[coeff_monomial,if_neg (Ne.symm E)]
    rw[he];exact⟨k N,rfl⟩
   have kc:∀(t:gI (gy R σ)) (f:gy R σ->A),
    (∀ x∈t,∀ α∈(f x).support,p∣α N)->∀ α∈(∏ x∈t,f x).support,p∣α N :=
    fun t f hf=>by
     induction t using induction_on with
     | empty =>
      intro α e
      have h0:α=0:=by
       by_contra E;exact(MvPolynomial.mem_support_iff.1 e)
        (by rw[prod_empty,coeff_one,if_neg (Ne.symm E)])
      rw[h0];exact dvd_zero p
     | insert x t k2 ih =>
      rw[prod_insert k2];exact Z _ _ (hf x (mem_insert_self x t))
       (ih fun y hy=>hf y (Finset.mem_insert_of_mem hy))
   exact Z _ _ (kc S _ fun m _=>kh _) (kc S _ fun m H α e=>by
    have h0:α N=0:=by
     by_contra w;exact k7 (Finset.mem_biUnion.2 ⟨_,mem_image_of_mem _ H,
      mem_union_left _ ((MvPolynomial.mem_vars_iff_mem_support N).2
       ⟨α,e,Finsupp.mem_support_iff.2 w⟩)⟩)
    rw[h0];exact dvd_zero p)
  rcases MvPolynomial.support_nonempty.2 kf with⟨u,G⟩
  have k3:Finsupp.single N 1+u∈Q.support:=by
   rw[←ke,MvPolynomial.mem_support_iff,MvPolynomial.X,MvPolynomial.coeff_monomial_mul,one_mul]
   exact MvPolynomial.mem_support_iff.1 G
  rcases Finset.mem_biUnion.1 (support_sum k3) with⟨m,_,kt⟩
  have ku:p∣1+u N:=by simpa[single_eq_same] using J m.1 m.2 _ kt
  have kz:p∣u N:=k1 u G
  have km:p∣1:=by have:=Nat.dvd_sub ku kz;rwa[Nat.add_sub_cancel_right] at this
  exact absurd (Nat.le_of_dvd Nat.one_pos km) (by omega)
 have _:IsNoetherianRing Rᵐᵒᵖ:=isNoetherianRing_of_surjective R Rᵐᵒᵖ
  (b7 R).toRingHom (b7 R).surjective
 have ka:IsStablyRegularCoherentRing (gA R σ) :=bb R _
   ((c5 R _).2 I) (b1 F)
   (b8 (b1 F))
 have hgd:=cI F 0 σ fun q=>by change(σ q).eval 0=0↔q.eval 0=0;rw[i,eval_pow,pow_eq_zero_iff O]
 have kl:CharP R p:=charP_of_injective_algebraMap' (ZMod p) p
 have hnN:=d1 (σ:=σ) kw rfl fun a n hn=>by
  have kp:σ a=∑ m∈a.support,Polynomial.monomial (p*m) (a.coeff m ^ p):=by
   rw[i];conv_lhs=>rw[a.as_sum_support]
   induction a.support using induction_on with
   | empty=>simp[zero_pow O]
   | insert m s H ih =>rw[iu H,iu H,add_pow_char,ih,Polynomial.monomial_pow,mul_comm m p]
  rw[kp,finsetSum_coeff] at hn;obtain⟨m,_,k9⟩:∃ m∈a.support,
   (Polynomial.monomial (p*m) (a.coeff m ^ p)).coeff n≠0:=by
   by_contra z;exact hn (sum_eq_zero fun m H =>
    Classical.not_not.1 fun h=>z ⟨m,H,h⟩)
  rw[Polynomial.coeff_monomial] at k9;by_cases h:p*m=n
  · exact⟨m,h.symm⟩
  · exact False.elim (k9 (if_neg h))
 exact⟨Y,I,k6,cC R Y,ka,hgd.1,hgd.2,hnN.1,hnN.2⟩
private def d7 (k : Type u) [gS k] :
 gT k ≃ₗ[(gs k)ᵐᵒᵖ] (Fin 2->(gs k)ᵐᵒᵖ) where
 toFun m:=![op m.fst,op m.snd]
 invFun f:=⟨(f 0).unop,(f 1).unop⟩
 left_inv m:=by cases m;rfl
 right_inv f:=funext fun i=>by fin_cases i <;> exact op_unop _
 map_add' _ _:=funext fun i=>by fin_cases i <;> rfl
 map_smul' _ _:=funext fun i=>by fin_cases i <;> rfl
private def fb (k : Type u) [gS k] :
 Basis (Fin 2) (gs k)ᵐᵒᵖ (gT k) :=
 Basis.ofRepr ((d7 k).trans (Finsupp.linearEquivFunOnFinite (gs k)ᵐᵒᵖ (gs k)ᵐᵒᵖ (Fin 2)).symm)
private lemma fD :
 IsCentralBimodule ak (gs ak) (gT ak) ∧
 IsIndecomposableBimodule (gs ak) (gT ak) ∧
 ¬Flat (gs ak) (gT ak):=by
 classical
 let R:=gs ak;let M:=gT ak;let _:Free Rᵐᵒᵖ M:=Free.of_equiv (d7 ak).symm
 let _:gB Rᵐᵒᵖ M:=Projective.of_equiv (d7 ak).symm;let _:ip Rᵐᵒᵖ M:=Module.Finite.equiv (d7 ak).symm
 have o:IsCentralBimodule ak R M:=fun c m=>by
  change(⟨C ((C c).coeff 0)*m.fst +C ((C c).coeff 1)*(X*m.snd),C ((C c).coeff 0)*m.snd⟩:M) =
   ⟨m.fst*C c,m.snd*C c⟩
  simp[coeff_C,mul_comm]
 have k:IsIndecomposableBimodule R M:=by
  refine⟨⟨⟨0,0⟩,⟨1,0⟩,fun h=>zero_ne_one (i0 CurveRankTwoBimodule.fst h)⟩,fun e F E y=>?_⟩
  let f:M:=⟨1,0⟩;let g:M:=⟨0,1⟩;let a:=(e f).fst;let b:=(e f).snd;let c:=(e g).fst;let d:=(e g).snd
  have i:∀ p q:R,e ⟨p,q⟩=⟨a*p+c*q,b*p+d*q⟩:=fun p q=>by
   have j:(⟨p,q⟩:M)=op p•f+op q•g :=i1 CurveRankTwoBimodule.mk
     (by change p=1*p+0*q;ring) (by change q=0*p+1*q;ring)
   rw[j,map_add,E,E];exact i1 CurveRankTwoBimodule.mk rfl rfl
  have hX1:=F X f
  have z:(X:R)•f=0:=i1 CurveRankTwoBimodule.mk
   (by change C (X.coeff 0)*1 +C (X.coeff 1)*(X*0)=0;simp)
   (by change C (X.coeff 0)*0=0;simp)
  rw[z,map_zero] at hX1
  have r:b=0:=by
   have h1:C (X.coeff 0)*a +C (X.coeff 1)*(X*b)=0 :=i0 CurveRankTwoBimodule.fst hX1.symm
   simp only[coeff_X_zero,coeff_X_one,map_zero,zero_mul,zero_add,
    map_one,one_mul] at h1
   exact(mul_eq_zero.1 h1).resolve_left X_ne_zero
  have x:=F X g
  have w:(X:R)•g=(op (X:R))•f :=i1 CurveRankTwoBimodule.mk
    (by change C ((X:R).coeff 0)*0 +C ((X:R).coeff 1)*(X*1) =(1:R)*X;simp)
    (by change C ((X:R).coeff 0)*1=(0:R)*X;simp)
  rw[w,E] at x
  have s:a=d:=by
   have h1:a*X=C ((X:R).coeff 0)*c +C ((X:R).coeff 1)*(X*d) :=i0 CurveRankTwoBimodule.fst x
   simp only[coeff_X_zero,coeff_X_one,map_zero,zero_mul,zero_add,
    map_one,one_mul,mul_comm X d] at h1
   exact mul_right_cancel₀ X_ne_zero h1
  have t:a*(a-1)=0:=by
   have h1:(e (e f)).fst=(e f).fst:=i0 CurveRankTwoBimodule.fst (y f)
   have h2:(e (e f)).fst=a*a+c*b:=i0 CurveRankTwoBimodule.fst (i a b);have D:=h1.symm.trans h2
   rw[r,mul_zero,add_zero] at D;change a=a*a at D;rw[mul_sub,mul_one,←D,sub_self]
  have hc_eq:a*c+c*a=c:=by
   have h1:(e (e g)).fst=(e g).fst:=i0 CurveRankTwoBimodule.fst (y g)
   have h2:(e (e g)).fst=a*c+c*d:=i0 CurveRankTwoBimodule.fst (i c d)
   rw[←s] at h2;exact h2.symm.trans h1
  rcases mul_eq_zero.1 t with v | B
  · have u:c=0:=by
     rw[v,zero_mul,mul_zero,add_zero] at hc_eq;exact hc_eq.symm
    exact Or.inl fun m=>(i m.fst m.snd).trans (by simp[v,r,u,←s];rfl)
  · have n:a=1:=sub_eq_zero.1 B
    have u:c=0:=by
     rw[n,one_mul,mul_one] at hc_eq;exact add_left_cancel (hc_eq.trans (add_zero c).symm)
    exact Or.inr fun⟨p,q⟩=>(i p q).trans (by simp[n,r,u,←s])
 have l:¬Flat R M:=fun H=>by
  have A:=Flat.isSMulRegular_of_nonZeroDivisors (M:=M)
   (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R:=ak)))
  have G:(X:R)•(⟨1,0⟩:M)=(X:R)•⟨0,0⟩ :=i1 CurveRankTwoBimodule.mk (by simp) (by simp)
  exact one_ne_zero (i0 CurveRankTwoBimodule.fst (A G))
 exact⟨o,k,l⟩
private lemma fx0 {K k : Type u} [Ring K] [h4 k] (χ : K →+* k) (O e B : K) (ku : χ O = 0)
 (ke : χ e = 0) (kB : χ B = 0) (W : O * e = 0) (k2 : O * B = e * O)
 (hL : ∀ a b, a * O + b * e = 0 → a = 0 ∧ ∃ c, b = c * O)
 (hR : ∀ a b c, O * a + e * b + B * c = 0 → ∃ s₁ s₂, a = e * s₁ + B * s₂ ∧ b = -O * s₂ ∧ c = 0)
 (hU : ∀ a b, e * a + B * b = 0 → a = 0 ∧ b = 0) : ¬gD K 1 ∧ ¬gK K 1 := by
 refine ⟨?_, ?_⟩
 · let rk:ℕ->ℕ | 0=>1 | 1=>2 | 2=>1 | _+3=>0
   let L:∀ q,Fin (rk (q+1))->Fin (rk q)->K
    | 0=>fun i _=>![O,e] i
    | 1=>fun _ j=>![0,O] j
    | _+2=>fun i=>elim0 i
   refine cc χ 1 rk L Nat.zero_lt_one
    (fun q _ i j=>by
     rcases q with _ | _ | q
     · fin_cases i;exacts[ku,ke]
     · fin_cases j;exacts[map_zero χ,ku]
     · omega)
    (fun q hq i l=>by
     have kb:q=0:=by omega
     subst kb;have:∑ j:Fin 2,L 1 i j*L 0 j l=0*O+O*e:=sum_univ_two _;rw[this,zero_mul,zero_add,W])
    (fun q hq v hv=>by
     have kb:q=0:=by omega
     subst kb;rcases hL (v 0) (v 1) ((sum_univ_two _).symm.trans (hv 0)) with⟨kZ,c,hv1⟩
     refine⟨fun _=>c,fun j=>?_⟩
     fin_cases j
     · rw[Fin.sum_univ_one];change v 0=c*0;rw[mul_zero];exact kZ
     · rw[Fin.sum_univ_one];exact hv1)
    fun u hu=>funext fun i=>by
     fin_cases i
     have h0:u 0*O=0:=(Fin.sum_univ_one _).symm.trans (hu 1)
     exact(hL (u 0) 0 (by rw[h0,zero_mul,add_zero])).1
 · let w1:Kᵐᵒᵖ →+* kᵐᵒᵖ :={
    toFun:=fun z=>op (χ z.unop),
    map_one':=i2 (map_one χ),
    map_mul':=fun a b=>i2 (by change χ (b.unop*a.unop)=χ b.unop*χ a.unop;rw[map_mul]),
    map_zero':=i2 (map_zero χ),
    map_add':=fun a b=>i2 (map_add χ _ _)}
   let rk:ℕ->ℕ | 0=>1 | 1=>3 | 2=>2 | _+3=>0
   let L:∀ q,Fin (rk (q+1))->Fin (rk q)->Kᵐᵒᵖ
    | 0=>fun i _=>![op O,op e,op B] i
    | 1=>fun i j=>if i=0 then ![op e,0,0] j else ![op B,op (-O),0] j
    | _+2=>fun i=>elim0 i
   refine cc w1 1 rk L (zero_lt_succ 1)
    (fun q _ i j=>i2 (by
     rcases q with _ | _ | q
     · fin_cases i;exacts[ku,ke,kB]
     · have kE:χ (-O)=0:=by rw[map_neg,ku,neg_zero]
       fin_cases i <;> fin_cases j
       exacts[ke,map_zero χ,map_zero χ,kB,kE,map_zero χ]
     · omega))
    (fun q hq i l=>i2 (by
     have kb:q=0:=by omega
     subst kb;fin_cases i
     · have hs:(∑ j:Fin 3,L 1 0 j*L 0 j l).unop =O*e+e*0+B*0 :=
        i0 unop (Fin.sum_univ_three fun j=>L 1 0 j*L 0 j l)
       exact hs.trans (by rw[W,mul_zero,mul_zero,add_zero,add_zero];rfl)
     · have hs:(∑ j:Fin 3,L 1 1 j*L 0 j l).unop =O*B+e*(-O)+B*0 :=
        i0 unop (Fin.sum_univ_three fun j=>L 1 1 j*L 0 j l)
       exact hs.trans (by rw[k2,mul_neg,mul_zero,add_zero,add_neg_cancel];rfl)))
    (fun q hq v hv=>by
     have kb:q=0:=by omega
     subst kb
     have h0':(∑ i:Fin 3,v i*L 0 i 0).unop =O*(v 0).unop+e*(v 1).unop+B*(v 2).unop :=
      i0 unop (Fin.sum_univ_three fun i=>v i*L 0 i 0)
     rcases hR _ _ _ (h0'.symm.trans (i0 unop (hv 0))) with⟨s₁,s₂,hv0,hv1,hv2⟩
     let u':Fin 2->Kᵐᵒᵖ := ![op s₁,op s₂]
     refine⟨u',fun j=>i2 ?_⟩
     fin_cases j
     · exact hv0.trans (i0 unop (sum_univ_two fun i=>u' i*L 1 i 0)).symm
     · have hs:(∑ i:Fin 2,u' i*L 1 i 1).unop =0*s₁+(-O)*s₂ :=
        i0 unop (sum_univ_two fun i=>u' i*L 1 i 1)
       rw[zero_mul,zero_add] at hs;exact hv1.trans hs.symm
     · have hs:(∑ i:Fin 2,u' i*L 1 i 2).unop =0*s₁+0*s₂ :=
        i0 unop (sum_univ_two fun i=>u' i*L 1 i 2)
       rw[zero_mul,zero_mul,add_zero] at hs;exact hv2.trans hs.symm)
    fun u hu=>by
     have hs:(∑ i:Fin 2,u i*L 1 i 0).unop =e*(u 0).unop+B*(u 1).unop :=
      i0 unop (sum_univ_two fun i=>u i*L 1 i 0)
     rcases hU _ _ (hs.symm.trans (i0 unop (hu 0))) with⟨wh,wg⟩
     funext i;fin_cases i
     · exact i2 wh
     · exact i2 wg
private lemma fx (k : Type u) [h4 k] :
 let R:=gs k
 let M:=gT k;let T:=gz R M;let ι₀:=gu R M
 Free Rᵐᵒᵖ M∧ip Rᵐᵒᵖ M ∧Nonempty (Basis (Fin 2) Rᵐᵒᵖ M) ∧IsCentralBimodule k R M ∧
  IsIndecomposableBimodule R M ∧
  ¬Flat R M ∧
  gJ T ∧
  gP T 2 ∧
  gN T 2 ∧
  ¬(rightAnnihilatorIdeal (ι₀ X)).FG ∧
  ¬gE Tᵐᵒᵖ (principalRightIdeal (ι₀ X)) ∧
  ¬gF R M ∧
  ¬IsRightCoherentRing T ∧
  ¬gY T:=by
 classical
 intro R M T ι₀;let _:Free Rᵐᵒᵖ M:=Free.of_equiv (d7 k).symm
 let _:gB Rᵐᵒᵖ M:=Projective.of_equiv (d7 k).symm;let _:ip Rᵐᵒᵖ M:=Module.Finite.of_basis (fb k)
 rcases fD k with⟨kD,ko,kq⟩
 have kA:gJ T :=bc R M (b1 k);let K:=al R M;let e₁:M:=⟨1,0⟩;let e₂:M:=⟨0,1⟩
 let e:K:=ar R M e₁;let B:K:=ar R M e₂
 let kc (pr:M →+ R) (hL:∀ r m,pr (op r•m)=pr m*r):K →+ K :=cW fun n=>match n with
   | 0=>0
   | n+1=>ej R
    {
     toFun:=fun m =>
      {
       toFun:=fun y=>ao R M (pr m)*ay R M n y,
       map_zero':=by rw[map_zero,mul_zero],
       map_add':=fun a b=>by rw[map_add,mul_add]},
     map_zero':=ia fun y=>by change ao R M (pr 0)*_ = 0;rw[map_zero,map_zero,zero_mul],
     map_add':=fun a b=>by ext y;simp[map_add,add_mul]}
    fun r m y=>by
     change ao R M (pr (op r•m))*ay R M n y =ao R M (pr m)*ay R M n (r•y)
     rw[hL,map_mul,mul_assoc,cf r,b9]
 let sh₁:K →+ K:=kc ⟨⟨CurveRankTwoBimodule.fst,rfl⟩,fun _ _=>rfl⟩ fun _ _=>rfl
 let sh₂:K →+ K:=kc ⟨⟨CurveRankTwoBimodule.snd,rfl⟩,fun _ _=>rfl⟩ fun _ _=>rfl
 have J:∀ r,sh₁ (ay R M 0 r)=0∧sh₂ (ay R M 0 r)=0:=fun r =>
  ⟨by change(cW _ (ay R M 0 r))=0;rw[bs];rfl,
   by change(cW _ (ay R M 0 r))=0;rw[bs];rfl⟩
 have Q:∀(m:M) (z:K),sh₁ (ar R M m*z)=ao R M m.fst*z ∧sh₂ (ar R M m*z)=ao R M m.snd*z:=fun m z =>
  ⟨bd (motive:=fun w=>sh₁ (ar R M m*w)=ao R M m.fst*w) z (by simp) (fun n y=>by
    rw[bx,bp];change cW _ _ = _;rw[bs];exact bn R _ _ m y)
   (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,mul_add]),
   bd (motive:=fun w=>sh₂ (ar R M m*w)=ao R M m.snd*w) z
    (by simp) (fun n y=>by
     rw[bx,bp];change cW _ _ = _;rw[bs];exact bn R _ _ m y)
    (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,mul_add])⟩
 have o:∀ z,sh₁ (e*z)=z:=fun z=>by rw[(Q e₁ z).1];change(1:K)*z=z;exact one_mul z
 have H:∀ z,sh₁ (B*z)=0:=fun z=>by rw[(Q e₂ z).1];change ao R M 0*z=0;rw[map_zero,zero_mul]
 have F:∀ z,sh₂ (e*z)=0:=fun z=>by rw[(Q e₁ z).2];change ao R M 0*z=0;rw[map_zero,zero_mul]
 have E:∀ z,sh₂ (B*z)=z:=fun z=>by rw[(Q e₂ z).2];change(1:K)*z=z;exact one_mul z
 have G:∀ z:K,z=ao R M (aw 0 z)+e*sh₁ z+B*sh₂ z:=fun z =>
  bd (motive:=fun w=>w=ao R M (aw 0 w)+e*sh₁ w+B*sh₂ w) z
   (by simp)
   (fun n w=>by
    cases n with
    | zero =>rw[aJ,(J w).1,(J w).2,mul_zero,mul_zero,add_zero,add_zero];rfl
    | succ n =>
     refine hZ (aB (R:=R) (N:=M) (M:=am R M n) (g₁:=(ay R M (n+1):am R M (n+1) →+ K))
      (g₂:=⟨⟨fun v=>ao R M (aw 0 (ay R M (n+1) v)) +e*sh₁ (ay R M (n+1) v)+B*sh₂ (ay R M (n+1) v),
       by simp⟩,fun a b=>by simp only[map_add,mul_add];abel⟩)
      fun m y=>?_) w
     change ay R M (n+1) (b5 R M m y)=_
     have kO:ay R M (n+1) (b5 R M m y)=ar R M m*ay R M n y:=by rw[bx,bp]
     have hm:m=op m.fst•e₁+op m.snd•e₂ :=i1 CurveRankTwoBimodule.mk
       (by change m.fst=e₁.fst*m.fst+e₂.fst*m.snd;simp[e₁,e₂])
       (by change m.snd=e₁.snd*m.fst+e₂.snd*m.snd;simp[e₁,e₂])
     change ay R M (n+1) (b5 R M m y) =ao R M (aw 0 (ay R M (n+1) (b5 R M m y))) +
       e*sh₁ (ay R M (n+1) (b5 R M m y)) +
       B*sh₂ (ay R M (n+1) (b5 R M m y))
     rw[aC (succ_ne_zero n),map_zero,zero_add,kO,(Q m _).1,(Q m _).2,←mul_assoc,←mul_assoc,←bF,←bF,
      ←add_mul,←map_add,←hm])
   (fun u v hu hv=>by
    have h:=i1 (· + ·) hu hv;simp only[map_add,mul_add];exact h.trans (by abel))
 have k8:∀ a b:K,aw 0 a=0 ->sh₁ (a*b)=sh₁ a*b∧sh₂ (a*b)=sh₂ a*b:=fun a b kf=>by
  have ha:a=e*sh₁ a+B*sh₂ a:=by have h:=G a;rwa[kf,map_zero,zero_add] at h
  refine⟨?_,?_⟩
  · conv_lhs=>rw[ha]
    rw[add_mul,map_add,mul_assoc,mul_assoc,o,H,add_zero]
  · conv_lhs=>rw[ha]
    rw[add_mul,map_add,mul_assoc,mul_assoc,F,E,zero_add]
 have P:∀{d:ℕ} {z:K},be (d+1) z ->be d (sh₁ z)∧be d (sh₂ z):=fun{d z} hz=>by
  have kt:z=∑ j∈iq (d+2),ay R M j (aw j z):=fh fun n=>by
   rw[map_sum];by_cases hn:n≤d+1
   · rw[sum_eq_single n (fun j _ hj=>aC hj _)
      (fun h=>False.elim (h (Finset.mem_range.2 (by omega)))),aJ]
   · rw[hz n (by omega)];exact(sum_eq_zero fun j hj =>
      aC (by have:=Finset.mem_range.1 hj;omega) _).symm
  have kP:∀ j (w:am R M j),j≤d+1 ->be d (sh₁ (ay R M j w))∧be d (sh₂ (ay R M j w)):=fun j w hj=>by
   cases j with
   | zero =>rw[(J w).1,(J w).2];exact⟨fun _ _=>map_zero _,fun _ _=>map_zero _⟩
   | succ j =>
    have h1:∀ sh:K →+ K,(∀ m y,sh (ar R M m*ay R M j y)=ao R M (sh (ar R M m*1) |>
      aw 0)*ay R M j y)->True:=fun _ _=>trivial
    clear h1
    have kg:∀(sh:K →+ K) (pr:M->R),(∀ m y,sh (ar R M m*ay R M j y)=ao R M (pr m)*ay R M j y) ->
     be d (sh (ay R M (j+1) w)):=fun sh pr w2 n hn =>
     hZ (aB (R:=R) (N:=M) (M:=am R M j)
      (g₁:=(aw n).comp (sh.comp (ay R M (j+1)))) (g₂:=0) fun m y=>by
       change aw n (sh (ay R M (j+1) (b5 R M m y)))=0
       rw[show ay R M (j+1) (b5 R M m y)=ar R M m*ay R M j y from
        by rw[bx,bp],w2,cf,b9,
        aC (by omega)]) w
    exact⟨kg sh₁ _ fun m y=>(Q m _).1,kg sh₂ _ fun m y=>(Q m _).2⟩
  refine⟨fun n hn=>?_,fun n hn=>?_⟩
  · rw[kt,map_sum,map_sum];exact sum_eq_zero fun j hj =>
     (kP j _ (by have:=Finset.mem_range.1 hj;omega)).1 n hn
  · rw[kt,map_sum,map_sum];exact sum_eq_zero fun j hj =>
     (kP j _ (by have:=Finset.mem_range.1 hj;omega)).2 n hn
 let O:K:=ao R M X
 have W:O*e=0:=by
  rw[←bM,show(X:R)•e₁=0 from i1 CurveRankTwoBimodule.mk (by simp[e₁]) (by simp[e₁]),map_zero]
 have k2:O*B=e*O:=by
  rw[←bM,←bF];exact i0 (ar R M) (i1 CurveRankTwoBimodule.mk (by simp[e₁,e₂]) (by simp[e₁,e₂]))
 have Z:∀ z:K,O*z=ao R M (X*aw 0 z)+e*(O*sh₂ z) :=fun z=>by
   conv_lhs=>rw[G z]
   rw[mul_add,mul_add,←map_mul,←mul_assoc,W,zero_mul,add_zero,←mul_assoc,k2,mul_assoc]
 have k3:∀ z:K,O*z=0↔aw 0 z=0∧O*sh₂ z=0:=fun z=>by
  refine⟨fun h=>?_,fun⟨h0,h2⟩=>by rw[Z,h0,mul_zero,map_zero,h2,mul_zero,add_zero]⟩
  have k1:X*aw 0 z=0:=by
   have:=i0 (aw 0) (h.symm.trans (Z z))
   have V:aw 0 (e*(O*sh₂ z))=0 :=
    bd (motive:=fun w=>aw 0 (e*w)=0) (O*sh₂ z) (by simp)
     (fun n y=>by rw[bx,bp,aC (succ_ne_zero n)])
     (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,add_zero])
   rw[map_zero,map_add,V,add_zero] at this;exact(aJ 0 (X*aw 0 z)).symm.trans this.symm
  have kJ:aw 0 z=0:=(mul_eq_zero.1 k1).resolve_left X_ne_zero;have hs1:=i0 sh₁ (h.symm.trans (Z z))
  rw[kJ,mul_zero,(ao R M).map_zero,zero_add,sh₁.map_zero,o] at hs1;exact⟨kJ,hs1.symm⟩
 have k0:¬(rightAnnihilatorIdeal (ι₀ X)).FG:=by
  intro⟨a4,kj⟩;let eNF:=bX R M;have kX:eNF (ι₀ X)=O:=d4 R M X;let S:gI K:=a4.image fun s=>eNF s.unop
  have kz:∀ s∈S,O*s=0:=by
   intro y hy;rcases Finset.mem_image.1 hy with⟨s,hs,rfl⟩
   have kU:s∈rightAnnihilatorIdeal (ι₀ X) :=kj▸Ideal.subset_span (Finset.mem_coe.2 hs);rw[←kX]
   rw[←map_mul,show ι₀ X*s.unop=0 from kU,map_zero]
  have U:∀ z:K,∃ d,be d z:=fun z =>
   bd (motive:=fun w=>∃ d,be d w) z ⟨0,fun _ _=>map_zero _⟩
    (fun n y=>⟨n,fun m hm=>aC (by omega) y⟩)
    (fun u v ⟨k7,kn⟩ ⟨k6,kh⟩=>⟨max k7 k6,fun m hm=>by
     rw[map_add,kn m (by omega),kh m (by omega),add_zero]⟩)
  choose w6 kW using U;let D:ℕ:=S.sup w6;let g:K:=B ^ D*e
  have kp:O*g=0:=by
   have:∀ n,O*(B ^ n*e)=0:=fun n=>by
    induction n with
    | zero=>rw[pow_zero,one_mul,W]
    | succ n ih=>rw[pow_succ',mul_assoc,←mul_assoc O,k2,mul_assoc,ih,mul_zero]
   exact this D
  have kr:op (eNF.symm g)∈Ideal.span (a4:Set Tᵐᵒᵖ):=by
   rw[kj];change ι₀ X*eNF.symm g=0
   apply eNF.injective;rw[map_mul,kX,eNF.apply_symm_apply,kp,map_zero]
  rcases Submodule.mem_span_finset.1 kr with⟨u,_,hu⟩
  have w4:g=∑ s∈a4,eNF s.unop*eNF (u s).unop:=by
   have:=i0 (fun z:Tᵐᵒᵖ=>eNF z.unop) hu.symm
   dsimp only[unop_op] at this;rw[eNF.apply_symm_apply] at this;refine this.trans ?_
   have w7:∀ t:gI Tᵐᵒᵖ,eNF (∑ x∈t,u x•x).unop=∑ x∈t,eNF x.unop*eNF (u x).unop:=fun t=>by
    induction t using induction_on with
    | empty=>exact map_zero eNF
    | insert a s ha ih =>
     rw[iu ha,iu ha,unop_add,map_add,ih];exact i0 (· + _) (map_mul eNF a.unop (u a).unop)
   exact w7 a4
  have ka:∀(n:ℕ) (a b:K),O*a=0 ->(sh₂^[n] (a*b)=sh₂^[n] a*b∧O*sh₂^[n] a=0):=fun n=>by
   induction n with
   | zero=>exact fun a b h=>⟨rfl,h⟩
   | succ n ih =>
    intro a b h;rcases ih a b h with⟨hm,ha⟩
    have hxa:=(k3 (sh₂^[n] a)).1 ha
    rw[iterate_succ_apply',iterate_succ_apply',hm,(k8 _ b hxa.1).2];exact⟨rfl,hxa.2⟩
  have k9:∀(n d:ℕ) (a:K),be (d+n) a->be d (sh₂^[n] a):=fun n=>by
   induction n with
   | zero=>exact fun _ _ h=>h
   | succ n ih=>
    intro d a h;rw[iterate_succ_apply']
    exact(P (ih (d+1) a (by rwa[show d+1+n=d+(n+1) by omega]))).2
  have ki:sh₁ (sh₂^[D] g)=1:=by
   have:∀ n,sh₂^[n] (B ^ n*e)=e:=fun n=>by
    induction n with
    | zero=>rw[pow_zero,one_mul];rfl
    | succ n ih=>rw[pow_succ',mul_assoc,iterate_succ_apply,E,ih]
   change sh₁ (sh₂^[D] (B ^ D*e))=1;rw[this D,←mul_one e,o]
  have hlhs:aw 0 (sh₁ (sh₂^[D] g))=1:=by rw[ki];exact aJ 0 1
  have kG:∀(f:K →+ K) (t:gI Tᵐᵒᵖ) (φ:Tᵐᵒᵖ->K),f (∑ x∈t,φ x)=∑ x∈t,f (φ x):=fun f t φ=>map_sum f φ t
  have k5:∀ n:ℕ,sh₂^[n] (0:K)=0∧∀ x y,sh₂^[n] (x+y)=sh₂^[n] x+sh₂^[n] y :=fun n=>by
    induction n with
    | zero=>exact⟨rfl,fun _ _=>rfl⟩
    | succ n ih=>exact⟨by rw[iterate_succ_apply',ih.1,map_zero],
     fun x y=>by simp only[iterate_succ_apply',ih.2,map_add]⟩
  let wa:K →+ K:=⟨⟨sh₂^[D],(k5 D).1⟩,(k5 D).2⟩;rw[w4] at hlhs
  change aw 0 (sh₁ (wa (∑ s∈a4,_)))=1 at hlhs
  rw[map_sum,map_sum,map_sum,sum_eq_zero fun s hs=>by
   have kV:eNF s.unop∈S:=mem_image_of_mem _ hs
   rcases ka D (eNF s.unop) (eNF (u s).unop) (kz _ kV) with⟨hm,ha⟩
   change aw 0 (sh₁ (sh₂^[D] (eNF s.unop*eNF (u s).unop)))=0;rw[hm,(k8 _ _ ((k3 _).1 ha).1).1]
   have wd:be 0 (sh₂^[D] (eNF s.unop)):=k9 D 0 _ (fun m we =>
    kW (eNF s.unop) m (lt_of_le_of_lt (le_sup kV) (by omega)))
   have kK:sh₂^[D] (eNF s.unop)=0:=fh fun m=>by
    cases m with | zero=>exact((k3 _).1 ha).1 | succ m =>exact wd (m+1) (zero_lt_succ m)
   rw[kK,map_zero,zero_mul,map_zero]] at hlhs
  exact one_ne_zero hlhs.symm
 have kv:¬gE Tᵐᵒᵖ (principalRightIdeal (ι₀ X)) :=fun wc=>by
  let p:Tᵐᵒᵖ →ₗ[Tᵐᵒᵖ] principalRightIdeal (ι₀ X) :=⟨⟨fun z=>⟨z•op (ι₀ X),
    Submodule.mem_span_singleton.2 ⟨z,rfl⟩⟩,fun a b=>i3 (add_smul a b _)⟩,
    fun r z=>i3 (mul_smul r z _)⟩
  have kF:Surjective p:=fun⟨y,hy⟩=>by
   rcases Submodule.mem_span_singleton.1 hy with⟨z,rfl⟩;exact⟨z,rfl⟩
  have kM:ker p=rightAnnihilatorIdeal (ι₀ X):=by
   ext z;exact⟨fun h=>i0 (fun x:principalRightIdeal (ι₀ X)=>x.1.unop) h,fun h=>i3 (i2 h)⟩
  have w3:(ker p).FG:=by
   have:gE Tᵐᵒᵖ (principalRightIdeal (ι₀ X)):=wc;have:ip Tᵐᵒᵖ Tᵐᵒᵖ:=Module.Finite.self Tᵐᵒᵖ
   exact FinitePresentation.fg_ker (R:=Tᵐᵒᵖ) (M:=Tᵐᵒᵖ) (N:=principalRightIdeal (ι₀ X)) p kF
  exact k0 (kM▸w3)
 have ks:¬IsRightCoherentRing T:=fun hR =>kv (hR _ (Submodule.fg_span_singleton _))
 have kL:¬gF R M:=fun hG=>by
  have hfg:=hG 1 ![0] ![ι₀ X] fun i=>by fin_cases i;exact(⟨X,rfl⟩:ι₀ X∈(gu R M).range)
  let π:(Fin 1->Tᵐᵒᵖ) →ₗ[Tᵐᵒᵖ] Tᵐᵒᵖ :=⟨⟨fun f=>f 0,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  have kN:Submodule.map π (rightSyzygySubmodule ![ι₀ X]) =rightAnnihilatorIdeal (ι₀ X):=by
   ext z;simp only[mem_map,rightSyzygySubmodule,Submodule.mem_mk,
    mem_mk,AddSubsemigroup.mem_mk,Set.mem_ofPred_eq,Fin.sum_univ_one,
    cons_val_zero,rightAnnihilatorIdeal]
   exact⟨fun⟨f,hf,hz⟩=>hz▸hf,fun hz=>⟨fun _=>z,hz,rfl⟩⟩
  exact k0 (kN▸hfg.map π)
 let χ:K →+* k :={
   toFun:=fun z=>(aw 0 z).eval 0,
   map_one':=by change(aw 0 (ay R M 0 1)).eval 0=1;rw[aJ];simp,
   map_mul':=fun a b=>by
    have V:∀ m z,aw 0 (ar R M m*z)=0:=fun m z =>
     bd (motive:=fun w=>aw 0 (ar R M m*w)=0) z (by simp)
      (fun n y=>by rw[bx,bp,aC (succ_ne_zero n)])
      (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,add_zero])
    have km:∀ r m z,aw 0 (ao R M r*(ar R M m*z))=0:=fun r m z=>by rw[←mul_assoc,←bM];exact V _ _
    have k4:a*b=ao R M (aw 0 a*aw 0 b) +(ao R M (aw 0 a)*(e*sh₁ b)+ao R M (aw 0 a)*(B*sh₂ b) +
      e*(sh₁ a*b)+B*(sh₂ a*b)):=by
     have h1:a*b=ao R M (aw 0 a)*b+e*(sh₁ a*b) +B*(sh₂ a*b):=by
      conv_lhs=>arg 1;rw[G a]
      rw[add_mul,add_mul,mul_assoc,mul_assoc]
     have h2:ao R M (aw 0 a)*b =ao R M (aw 0 a*aw 0 b) +ao R M (aw 0 a)*(e*sh₁ b) +
       ao R M (aw 0 a)*(B*sh₂ b):=by
      conv_lhs=>arg 2;rw[G b]
      rw[mul_add,mul_add,←map_mul]
     rw[h1,h2];abel
    have w0:aw 0 (a*b)=aw 0 a*aw 0 b:=by
     rw[k4,map_add,map_add,map_add,map_add,km,km,V,V,
      add_zero,add_zero,add_zero,add_zero];exact aJ 0 _
    exact(i0 (Polynomial.eval 0) w0).trans eval_mul,
   map_zero':=by simp,
   map_add':=fun a b=>by rw[map_add,eval_add]}
 have I:∀ z:K,aw 0 (z*O)=aw 0 z*X ∧sh₁ (z*O)=sh₁ z*O∧sh₂ (z*O)=sh₂ z*O:=fun z=>by
  have V:∀ m w,aw 0 (ar R M m*w)=0:=fun m w =>
   bd (motive:=fun v=>aw 0 (ar R M m*v)=0) w (by simp)
    (fun n y=>by rw[bx,bp,aC (succ_ne_zero n)])
    (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,add_zero])
  have kB:z*O=ao R M (aw 0 z*X) +e*(sh₁ z*O)+B*(sh₂ z*O):=by
   conv_lhs=>rw[G z]
   simp only[add_mul,mul_assoc];rw[←map_mul]
  refine⟨?_,?_,?_⟩
  · rw[kB,map_add,map_add,V,V,add_zero,add_zero];exact aJ 0 _
  · have h0:sh₁ (ao R M (aw 0 z*X))=0:=(J _).1;rw[kB,map_add,map_add,h0,o,H,zero_add,add_zero]
  · have h0:sh₂ (ao R M (aw 0 z*X))=0:=(J _).2;rw[kB,map_add,map_add,h0,F,E,add_zero,zero_add]
 have A:∀ z:K,aw 0 (z*e)=0 ∧sh₁ (z*e)=ao R M (C ((aw 0 z).coeff 0))+sh₁ z*e ∧
  sh₂ (z*e)=sh₂ z*e:=fun z=>by
  have kl:∀ p:R,ao R M p*e=e*ao R M (C (p.coeff 0)) :=fun p=>by
    rw[←bM,←bF];exact i0 (ar R M) (i1 CurveRankTwoBimodule.mk (by simp[e₁]) (by simp[e₁]))
  have V:∀ m w,aw 0 (ar R M m*w)=0:=fun m w =>
   bd (motive:=fun v=>aw 0 (ar R M m*v)=0) w (by simp)
    (fun n y=>by rw[bx,bp,aC (succ_ne_zero n)])
    (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,add_zero])
  have ky:z*e=e*(ao R M (C ((aw 0 z).coeff 0))+sh₁ z*e) +B*(sh₂ z*e):=by
   conv_lhs=>rw[G z]
   rw[add_mul,add_mul,kl,mul_assoc,mul_assoc,←mul_add]
  refine⟨?_,?_,?_⟩
  · rw[ky,map_add,V,V,add_zero]
  · rw[ky,map_add,o,H,add_zero]
  · rw[ky,map_add,F,E,zero_add]
 have Y:∀ d (a b:K),be d a->be d b->a*O+b*e=0 ->a=0∧∃ c:K,b=c*O:=fun d=>by
  induction d with
  | zero =>
   intro a b ha hb k4
   have kx:∀ z:K,be 0 z->z=ao R M (aw 0 z):=fun z hz =>
    fh fun n=>by
     cases n with
     | zero=>exact(aJ 0 _).symm
     | succ n=>rw[hz (n+1) (zero_lt_succ n)];exact(aC (zero_ne_add_one n) _).symm
   have k1:=i0 (aw 0) k4;rw[map_zero,map_add,(I a).1,(A b).1,add_zero] at k1
   have kf:aw 0 a=0:=(mul_eq_zero.1 k1).resolve_right X_ne_zero
   have kk:a=0:=(kx a ha).trans (by rw[kf,map_zero])
   rw[kk,zero_mul,zero_add] at k4;have hs1:=i0 (fun z=>aw 0 (sh₁ z)) k4
   rw[map_zero,map_zero,(A b).2.1,show sh₁ b=0 from by
    rw[kx b hb];exact(J _).1,zero_mul,add_zero] at hs1
   have kd:(aw 0 b).coeff 0=0:=by
    have:C ((aw 0 b).coeff 0)=0:=(aJ 0 _).symm.trans hs1;simpa using i0 (fun p:R=>p.coeff 0) this
   rcases Polynomial.X_dvd_iff.2 kd with⟨q,hq⟩
   exact⟨kk,ao R M q,(kx b hb).trans (by
    rw[hq,mul_comm,map_mul])⟩
  | succ d ih =>
   intro a b ha hb k4;have k1:=i0 (aw 0) k4;rw[map_zero,map_add,(I a).1,(A b).1,add_zero] at k1
   have kf:aw 0 a=0:=(mul_eq_zero.1 k1).resolve_right X_ne_zero;have kT:=i0 sh₂ k4
   rw[map_zero,map_add,(I a).2.2,(A b).2.2] at kT
   rcases ih (sh₂ a) (sh₂ b) (P ha).2 (P hb).2 kT with⟨w8,kI,w5⟩
   have hs1:=i0 sh₁ k4;rw[map_zero,map_add,(I a).2.1,(A b).2.1] at hs1
   have kd:(aw 0 b).coeff 0=0:=by
    have:=i0 (·.coeff 0) (i0 (aw 0) hs1);dsimp only at this;rw[(aw 0).map_zero,coeff_zero] at this
    rw[(aw 0).map_add,(I (sh₁ a)).1,(aw 0).map_add,(A (sh₁ b)).1,add_zero] at this
    have h1:aw 0 (ao R M (C ((aw 0 b).coeff 0))) =C ((aw 0 b).coeff 0):=aJ 0 _
    rw[h1,coeff_add,Polynomial.coeff_mul_X_zero,zero_add,Polynomial.coeff_C_zero] at this;exact this
   rw[kd,map_zero,map_zero,zero_add] at hs1
   rcases ih (sh₁ a) (sh₁ b) (P ha).1 (P hb).1 hs1 with⟨w9,kS,wb⟩
   rcases Polynomial.X_dvd_iff.2 kd with⟨q,hq⟩
   exact⟨(G a).trans (by rw[kf,w9,w8,map_zero,mul_zero,mul_zero,add_zero,add_zero]),
    ao R M q+e*kS+B*kI,
    (G b).trans (by
     rw[hq,mul_comm X q,map_mul,wb,w5,add_mul,add_mul,mul_assoc,mul_assoc])⟩
 have U:∀ z:K,∃ d,be d z:=fun z =>
  bd (motive:=fun w=>∃ d,be d w) z ⟨0,fun _ _=>map_zero _⟩
   (fun n y=>⟨n,fun m hm=>aC (by omega) y⟩)
   (fun u v ⟨k7,kn⟩ ⟨k6,kh⟩=>⟨max k7 k6,fun m hm=>by
    rw[map_add,kn m (by omega),kh m (by omega),add_zero]⟩)
 have ku:χ O=0:=by change(aw 0 (ay R M 0 X)).eval 0=0;rw[aJ 0];exact eval_X
 have ke:∀ m,χ (ar R M m)=0:=fun m=>by
  change(aw 0 (ay R M 1 (b5 R M m 1))).eval 0=0;rw[aC Nat.one_ne_zero];exact eval_zero
 rcases fx0 χ O e B ku (ke e₁) (ke e₂) W k2
  (fun a b h0=>by
   rcases U a with⟨k7,kC⟩;rcases U b with⟨k6,kw⟩
   exact Y (max k7 k6) a b (fun m hm=>kC m (by omega)) (fun m hm=>kw m (by omega)) h0)
  (fun a b c h0=>by
   rw[Z] at h0
   have k1:aw 0 a=0:=by
    have hs:=i0 (aw 0) h0
    have V:∀ m w,aw 0 (ar R M m*w)=0:=fun m w =>
     bd (motive:=fun z=>aw 0 (ar R M m*z)=0) w (by rw[mul_zero,map_zero])
      (fun n y=>by rw[bx,bp,aC (succ_ne_zero n)])
      (fun u v hu hv=>by rw[mul_add,map_add,hu,hv,add_zero])
    rw[map_zero,map_add,map_add,map_add,V,V,V,add_zero,add_zero,add_zero] at hs
    exact(mul_eq_zero.1 ((aJ 0 _).symm.trans hs)).resolve_left X_ne_zero
   have hb:b=-O*sh₂ a:=by
    have:=i0 sh₁ h0
    rw[k1,mul_zero,(ao R M).map_zero,zero_add,sh₁.map_zero,map_add,map_add,
     o,o,H,add_zero,add_comm] at this
    rw[neg_mul];exact eq_neg_of_add_eq_zero_left this
   have hc:c=0:=by
    have:=i0 sh₂ h0
    rwa[k1,mul_zero,(ao R M).map_zero,zero_add,sh₂.map_zero,map_add,map_add,
     F,F,E,add_zero,zero_add] at this
   exact⟨sh₁ a,sh₂ a,(G a).trans (by rw[k1,map_zero,zero_add]),hb,hc⟩)
  (fun a b h0=>⟨by have:=i0 sh₁ h0;rwa[map_zero,map_add,o,H,add_zero] at this,
   by have:=i0 sh₂ h0;rwa[map_zero,map_add,F,E,zero_add] at this⟩) with⟨kR,kY⟩
 have kH:gP T 2 :=⟨aE R M (b1 k),fun h hh hg =>
    kR (ck (show h≤1 by omega) ((br (bX R M) h).1 hg))⟩
 have kQ:gN T 2 :=⟨aM R M (b8 (b1 k)),fun h hh hg =>
    kY (ck (show h≤1 by omega) ((cL (bX R M) h).1 hg))⟩
 exact⟨inferInstance,inferInstance,⟨fb k⟩,kD,ko,kq,kA,kH,kQ,k0,kv,kL,ks,fun h=>ks h.2.1⟩
private lemma dg {S : Type u} [Ring S] [IsNoetherianRing Sᵐᵒᵖ] :
 ∀ n:ℕ,IsNoetherianRing (gG S (ULift.{u} (Fin n)))ᵐᵒᵖ
 | 0=>by
  have e:Sᵐᵒᵖ ≃+* (gG S (ULift.{u} (Fin 0)))ᵐᵒᵖ :=⟨⟨fun s=>op ((bj S).symm s.unop),
    fun x=>op (bj S x.unop),
    fun s =>i2 ((bj S).apply_symm_apply _),
    fun x =>
     i2 ((bj S).symm_apply_apply _)⟩,
    fun a b=>i2 (map_mul _ b.unop a.unop),
    fun a b=>i2 (map_add _ a.unop b.unop)⟩
  exact isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
 | n+1=>by
  let _:=dg (S:=S) n;let _:=dk (gG S (ULift.{u} (Fin n)))
  have e:(gs (gG S (ULift.{u} (Fin n))))ᵐᵒᵖ ≃+*(gG S (ULift.{u} (Fin (n+1))))ᵐᵒᵖ :=
   ⟨⟨fun s=>op ((bG S n).symm s.unop),fun x=>op (bG S n x.unop),fun s =>
     i2 ((bG S n).apply_symm_apply _),
    fun x =>
     i2 ((bG S n).symm_apply_apply _)⟩,
    fun a b=>i2 (map_mul _ b.unop a.unop),
    fun a b=>i2 (map_add _ a.unop b.unop)⟩
  exact isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
private lemma dv {S : Type u} [Ring S] [IsNoetherianRing S] :
 ∀ n:ℕ,IsNoetherianRing (gG S (ULift.{u} (Fin n)))
 | 0=>isNoetherianRing_of_surjective _ _ (bj S).symm.toRingHom (bj S).symm.surjective
 | n+1=>by
  let _:=dv (S:=S) n;let _:=c4 (gG S (ULift.{u} (Fin n)))
  exact isNoetherianRing_of_surjective _ _ (bG S n).symm.toRingHom (bG S n).symm.surjective
private def bO (σ : a6 →+* a6) (a : σ.range →+* σ.range)
  (hτ : ∀ x : σ.range, (a x).1 = σ x.1) : au σ.range a →+* au a6 σ where
 toFun z:=⟨z.c.mapRange Subtype.val rfl⟩
 map_one':=i0 au.mk (mapRange_single (hf:=rfl))
 map_mul' x y:=cG fun k=>by
  have hiter:∀(m:ℕ) (s:σ.range),(a^[m] s).1=σ^[m] s.1:=fun m=>by
   induction m with
   | zero=>exact fun _=>rfl
   | succ m ih =>intro s;rw[iterate_succ_apply',iterate_succ_apply',hτ,ih]
  change((x*y).c k).1=_;rw[dX,dX];simp_rw [coe_finsetSum]
  have hsup:∀ z:au σ.range a,(z.c.mapRange Subtype.val (rfl:(0:σ.range).1=0)).support=z.c.support :=
   fun z=>by
    ext m;simp only[Finsupp.mem_support_iff,Finsupp.mapRange_apply,ne_eq]
    exact not_congr ⟨fun h=>i3 h,i0 Subtype.val⟩
  rw[hsup x,hsup y];refine sum_congr rfl fun m _=>sum_congr rfl fun l _=>?_
  split_ifs
  · change(a^[l] (x.c m)).1*(y.c l).1=_;exact i0 (· * (y.c l).1) (hiter l (x.c m))
  · rfl
 map_zero':=i0 au.mk mapRange_zero
 map_add' x y:=i0 au.mk (mapRange_add (fun _ _=>rfl) x.c y.c)
private lemma c9 (σ : a5 →+* a5) (τ : σ.range →+* σ.range)
 (kg : ∀ x : σ.range, (τ x).1 = σ x.1) (kv : IsNoetherianRing (au σ.range τ)ᵐᵒᵖ)
 (kd : ∀ (n q : ℕ) (a : Fin q → gG (au σ.range τ) (ULift.{u} (Fin n)))
  (h : Fin q → gG (au a5 σ) (ULift.{u} (Fin n))),
  let ι : gG (au σ.range τ) (ULift.{u} (Fin n)) →+* gG (au a5 σ) (ULift.{u} (Fin n)) :=
   mapRingHom _ (bO σ τ kg)
  ∑ j, ι (a j) * h j = 0 →
  ∃ (l : ℕ) (c : Fin l → Fin q → gG (au σ.range τ) (ULift.{u} (Fin n)))
   (w : Fin l → gG (au a5 σ) (ULift.{u} (Fin n))),
   (∀ ν, ∑ j, a j * c ν j = 0) ∧ ∀ j, h j = ∑ ν, ι (c ν j) * w ν) :
 gL (gA a5 σ):=by
 classical
 rw[de (bw a5 σ)];refine ct fun n=>?_
 let J:=ULift.{u} (Fin n);let S:=σ.range;let TS:=au S τ;let O:=au a5 σ
 let A:=gG TS J;let B:=gG O J;let RY:=gG a5 J
 have ks:IsRightCoherentRing B:=by
  rw[cd];intro q f
  have kF:∀(m:ℕ) (s:S),(τ^[m] s).1=σ^[m] s.1:=fun m=>by
   induction m with
   | zero=>exact fun _=>rfl
   | succ m ih =>intro s;rw[iterate_succ_apply',iterate_succ_apply',kg,ih]
  let e:TS →+* O:=bO σ τ kg;let ι:A →+* B:=mapRingHom _ e
  let j0:a5 →+* O :={
    toFun:=aG 0,map_one':=rfl,
    map_mul':=fun a b=>by rw[bg,zero_add,iterate_zero_apply],
    map_zero':=c8 0,map_add':=e0 0}
  let i:RY →+* B:=mapRingHom _ j0;let o:B:=single 0 (aG 1 1)
  let D:O →+ TS :=⟨⟨fun z=>⟨z.c.mapRange (fun r=>(⟨σ r,⟨r,rfl⟩⟩:S)) (i3 σ.map_zero)⟩,
    i0 au.mk mapRange_zero⟩,fun x y=>i0 au.mk (mapRange_add (fun a b=>i3 (σ.map_add a b)) x.c y.c)⟩
  let F:B->A:=fun z=>ofCoeff (Finsupp.mapRange D (map_zero D) z.coeff)
  have kl:∀(x y:B),x*(o*y)=o*(ι (F x)*y):=fun x y=>by
   have kC:∀(α β:J →₀ ℕ) (u v:O),(single α u:B)*(o*single β v) =
     o*(ι (single α (D u))*single β v):=by
    intro α β u v
    have kE:∀(u' v':O),u'*(aG 1 1*v')=aG 1 1*(e (D u')*v'):=by
     rintro⟨u'⟩ ⟨v'⟩
     induction u' using induction_linear with
     | zero=>change(0:O)*_ = _*(e (D 0)*_);simp
     | add a b ha hb =>
      change((⟨a⟩:O)+⟨b⟩)*(aG 1 1*⟨v'⟩) =aG 1 1*(e (D ((⟨a⟩:O)+⟨b⟩))*⟨v'⟩)
      rw[add_mul,map_add,map_add,add_mul,mul_add,ha,hb]
     | single k r =>
      induction v' using induction_linear with
      | zero=>change _*(aG 1 1*(0:O))=_*(_*(0:O));simp
      | add a b ha hb =>
       have ky:(aG k r:O)*(aG 1 1*⟨a⟩) =aG 1 1*(e (D (aG k r))*⟨a⟩):=ha
       have kw:(aG k r:O)*(aG 1 1*⟨b⟩) =aG 1 1*(e (D (aG k r))*⟨b⟩):=hb
       change(aG k r:O)*(aG 1 1*((⟨a⟩:O)+⟨b⟩)) =aG 1 1*(e (D (aG k r))*((⟨a⟩:O)+⟨b⟩))
       rw[mul_add,mul_add,mul_add,mul_add,ky,kw]
      | single m c =>
       change(aG k r:O)*(aG 1 1*aG m c) =aG 1 1*(e (D (aG k r))*aG m c)
       have ku:e (D (aG k r))=aG k (σ r) :=i0 au.mk (by simp[D,aG])
       rw[ku,bg,bg,bg,bg,ds,one_mul,ds,one_mul,←iterate_succ_apply,show k+(1+m)=1+(k+m) by omega,
        show 1+m=m+1 by omega]
    dsimp only[o,ι]
    rw[mapRingHom_single,single_mul_single,zero_add,single_mul_single,single_mul_single,
     single_mul_single,zero_add,kE u v]
   have k0:∀ x₁ x₂,F (x₁+x₂)=F x₁+F x₂:=fun x₁ x₂ =>
    coeffAddEquiv.injective (i8 fun α=>by
     change D (x₁.coeff α+x₂.coeff α)=D (x₁.coeff α)+D (x₂.coeff α);exact map_add ..)
   induction x using AddMonoidAlgebra.induction_linear with
   | zero =>have h0:F 0=0:=i0 ofCoeff mapRange_zero;rw[h0,map_zero,zero_mul,zero_mul,mul_zero]
   | add x₁ x₂ N I=>rw[add_mul,k0,map_add,add_mul,mul_add,N,I]
   | single α u =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add kK kL N I=>rw[mul_add,mul_add,mul_add,mul_add,N,I]
    | single β v =>
     have:F (single α u)=single α (D u) :=i0 ofCoeff (mapRange_single (hf:=map_zero D))
     rw[this];exact kC α β u v
  have K:∀(w:B) α,(o*w).coeff α=aG 1 1*w.coeff α:=fun w α=>by
   induction w using AddMonoidAlgebra.induction_linear with
   | zero=>rw[mul_zero];exact(mul_zero _).symm
   | add a b ha hb =>
    rw[mul_add];change(o*a).coeff α+(o*b).coeff α=aG 1 1*(a.coeff α+b.coeff α);rw[ha,hb,mul_add]
   | single β v =>
    dsimp only[o];rw[single_mul_single,zero_add]
    change Finsupp.single β (aG 1 1*v) α=aG 1 1*Finsupp.single β v α;by_cases k6:β=α
    · subst k6;simp
    · simp[single_eq_of_ne' k6]
  have k4:∀ x:B,o*x=0->x=0:=fun x hx =>
   coeffAddEquiv.injective (i8 fun α=>fB (by
    change aG 1 1*x.coeff α=aG 1 1*0;rw[mul_zero,←K x α,hx];rfl))
  let P:B->RY :=fun z=>ofCoeff (Finsupp.mapRange (fun u=>u.c 0) rfl z.coeff)
  let ka:O →+ O :=⟨⟨fun u=>⟨onFinset (u.c.support.image Nat.pred) (fun m=>u.c (m+1))
    fun m hm=>Finset.mem_image.2 ⟨m+1,Finsupp.mem_support_iff.2 hm,rfl⟩⟩,cG fun _=>rfl⟩,
    fun _ _=>cG fun _=>rfl⟩
  let Q:B->B :=fun z=>ofCoeff (Finsupp.mapRange ka (map_zero ka) z.coeff)
  have Y:∀ z:B,z=i (P z)+o*Q z:=fun z =>
   coeffAddEquiv.injective (i8 fun α=>cG fun m=>by
    have ht:(o*Q z).coeff α=aG 1 1*ka (z.coeff α):=K (Q z) α
    change(z.coeff α).c m=((i (P z)).coeff α).c m+((o*Q z).coeff α).c m;rw[ht]
    have hj:(i (P z)).coeff α=aG 0 ((z.coeff α).c 0):=by
     have:∀ w:RY,(i w).coeff α=aG 0 (w.coeff α):=fun w=>by
      induction w using AddMonoidAlgebra.induction_linear with
      | zero=>rw[map_zero];exact(c8 0).symm
      | add a b ha hb =>
       rw[map_add];change(i a).coeff α+(i b).coeff α=aG 0 (a.coeff α+b.coeff α);rw[ha,hb,e0]
      | single β r =>
       dsimp only[i];rw[mapRingHom_single]
       change Finsupp.single β (aG 0 r) α=aG 0 (Finsupp.single β r α);by_cases k6:β=α
       · subst k6;simp
       · simp[single_eq_of_ne' k6,c8]
     exact this (P z)
    rw[hj]
    cases m with
    | zero =>rw[e1,add_zero];exact(single_eq_same (a:=0) (b:=(z.coeff α).c 0)).symm
    | succ m =>
     rw[ep];have h0:(aG (σ:=σ) 0 ((z.coeff α).c 0)).c (m+1)=0 :=single_eq_of_ne' (zero_ne_add_one m)
     have kB:(ka (z.coeff α)).c m=(z.coeff α).c (m+1):=rfl;rw[h0,kB,zero_add])
  let _:IsNoetherianRing Aᵐᵒᵖ:=dg n;let _:IsNoetherianRing RY:=dv n
  let _:IsNoetherianRing RYᵐᵒᵖ:=by
   have kh:∀ x y:RY,x*y=y*x:=fun x y=>by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add a b ha hb=>rw[add_mul,mul_add,ha,hb]
    | single α r =>
     induction y using AddMonoidAlgebra.induction_linear with
     | zero=>simp
     | add a b ha hb=>rw[mul_add,add_mul,ha,hb]
     | single β s=>simp[mul_comm]
   let ec:RY ≃+* RYᵐᵒᵖ :=⟨⟨op,unop,fun _=>rfl,fun _=>rfl⟩,fun x y=>i2 (kh x y),fun _ _=>rfl⟩
   exact isNoetherianRing_of_surjective _ _ ec.toRingHom ec.surjective
  let KA:gM Aᵐᵒᵖ (Fin q->Aᵐᵒᵖ):=rightSyzygySubmodule fun j=>F (f j)
  have kA:KA.FG:=IsNoetherian.noetherian KA;rcases kA with⟨sA,km⟩
  let G0:gM RYᵐᵒᵖ (Fin q->RYᵐᵒᵖ) :={
    carrier:={p | ∃ h:Fin q->B,∑ j,f j*(i (p j).unop+o*h j)=0},
    zero_mem':=⟨0,by simp⟩,
    add_mem':=fun{kb kc} ⟨N,ki⟩ ⟨I,ke⟩=>⟨N+I,by
     have:∀ j,f j*(i (kb j+kc j).unop+o*(N j+I j)) =
      f j*(i (kb j).unop+o*N j)+f j*(i (kc j).unop+o*I j) :=
      fun j=>by simp only[unop_add,map_add,mul_add];abel
     dsimp only[Pi.add_apply];rw[sum_congr rfl fun j _=>this j,iv,ki,ke,add_zero]⟩,
    smul_mem':=fun r {p} ⟨h,hh⟩=>⟨fun j=>h j*i r.unop,by
     have:∀ j,f j*(i (r•p j).unop+o*(h j*i r.unop)) =f j*(i (p j).unop+o*h j)*i r.unop:=fun j=>by
      change f j*(i ((p j).unop*r.unop)+o*(h j*i r.unop))=_
      simp only[map_mul,mul_add,add_mul,mul_assoc]
     dsimp only[Pi.smul_apply];rw[sum_congr rfl fun j _=>this j,←sum_mul,hh,zero_mul]⟩}
  rcases(IsNoetherian.noetherian G0:G0.FG) with⟨s0,kr⟩
  have k1:∀ p∈s0,∃ h:Fin q->B,∑ j,f j*(i (p j).unop+o*h j)=0 :=fun p kj=>by
    have hm:p∈G0:=kr▸io (Finset.mem_coe.2 kj);exact hm
  choose G k9 using k1
  let W:gI (Fin q->Bᵐᵒᵖ):=s0.attach.image fun g =>fun j=>op (i (g.1 j).unop+o*G g.1 g.2 j)
  let Z:gI (Fin q->Bᵐᵒᵖ):=sA.image fun u =>fun j=>op (o*ι (u j).unop)
  refine⟨W ∪ Z,le_antisymm ?_ fun g hg=>?_⟩
  · rw[Submodule.span_le];intro x hx;rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with kn | kk
    · rcases Finset.mem_image.1 kn with⟨g,_,rfl⟩
      exact k9 g.1 g.2
    · rcases Finset.mem_image.1 kk with⟨u,hu,rfl⟩
      have kf:∑ j,F (f j)*(u j).unop=0:=by have hm:u∈KA:=km▸io (Finset.mem_coe.2 hu);exact hm
      change ∑ j,f j*(o*ι (u j).unop)=0
      have k5:(∑ j,f j*(o*ι (u j).unop))=o*ι (∑ j,F (f j)*(u j).unop):=by
       rw[map_sum,mul_sum];refine sum_congr rfl fun j _=>?_
       rw[kl,map_mul]
      rw[k5,kf,map_zero,mul_zero]
  · let p:Fin q->RYᵐᵒᵖ:=fun j=>op (P (g j).unop)
    have R:p∈span RYᵐᵒᵖ (s0:Set _):=by
     rw[kr];refine⟨fun j=>Q (g j).unop,?_⟩
     simpa only[p,unop_op,←Y] using (show ∑ j,f j*(g j).unop=0 from hg)
    rcases Submodule.mem_span_finset.1 R with⟨r,_,hr⟩
    let E:Fin q->Bᵐᵒᵖ:=∑ x∈s0.attach,op (i (r x.1).unop) •(fun j=>op (i (x.1 j).unop+o*G x.1 x.2 j))
    have L:E∈span Bᵐᵒᵖ (↑(W ∪ Z)) :=Submodule.sum_mem _ fun x hx=>Submodule.smul_mem _ _ (io
      (Finset.mem_coe.2 (mem_union_left _ (mem_image_of_mem _ hx))))
    have H:∀ j,((g-E) j).unop =
     o*(Q (g j).unop - ∑ x∈s0.attach,G x.1 x.2 j*i (r x.1).unop):=fun j=>by
     have kx:=i0 (fun v:Fin q->RYᵐᵒᵖ=>i (v j).unop) hr
     have T:∀(t:gI {x // x∈s0}) (φ:{x // x∈s0}->Bᵐᵒᵖ),(∑ x∈t,φ x).unop=∑ x∈t,(φ x).unop:=fun t φ=>by
      induction t using induction_on with
      | empty=>rfl
      | insert a t M ih=>rw[iu M,iu M,unop_add,ih]
     have k7:∀ t:gI (Fin q->RYᵐᵒᵖ),(∑ x∈t,r x•x j).unop=∑ x∈t,(x j).unop*(r x).unop:=fun t=>by
      induction t using induction_on with
      | empty=>rfl
      | insert a t M ih=>rw[iu M,iu M,unop_add,ih];rfl
     have kp:(∑ x∈s0,i (x j).unop*i (r x).unop)=i (P (g j).unop):=by
      have k8:(∑ x∈s0,r x•x) j=∑ x∈s0,r x•x j:=Finset.sum_apply j _ _
      have h1:i ((∑ x∈s0,r x•x j).unop)=i (P (g j).unop):=by rw[←k8];exact kx
      rw[k7 s0,map_sum] at h1;simpa only[map_mul] using h1
     have kH:(E j).unop=∑ x∈s0.attach,(i (x.1 j).unop+o*G x.1 x.2 j)*i (r x.1).unop:=by
      have k8:E j=∑ x∈s0.attach,op (i (r x.1).unop) •
       op (i (x.1 j).unop+o*G x.1 x.2 j):=Finset.sum_apply j _ _
      rw[k8,T s0.attach];rfl
     have kJ:∑ x∈s0.attach,(i (x.1 j).unop+o*G x.1 x.2 j)*i (r x.1).unop =
      (∑ x∈s0.attach,i (x.1 j).unop*i (r x.1).unop) +o*∑ x∈s0.attach,G x.1 x.2 j*i (r x.1).unop:=by
      rw[mul_sum,←iv];exact sum_congr rfl fun x _=>by rw[add_mul,mul_assoc]
     have kq:(∑ x∈s0.attach,i (x.1 j).unop*i (r x.1).unop) =i (P (g j).unop) :=
      (sum_attach s0 (fun x=>i (x j).unop*i (r x).unop)).trans kp
     change(g j).unop-(E j).unop=_;rw[kH,kJ,kq,mul_sub];conv_lhs=>arg 1;rw[Y (g j).unop]
     abel
    let h':Fin q->B:=fun j =>Q (g j).unop - ∑ x∈s0.attach,G x.1 x.2 j*i (r x.1).unop
    have k2:span Bᵐᵒᵖ ((W ∪ Z:gI _):Set _) ≤
     rightSyzygySubmodule f:=by
     rw[Submodule.span_le];intro x hx;rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with kn | kk
     · rcases Finset.mem_image.1 kn with⟨y,_,rfl⟩;exact k9 y.1 y.2
     · rcases Finset.mem_image.1 kk with⟨u,hu,rfl⟩
       have kf:∑ j,F (f j)*(u j).unop=0:=by have hm:u∈KA:=km▸io (Finset.mem_coe.2 hu);exact hm
       change ∑ j,f j*(o*ι (u j).unop)=0
       have k5:(∑ j,f j*(o*ι (u j).unop))=o*ι (∑ j,F (f j)*(u j).unop):=by
        rw[map_sum,mul_sum];refine sum_congr rfl fun j _=>?_
        rw[kl,map_mul]
       rw[k5,kf,map_zero,mul_zero]
    have U:g-E∈rightSyzygySubmodule f :=Submodule.sub_mem _ hg (k2 L)
    have k3:∑ j,ι (F (f j))*h' j=0:=k4 _ (by
     rw[mul_sum]
     have k5:(∑ j,o*(ι (F (f j))*h' j))=∑ j,f j*((g-E) j).unop :=
      sum_congr rfl fun j _=>by rw[←kl,H j]
     rw[k5];exact U)
    rcases kd n q (fun j=>F (f j)) h' k3 with⟨l,c,w,hc,kG⟩
    have V:g-E∈span Bᵐᵒᵖ (↑(W ∪ Z)):=by
     have kt:∀ ν:Fin l,∃ d:(Fin q->Aᵐᵒᵖ)->Aᵐᵒᵖ,(fun j=>op (c ν j))=∑ u∈sA,d u•u:=fun ν=>by
      have hm:(fun j=>op (c ν j))∈span Aᵐᵒᵖ (sA:Set _) :=km▸hc ν
      rcases Submodule.mem_span_finset.1 hm with⟨d,_,hd⟩;exact⟨d,hd.symm⟩
     choose d hd using kt
     have kI:g-E=∑ u∈sA,op (∑ ν:Fin l,ι (d ν u).unop*w ν) •(fun j=>op (o*ι (u j).unop)):=by
      ext j;apply i2
      have kz:∀(t:gI (Fin q->Aᵐᵒᵖ)) (φ:(Fin q->Aᵐᵒᵖ)->Bᵐᵒᵖ),
       (∑ x∈t,φ x).unop=∑ x∈t,(φ x).unop:=fun t φ=>by
       induction t using induction_on with
       | empty=>rfl
       | insert a t M ih=>rw[iu M,iu M,unop_add,ih]
      have kD:∀ ν,c ν j=∑ u∈sA,(u j).unop*(d ν u).unop:=fun ν=>by
       have:=i0 (fun v:Fin q->Aᵐᵒᵖ=>(v j).unop) (hd ν)
       simp only[Finset.sum_apply] at this;refine this.trans ?_
       have:∀ t:gI (Fin q->Aᵐᵒᵖ),(∑ u∈t,d ν u•u j).unop=∑ u∈t,(u j).unop*(d ν u).unop:=fun t=>by
        induction t using induction_on with
        | empty=>rfl
        | insert a t M ih=>rw[iu M,iu M,unop_add,ih];rfl
       exact this sA
      change((g-E) j).unop=_
      have ko:((∑ u∈sA,op (∑ ν:Fin l,ι (d ν u).unop*w ν) •(fun j'=>op (o*ι (u j').unop))) j).unop =
       o*∑ u∈sA,∑ ν:Fin l,ι (u j).unop*(ι (d ν u).unop*w ν):=by
       have k8:(∑ u∈sA,op (∑ ν:Fin l,ι (d ν u).unop*w ν) •(fun j'=>op (o*ι (u j').unop))) j =
        ∑ u∈sA,op (∑ ν:Fin l,ι (d ν u).unop*w ν) •op (o*ι (u j).unop):=Finset.sum_apply j _ _
       rw[k8,kz sA,mul_sum];refine sum_congr rfl fun u _=>?_
       change(o*ι (u j).unop)*(∑ ν:Fin l,ι (d ν u).unop*w ν) =
        o*∑ ν:Fin l,ι (u j).unop*(ι (d ν u).unop*w ν)
       rw[mul_assoc,mul_sum]
      rw[ko,H j,show Q (g j).unop-_ = h' j from rfl,kG j,sum_comm]
      refine i0 (o * ·) (sum_congr rfl fun ν _=>?_)
      rw[kD ν,map_sum,sum_mul];exact sum_congr rfl fun u _=>by rw[map_mul,mul_assoc]
     rw[kI]
     exact Submodule.sum_mem _ fun u hu=>Submodule.smul_mem _ _ (io
      (Finset.mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hu))))
    simpa using Submodule.add_mem _ V L
 exact(aX (fg O J)).1 ks
private lemma eh (K : Type u) [h4 K] (p : K →+* K) :
 IsNoetherianRing (au K p)ᵐᵒᵖ:=by
 classical
 rw[isNoetherianRing_iff_ideal_fg];intro I;by_cases hI:I = ⊥
 · subst hI;exact⟨∅,by simp⟩
 · have A:∃ d:ℕ,∃ g:au K p,op g∈I∧g≠0 ∧g.c.support.sup id=d:=by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hI with⟨x,hx,Z⟩
    exact⟨x.unop.c.support.sup id,x.unop,hx,fun h=>Z (i2 h),rfl⟩
   let d:=Nat.find A;rcases Nat.find_spec A with⟨g,T,W,M⟩
   have b:g.c d≠0:=by
    have v:g.c.support.Nonempty:=Finsupp.support_nonempty_iff.2 fun h =>W (cG fun n=>by rw[h];rfl)
    have L:g.c.support.max' v=d :=(le_antisymm (le_sup (f:=id) (max'_mem _ v))
      (sup_le fun m e=>le_max' _ m e)).trans M
    exact Finsupp.mem_support_iff.1 (L▸max'_mem _ v)
   have a:∀ m∈g.c.support,m≤d:=fun m e=>by
    have:m≤g.c.support.sup id:=le_sup (f:=id) e;rwa[M] at this
   have O:∀ m>d,g.c m=0:=fun m e=>Finsupp.notMem_support_iff.1 fun h =>Nat.not_le_of_lt e (a m h)
   refine⟨{op g},le_antisymm (by
    rw[Ideal.span_le];intro z hz;rw[coe_singleton,Set.mem_singleton_iff] at hz;rwa[hz]) ?_⟩
   suffices ∀ D (f:au K p),(∀ m>D,f.c m=0)->op f∈I ->op f∈Ideal.span ({op g}:Set (au K p)ᵐᵒᵖ) from
    fun x hx=>by
     have e:=this (x.unop.c.support.sup id) x.unop
      (fun m e=>Finsupp.notMem_support_iff.1 fun h =>
       Nat.not_le_of_lt e (le_sup (f:=id) h)) hx
     rwa[coe_singleton]
   intro D;induction D using Nat.strong_induction_on with
   | h D ih =>
    intro f r w;by_cases y:f=0
    · subst y;exact Submodule.zero_mem _
    · by_cases P:D<d
      · have J:f.c.support.sup id≤D:=sup_le fun m e=>by
         by_contra S;exact(Finsupp.mem_support_iff.1 e) (r m (Nat.lt_of_not_ge S))
        exact False.elim (Nat.find_min A (lt_of_le_of_lt J P) ⟨f,w,y,rfl⟩)
      · by_cases s:f.c D=0
        · cases D with
           | zero =>
            exact False.elim (y (cG fun m=>by
             cases m with | zero=>exact s | succ m=>exact r _ (zero_lt_succ m)))
           | succ B =>
            exact ih B (lt_succ_self B) f (fun m e=>by
             by_cases he:m=B+1
             · exact he▸s
             · exact r m (by omega)) w
        · let m:=D-d
          have t:p^[m] (g.c d)≠0:=fun h0 =>
           b ((RingHom.injective p).iterate m (h0.trans (cw p m).symm))
          let q:au K p:=aG m ((p^[m] (g.c d))⁻¹*f.c D);let E:au K p:=f-g*q
          have H:∀ k ≥ D,(g*q).c k=if k=D then f.c D else 0:=fun k hk=>by
           rw[dX];split_ifs with R
           · have V:(p^[m] (g.c d))⁻¹*f.c D≠0 :=mul_ne_zero (inv_ne_zero t) s
             have o:q.c.support={m}:=by ext i;simp[q,aG,V]
             rw[R,sum_eq_single d (fun j U k1=>sum_eq_zero fun l Q =>
              if_neg (by
               have Y:l=m:=Finset.mem_singleton.1 (o▸Q);have k0:j≤d:=a j U;omega))
              (fun h=>False.elim (h (Finsupp.mem_support_iff.2 b))),
              o,sum_singleton,if_pos (by omega)]
             dsimp only[q,aG];rw[single_eq_same,←mul_assoc,mul_inv_cancel₀ t,one_mul]
           · refine sum_eq_zero fun j U=>sum_eq_zero fun l Q=>if_neg ?_
             have Y:l=m:=Finset.mem_singleton.1 (Finsupp.support_single_subset Q)
             have k0:j≤d:=a j U;omega
          have N:op E∈I :=I.sub_mem w (show op q•op g∈I from I.smul_mem _ T)
          have G:op E∈Ideal.span ({op g}:Set _):=by
           cases D with
           | zero =>
            have:E=0:=cG fun k=>by
             change f.c k-(g*q).c k=0;rw[H k (zero_le k)]
             cases k with
             | zero=>simp
             | succ k=>rw[if_neg (succ_ne_zero k),r _ (zero_lt_succ k),sub_zero]
            rw[this];exact Submodule.zero_mem _
           | succ B =>
            refine ih B (lt_succ_self B) E (fun k hk=>?_) N
            change f.c k-(g*q).c k=0;rw[H k (by omega)]
            split_ifs with he
            · rw[he,sub_self]
            · rw[r k (by omega),sub_zero]
          have F:op f =op E+op q•op g :=i2 (sub_add_cancel f (g*q)).symm
          rw[F];exact Submodule.add_mem _ G (Submodule.smul_mem _ _ (io rfl))
private lemma cu
 (σ : a5 →+* a5) (hK : IsField σ.range) : gL (gA a5 σ):=by
 let K:=σ.range;let _:h4 K:=hK.toField
 let o:K →+* K :=⟨⟨⟨fun x=>⟨σ x.1,⟨x.1,rfl⟩⟩,i3 σ.map_one⟩,fun a b=>i3 (σ.map_mul a.1 b.1)⟩,
   i3 σ.map_zero,
   fun a b=>i3 (σ.map_add a.1 b.1)⟩
 let b:=Basis.ofVectorSpace K a5;let idx:=Basis.ofVectorSpaceIndex K a5;refine c9 σ o (fun _=>rfl)
  (eh K o) fun n q a h k0=>?_
 classical
 let T:gG (au K o) (ULift.{u} (Fin n)) →+*gG (au a5 σ) (ULift.{u} (Fin n)) :=
  mapRingHom _ (bO σ o fun _=>rfl)
 let J:=ULift.{u} (Fin n);let A:=gG (au K o) J;let B:=gG (au a5 σ) J
 let d:idx->au a5 σ->au K o:=fun i u =>⟨u.c.mapRange (fun r=>b.repr r i) (by simp)⟩
 have g:∀ i,d i 0=0:=fun _=>i0 au.mk mapRange_zero
 let e:idx->B->A:=fun i z =>ofCoeff (Finsupp.mapRange (d i) (g i) z.coeff)
 have H:∀ i (x:A) (y:B),e i (T x*y)=x*e i y:=fun i x y=>by
  have I:∀ y₁ y₂,e i (y₁+y₂)=e i y₁+e i y₂:=fun y₁ y₂ =>
   coeffAddEquiv.injective (i8 fun α=>cG fun m=>by
    change b.repr ((y₁.coeff α).c m+(y₂.coeff α).c m) i =
     b.repr ((y₁.coeff α).c m) i+b.repr ((y₂.coeff α).c m) i;simp[map_add])
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>rw[map_zero,zero_mul,zero_mul];exact i0 ofCoeff mapRange_zero
  | add x₁ x₂ L F =>rw[map_add,add_mul,I,add_mul,L,F]
  | single α u =>
   induction y using AddMonoidAlgebra.induction_linear with
   | zero =>have Y:e i 0=0:=i0 ofCoeff mapRange_zero;rw[mul_zero,Y,mul_zero]
   | add y₁ y₂ L F=>rw[mul_add,I,I,mul_add,L,F]
   | single β v =>
    rcases u with⟨u⟩;rcases v with⟨v⟩
    have k3:∀(γ:J →₀ ℕ) (w:au a5 σ),e i (single γ w) =single γ (d i w):=fun _ _ =>
     i0 ofCoeff (mapRange_single (hf:=g i))
    dsimp only[T]
    rw[mapRingHom_single,single_mul_single,k3,k3,single_mul_single];refine i0 (single (α+β)) ?_
    induction u using induction_linear with
    | zero =>
     change d i (bO σ o (fun _=>rfl) 0*⟨v⟩) =(0:au K o)*d i ⟨v⟩
     rw[map_zero,zero_mul,zero_mul,g]
    | add D E N M =>
     have l:∀ w₁ w₂,d i (w₁+w₂)=d i w₁+d i w₂ :=fun w₁ w₂=>i0 au.mk
       (mapRange_add (fun _ _=>by simp) w₁.c w₂.c)
     change d i (bO σ o (fun _=>rfl) ((⟨D⟩:au K o)+⟨E⟩)*⟨v⟩) =((⟨D⟩:au K o)+⟨E⟩)*d i ⟨v⟩
     rw[map_add,add_mul,l,add_mul,N,M]
    | single k s =>
     have l:∀ w₁ w₂,d i (w₁+w₂)=d i w₁+d i w₂ :=fun w₁ w₂=>i0 au.mk
       (mapRange_add (fun _ _=>by simp) w₁.c w₂.c)
     induction v using induction_linear with
     | zero =>change d i (_*(0:au a5 σ))=_*d i 0;rw[mul_zero,g,mul_zero]
     | add P Q U W =>
      change d i (_*((⟨P⟩:au a5 σ)+⟨Q⟩)) =_*d i ((⟨P⟩:au a5 σ)+⟨Q⟩);rw[mul_add,l,l,mul_add,U,W]
     | single m r =>
      have V:bO σ o (fun _=>rfl) (aG k s)=aG k s.1 :=i0 au.mk (mapRange_single (hf:=rfl))
      have k7:d i (aG m r)=aG m (b.repr r i) :=i0 au.mk (mapRange_single (hf:=by simp))
      change d i (bO σ o (fun _=>rfl) (aG k s)*aG m r) =aG k s*d i (aG m r)
      rw[V,k7,bg,bg];apply i0 au.mk
      change(Finsupp.single (k+m) (σ^[m] s.1*r)).mapRange _ _ =
       Finsupp.single (k+m) (o^[m] s*b.repr r i)
      rw[mapRange_single];congr 1
      have k5:∀ t,(o^[t] s).1=σ^[t] s.1:=fun t=>by
       induction t with
       | zero=>rfl
       | succ t ih =>rw[iterate_succ_apply',iterate_succ_apply'];exact i0 σ ih
      have k6:σ^[m] s.1*r=(o^[m] s)•r:=i0 (· * r) (k5 m).symm
      rw[k6,map_smul,Finsupp.smul_apply,smul_eq_mul]
 let S:gI idx:=Finset.univ.biUnion fun j =>
  (h j).coeff.support.biUnion fun α =>
   ((h j).coeff α).c.support.biUnion fun m=>(b.repr (((h j).coeff α).c m)).support
 let p:Fin (Fintype.card S) ≃ S:=(Fintype.equivFin S).symm
 refine⟨Fintype.card S,fun ν j=>e (p ν).1 (h j),
  fun ν=>single 0 (aG 0 (b (p ν).1)),fun ν=>?_,fun j=>?_⟩
 · have I:∀ y₁ y₂,e (p ν).1 (y₁+y₂)=e (p ν).1 y₁+e (p ν).1 y₂ :=
    fun y₁ y₂=>coeffAddEquiv.injective (i8 fun α=>cG fun m=>by
     change b.repr (((y₁.coeff α).c m)+((y₂.coeff α).c m)) (p ν).1 =
      b.repr ((y₁.coeff α).c m) (p ν).1+b.repr ((y₂.coeff α).c m) (p ν).1
     simp[map_add])
   have R:∀(t:gI (Fin q)) (φ:Fin q->B),e (p ν).1 (∑ j∈t,φ j)=∑ j∈t,e (p ν).1 (φ j):=fun t φ=>by
    induction t using induction_on with
    | empty =>rw[sum_empty,sum_empty];exact i0 ofCoeff mapRange_zero
    | insert j t k1 ih=>rw[iu k1,iu k1,I,ih]
   have h1:=i0 (e (p ν).1) k0;have Y:e (p ν).1 0=0:=i0 ofCoeff mapRange_zero;rw[R,Y] at h1
   exact(sum_congr rfl fun j _=>(H (p ν).1 _ _).symm).trans h1
 · apply coeffAddEquiv.injective;apply i8;intro α;apply cG
   intro m
   have G:∀(t:gI (Fin (Fintype.card S))) (φ:Fin (Fintype.card S)->B),
    ((∑ x∈t,φ x).coeff α).c m=∑ x∈t,((φ x).coeff α).c m:=fun t φ=>by
    induction t using induction_on with
    | empty=>rfl
    | insert x t k2 ih=>rw[iu k2,iu k2];exact i0 (((φ x).coeff α).c m + ·) ih
   have O:∀(x:A) (r:a5),((T x*single 0 (aG 0 r)).coeff α).c m=((x.coeff α).c m).1*r :=fun x r=>by
     induction x using AddMonoidAlgebra.induction_linear with
     | zero=>rw[map_zero,zero_mul];exact(zero_mul r).symm
     | add x₁ x₂ L F =>
      rw[map_add,add_mul];change((T x₁*_).coeff α).c m+((T x₂*_).coeff α).c m =
       ((x₁.coeff α).c m+(x₂.coeff α).c m).1*r
      rw[L,F];exact(add_mul _ _ r).symm
     | single β u =>
      dsimp only[T];rw[mapRingHom_single,single_mul_single,add_zero]
      change(Finsupp.single β (bO σ o (fun _=>rfl) u*aG 0 r) α).c m =
       ((Finsupp.single β u α).c m).1*r
      simp only[single_apply];split_ifs with k9
      · subst k9;rcases u with⟨u⟩
        induction u using induction_linear with
        | zero =>
         change(bO σ o (fun _=>rfl) 0*aG 0 r).c m=(0:K).1*r
         rw[map_zero,zero_mul];exact(zero_mul r).symm
        | add D E N M =>
         change(bO σ o (fun _ =>
          rfl) ((⟨D⟩:au K o)+(⟨E⟩:au K o)) *
          aG 0 r).c m=(D m+E m).1*r
         rw[map_add,add_mul];exact(i1 (· + ·) N M).trans (add_mul (D m).1 (E m).1 r).symm
        | single k s =>
         have V:bO σ o (fun _=>rfl) (aG k s)=aG k s.1 :=i0 au.mk (mapRange_single (hf:=rfl))
         change(bO σ o (fun _=>rfl) (aG k s)*aG 0 r).c m=_
         rw[V,bg,add_zero,iterate_zero_apply];simp only[aG,single_apply];split_ifs <;> simp
      · change(0:a5)=0*r;exact(zero_mul r).symm
   change((h j).coeff α).c m=((∑ ν:Fin (Fintype.card S),T (e (p ν).1 (h j)) *
     single 0 (aG 0 (b (p ν).1))).coeff α).c m
   rw[G];simp_rw [O]
   change _ = ∑ ν:Fin (Fintype.card S),(b.repr (((h j).coeff α).c m) (p ν).1)•b (p ν).1
   have k8:(∑ ν:Fin (Fintype.card S),(b.repr (((h j).coeff α).c m) (p ν).1)•b (p ν).1) =
    ∑ i∈S,(b.repr (((h j).coeff α).c m) i)•b i :=
    (Fintype.sum_equiv p _ (fun i:S=>(b.repr (((h j).coeff α).c m) i.1)•b i.1) (fun _=>rfl)).trans
     (sum_coe_sort S (fun i=>(b.repr (((h j).coeff α).c m) i)•b i))
   have hrepr:(∑ i∈(b.repr (((h j).coeff α).c m)).support,
    (b.repr (((h j).coeff α).c m) i)•b i)=((h j).coeff α).c m :=
    b.linearCombination_repr (((h j).coeff α).c m)
   rw[k8]
   refine hrepr.symm.trans (sum_subset (s₁:=(b.repr (((h j).coeff α).c m)).support)
    (s₂:=S) (f:=fun i=>(b.repr (((h j).coeff α).c m) i)•b i)
    (fun i hi=>?_) fun i _ hi=>by rw[Finsupp.notMem_support_iff.1 hi,zero_smul])
   have Z:m∈((h j).coeff α).c.support:=Finsupp.mem_support_iff.2 fun Y =>
    (Finsupp.mem_support_iff.1 hi) (by rw[Y];simp)
   have k4:α∈(h j).coeff.support:=Finsupp.mem_support_iff.2 fun Y =>
    (Finsupp.mem_support_iff.1 Z) (by rw[Y];rfl)
   exact Finset.mem_biUnion.2 ⟨j,mem_univ j,Finset.mem_biUnion.2 ⟨α,k4,
    Finset.mem_biUnion.2 ⟨m,Z,hi⟩⟩⟩
private lemma cS {R : Type u} [gS R] [IsNoetherianRing R]
 (σ : R →+* R) (k0 : σ.comp σ = σ) (k5 : Flat σ.range R) :
 gL (gA R σ):=by
 let S:=σ.range;have i:∀ x:S,σ x.1=x.1:=fun x=>by rcases x with⟨_,y,rfl⟩;exact hZ k0 y
 have _:IsNoetherianRing S :=
  isNoetherianRing_of_surjective R S σ.rangeRestrict σ.rangeRestrict_surjective
 let e:S →+* S:=RingHom.id S
 have L:∀ x y:au S e,x*y=y*x:=fun⟨x⟩ ⟨y⟩=>by
  induction x using induction_linear with
  | zero=>change(0:au S e)*⟨y⟩=(⟨y⟩:au S e)*0;simp
  | add a b K hb =>
   change((⟨a⟩:au S e)+⟨b⟩)*⟨y⟩=(⟨y⟩:au S e)*((⟨a⟩:au S e)+⟨b⟩);rw[add_mul,mul_add,K,hb]
  | single k s =>
   induction y using induction_linear with
   | zero=>change(aG k s:au S e)*0=0*aG k s;simp
   | add a b K hb =>
    change(aG k s:au S e)*((⟨a⟩:au S e)+⟨b⟩) =((⟨a⟩:au S e)+⟨b⟩)*aG k s
    rw[mul_add,add_mul];exact i1 (· + ·) K hb
   | single m t =>
    change(aG k s:au S e)*aG m t=aG m t*aG k s;have j:∀ n (x:S),e^[n] x=x:=fun n x=>iterate_id n▸rfl
    rw[bg,bg,j,j,add_comm k m,mul_comm s t]
 let _:gS (au S e):={fK S e with mul_comm:=L}
 have hpolyE:gs S ≃+* au S e :={
   toFun:=fun p=>⟨p.toFinsupp.coeff⟩,
   invFun:=fun z=>Polynomial.ofFinsupp (ofCoeff z.c),
   left_inv:=fun⟨⟨_⟩⟩=>rfl,
   right_inv:=fun⟨_⟩=>rfl,
   map_mul':=fun p q=>by
    induction p using induction_on' with
    | add a b K hb =>
     have O:∀ x y:gs S,(⟨(x+y).toFinsupp.coeff⟩:au S e) =
       ⟨x.toFinsupp.coeff⟩+⟨y.toFinsupp.coeff⟩:=fun x y=>by
      rw[toFinsupp_add];rfl
     rw[add_mul,O,O,K,hb,add_mul]
    | monomial k s =>
     have O:∀ x y:gs S,(⟨(x+y).toFinsupp.coeff⟩:au S e) =
       ⟨x.toFinsupp.coeff⟩+⟨y.toFinsupp.coeff⟩:=fun x y=>by
      rw[toFinsupp_add];rfl
     induction q using induction_on' with
     | add a b K hb=>rw[mul_add,O,O,K,hb,mul_add]
     | monomial m t =>
      have j:e^[m] s=s:=iterate_id m▸rfl
      have D:∀ d (x:S),(⟨(Polynomial.monomial d x).toFinsupp.coeff⟩:au S e) =
       aG d x:=fun _ _=>rfl
      rw[monomial_mul_monomial,D,D,D,bg,j],
   map_add':=fun x y=>by rw[toFinsupp_add];rfl}
 have _:IsNoetherianRing (gs S):=c4 S
 have _:IsNoetherianRing (au S e) :=
  isNoetherianRing_of_surjective _ _ hpolyE.toRingHom hpolyE.surjective
 have _:IsNoetherianRing (au S e)ᵐᵒᵖ :=isNoetherianRing_of_surjective _ _ (b7 (au S e)).toRingHom
   (b7 (au S e)).surjective
 refine c9 σ e (fun x=>(i x).symm) inferInstance fun n q a h k1=>?_
 classical
 let J:=ULift.{u} (Fin n);let A:=gG (au S e) J;let B:=gG (au R σ) J;let _:gS A:=inferInstance
 let ι:A →+* B :=mapRingHom (J →₀ ℕ) (bO σ e fun x=>(i x).symm);let _:gr A B:=av ι B
 let idx:=(J →₀ ℕ)×ℕ
 let _:gr S A:=av
  ((singleZeroRingHom:au S e →+* A).comp {
    toFun:=aG 0,map_one':=rfl,
    map_mul':=fun x y=>by rw[bg];rfl,
    map_zero':=c8 0,map_add':=e0 0}) A
 have P:∀(s:S) (x:A),s•x=single 0 (aG 0 s)*x :=fun _ _=>rfl
 let _:gw A S A:=⟨fun x s y=>by
  change x*(single 0 (aG 0 s)*y) =single 0 (aG 0 s)*(x*y);ring⟩
 let _:Algebra S A :={
   smul:=(· • ·),
   algebraMap:=(singleZeroRingHom:au S e →+* A).comp
    {
     toFun:=aG 0,map_one':=rfl,
     map_mul':=fun x y=>by have j:e^[0] x=x:=rfl;rw[bg,zero_add,j],
     map_zero':=c8 0,map_add':=e0 0},
   commutes':=fun _ _=>mul_comm _ _,
   smul_def':=fun _ _=>rfl}
 let _:gr S B:=av (ι.comp (iE S A)) B
 have k3:Flat A B:=by
  let _:Flat A (gU S A R):=Flat.baseChange S A R
  let Q:A →ₗ[S] R →ₗ[S] B :={
    toFun:=fun x =>
     ⟨⟨fun r=>ι x*single 0 (aG 0 r),fun G H=>by
       rw[show(single 0 (aG 0 (G+H)):B) =single 0 (aG 0 G)+single 0 (aG 0 H) from by
         rw[e0,AddMonoidAlgebra.single_add],mul_add]⟩,
      fun s r=>by
       change ι x*single 0 (aG 0 (s.1*r)) =ι (single 0 (aG 0 s)) *(ι x*single 0 (aG 0 r))
       rw[←mul_assoc,←map_mul,mul_comm (single 0 (aG 0 s)) x,
        map_mul,mul_assoc];congr 1
       dsimp only[ι];rw[mapRingHom_single,single_mul_single,zero_add];refine i0 (single 0) ?_
       have D:bO σ e (fun x=>(i x).symm) (aG 0 s)=aG 0 s.1 :=i0 au.mk (mapRange_single (hf:=rfl))
       rw[D,bg,zero_add,iterate_zero_apply]⟩,
    map_add':=fun W Z=>LinearMap.ext fun r=>by change ι (W+Z)*_ = ι W*_+ι Z*_;rw[map_add,add_mul],
    map_smul':=fun s x=>LinearMap.ext fun r=>by
     change ι (s•x)*_ = ι (single 0 (aG 0 s))*(ι x*_);rw[P,map_mul,mul_assoc]}
  let U:gU S A R →ₗ[A] B :={
    toFun:=TensorProduct.lift Q,
    map_add':=map_add _,
    map_smul':=fun a z=>by induction z using TensorProduct.induction_on
                           · rw[smul_zero,map_zero,smul_zero]
                           · next x r=>show ι (a*x)*_=ι a*(ι x*_);rw[map_mul,mul_assoc]
                           · next u v hu hv=>rw[smul_add,map_add,map_add,smul_add,hu,hv]}
  let g:(J →₀ ℕ)->au R σ →+ gU S A R:=fun α =>
   ⟨⟨fun u=>liftAddHom (fun m =>
    ⟨⟨fun r =>
     tmul S (single α (aG m 1):A) r,
     tmul_zero _ _⟩,fun G H=>tmul_add _ G H⟩) u.c,
    map_zero _⟩,fun u₁ u₂=>map_add _ u₁.c u₂.c⟩
  let f:B →+ gU S A R :=⟨⟨fun z=>liftAddHom g z.coeff,
    map_zero _⟩,fun z₁ z₂=>map_add _ z₁.coeff z₂.coeff⟩
  have k2:∀(α:J →₀ ℕ) (m:ℕ) (s:S) (r:R),f (ι (single α (aG m s))*single 0 (aG 0 r)) =
    tmul S (single α (aG m s):A) r:=fun α m s r=>by
   have D:bO σ e (fun x=>(i x).symm) (aG m s)=aG m s.1 :=i0 au.mk (mapRange_single (hf:=rfl))
   have k4:ι (single α (aG m s))*single 0 (aG 0 r) =single α (aG m (s.1*r)):=by
    dsimp only[ι];rw[mapRingHom_single,D,single_mul_single,add_zero,bg,add_zero,iterate_zero_apply]
   have E:f (single α (aG m (s.1*r))) =tmul S (single α (aG m 1):A) (s•r):=by
    change liftAddHom g (Finsupp.single α (aG m (s.1*r)))=_;rw[liftAddHom_apply_single]
    change liftAddHom _ (Finsupp.single m (s.1*r))=_;rw[liftAddHom_apply_single];rfl
   rw[k4,E,←smul_tmul];refine i0 (fun x=>tmul S x r) ?_
   change single 0 (aG 0 s)*single α (aG m 1)=_;have j:e^[m] s=s:=iterate_id m▸rfl
   rw[single_mul_single,zero_add,bg,zero_add,j,mul_one]
  have I:∀(x:A) (r:R),f (ι x*single 0 (aG 0 r))=tmul S x r:=by
   rintro⟨xc⟩ r
   induction xc using induction_linear with
   | zero =>change f (ι 0*_)=tmul S 0 r;rw[map_zero,zero_mul,map_zero,zero_tmul]
   | add Y V T N =>
    have K:(ofCoeff (Y+V):A) =ofCoeff Y+ofCoeff V:=rfl;rw[K,map_add,add_mul,map_add,T,N,add_tmul]
   | single α u =>
    rcases u with⟨uc⟩
    induction uc using induction_linear with
    | zero =>
     have hz:(ofCoeff (Finsupp.single α ⟨0⟩):A)=0 :=AddMonoidAlgebra.single_zero α
     rw[hz,map_zero,zero_mul,map_zero,zero_tmul]
    | add u₁ u₂ F o =>
     have K:(ofCoeff (Finsupp.single α ⟨u₁+u₂⟩):A) =single α ⟨u₁⟩+single α ⟨u₂⟩ :=
      AddMonoidAlgebra.single_add α (⟨u₁⟩:au S e) ⟨u₂⟩
     rw[K,map_add,add_mul,map_add];exact(i1 (· + ·) F o).trans (add_tmul _ _ r).symm
    | single m s=>exact k2 α m s r
  have k6:LeftInverse f U:=fun z =>
   by induction z using TensorProduct.induction_on; · rw[map_zero,map_zero]
      all_goals first | (next x r=>exact I x r) | (next _ _ hu hv=>rw[map_add,map_add,hu,hv])
  have k7:RightInverse f U:=fun z=>by
   induction z using AddMonoidAlgebra.induction_linear with
   | zero=>exact map_zero U
   | add z₁ z₂ T N=>rw[map_add,map_add,T,N]
   | single α u =>
    rcases u with⟨u⟩
    induction u using induction_linear with
    | zero =>
     have hz:(single α (⟨0⟩:au R σ):B)=0 :=AddMonoidAlgebra.single_zero α;rw[hz,map_zero,map_zero]
    | add u₁ u₂ F o =>
     have K:(single α (⟨u₁+u₂⟩:au R σ):B) =single α ⟨u₁⟩+single α ⟨u₂⟩ :=
      AddMonoidAlgebra.single_add α (⟨u₁⟩:au R σ) ⟨u₂⟩
     rw[K,map_add,map_add,F,o]
    | single m r =>
     change U (f (single α (aG m r))) =single α (aG m r)
     have E:f (single α (aG m r)) =tmul S (single α (aG m 1):A) r:=by
      change liftAddHom g (Finsupp.single α (aG m r))=_;rw[liftAddHom_apply_single]
      change liftAddHom _ (Finsupp.single m r)=_;rw[liftAddHom_apply_single];rfl
     have k8:bO σ e (fun x=>(i x).symm) (aG m 1)=aG m 1 :=i0 au.mk (mapRange_single (hf:=rfl));rw[E]
     change ι (single α (aG m 1)) *single 0 (aG 0 r)=single α (aG m r);dsimp only[ι]
     rw[mapRingHom_single,k8,single_mul_single,add_zero,bg,add_zero,iterate_zero_apply,one_mul]
  exact Flat.of_linearEquiv ({U with invFun:=f,left_inv:=k6,right_inv:=k7} : gU S A R ≃ₗ[A] B).symm
 rcases fE (R:=A) (M:=B) a h k1 with⟨l,c,w,hc,hw⟩
 exact⟨l,c,w,hc,hw⟩
private lemma fQ (p : ℕ) [hp : Fact (Nat.Prime p)] :
 let K:=UniRatField p
 let R:=gs K;let σ:=frobAugEndo p
 IsField σ.range ∧(∃ y:σ.range,∀ x:σ.range,σ x.1≠y.1) ∧ ¬Injective σ ∧ ¬Flat R (gy R σ) ∧
  IsStablyRegularCoherentRing (gA R σ) ∧
  gP (gA R σ) 2 ∧
  gN (gA R σ) 2:=by
 intro K R σ;have i:p≠0:=hp.out.ne_zero;have J:2≤p:=hp.out.two_le
 have G:CharP K p:=charP_of_injective_algebraMap' (ZMod p) p
 have e:∀ q:R,σ q=C ((q.eval 0) ^ p):=fun _=>rfl
 have w:IsField σ.range:=by
  let I:K →+* σ.range :={
    toFun:=fun c=>⟨C (c ^ p),⟨C c,by simp[e]⟩⟩,
    map_one':=i3 (by simp),
    map_mul':=fun a b=>i3 (by
     change C ((a*b) ^ p)=C (a ^ p)*C (b ^ p);rw[mul_pow,map_mul]),
    map_zero':=i3 (by simp[zero_pow i]),
    map_add':=fun a b=>i3 (by
     change C ((a+b) ^ p)=C (a ^ p)+C (b ^ p);rw[add_pow_char,map_add])}
  have l:Surjective I:=fun x=>by rcases x with⟨_,q,rfl⟩;exact⟨q.eval 0,i3 (e q).symm⟩
  have z:Injective I:=by
   rw[injective_iff_ker_eq_bot,Submodule.eq_bot_iff];intro c H
   have:C (c ^ p)=(0:R):=i0 Subtype.val H;exact eq_zero_of_pow_eq_zero (Polynomial.C_eq_zero.1 this)
  exact isField (Field.toIsField K) (RingEquiv.ofBijective I ⟨z,l⟩).symm.toMulEquiv
 have j:∃ y:σ.range,∀ x:σ.range,σ x.1≠y.1:=by
  let A:=gs (ZMod p);have f:Injective (iE A K):=injective A K;let u:K:=iE A K X
  let y:σ.range:=⟨C (u ^ p),⟨C u,by simp[e]⟩⟩;refine⟨y,fun x m=>?_⟩
  rcases x with⟨_,q,rfl⟩
  change σ (σ q)=C (u ^ p) at m;rw[e,e,eval_C,←pow_mul] at m
  have L:(q.eval 0 ^ p-u) ^ p=0:=by
   have H:(q.eval 0) ^ (p*p)=u ^ p:=Polynomial.C_injective m;rw[sub_pow_char,←pow_mul,H,sub_self]
  have hqu:(q.eval 0) ^ p=u:=sub_eq_zero.1 (eq_zero_of_pow_eq_zero L)
  rcases surj (gW A) (q.eval 0) with⟨⟨n,d⟩,F⟩
  have D:(d:A)≠0:=nonZeroDivisors.ne_zero d.2
  have M:n≠0:=fun N=>by
   have:q.eval 0=0:=(mul_eq_zero.1 (by rw[F,N,map_zero])).resolve_right
    (fun hd=>D (f (hd.trans (map_zero _).symm)))
   rw[this,zero_pow i] at hqu;exact X_ne_zero (f (hqu.symm.trans (map_zero _).symm))
  have o:X*(d:A) ^ p=n ^ p:=f (by
   rw[map_mul,map_pow,map_pow,←F,mul_pow,hqu])
  have t:=i0 Polynomial.natDegree o
  rw[Polynomial.natDegree_mul X_ne_zero (pow_ne_zero p D),
   Polynomial.natDegree_X,natDegree_pow,natDegree_pow] at t
  have s:p∣1:=⟨n.natDegree-(d:A).natDegree,by
   rw[Nat.mul_sub_left_distrib];omega⟩
  exact absurd (Nat.le_of_dvd Nat.one_pos s) (by omega)
 have g:¬Injective σ:=fun h=>X_ne_zero (h (by
  rw[e,map_zero,eval_X,zero_pow i,map_zero]))
 have k:¬Flat R (gy R σ):=bQ g;have B:=cu σ w;have v:=aT R (gy R σ);have E:=b1 K
 have r:IsStablyRegularCoherentRing (gA R σ) :=⟨aP v (aE R _ E),aN B (aM R _ (b8 E))⟩
 have hgd:=cI K 0 σ fun q=>by change(σ q).eval 0=0↔q.eval 0=0;rw[e,eval_C,pow_eq_zero_iff i]
 exact⟨w,j,g,k,r,hgd.1,hgd.2⟩
private lemma fH (k : Type u) [h4 k] {d r : ℕ} (hr : r < d) :
 let R:=gH (Fin d) k
 let σ:=(gQ k d r).toRingHom
 σ.comp σ=σ ∧Flat σ.range R ∧ ¬Injective (gQ k d r) ∧ ¬Flat R (gy R σ) ∧
  IsStablyRegularCoherentRing (gA R σ) ∧
  gP (gA R σ) (d+1) ∧
  gN (gA R σ) (d+1):=by
 classical
 intro R σ
 have B:σ.comp σ=σ:=MvPolynomial.ringHom_ext (fun c=>by
  change gQ k d r (gQ k d r (MvPolynomial.C c)) =
   gQ k d r (MvPolynomial.C c);simp[coordProjEndo]) fun j=>by
  change gQ k d r (gQ k d r (MvPolynomial.X j)) =gQ k d r (MvPolynomial.X j)
  simp only[coordProjEndo,aeval_X];split_ifs with y
  · simp[y]
  · exact map_zero _
 have n:∀(α:Fin d →₀ ℕ) (c:k),σ (monomial α c) =
   if ∀ j:Fin d,r≤j.1->α j=0 then monomial α c else 0:=fun α c=>by
  change gQ k d r _ = _
  rw[monomial_eq,map_mul,show gQ k d r (MvPolynomial.C c) =
   MvPolynomial.C c from commutes _ c,Finsupp.prod,map_prod]
  simp_rw [map_pow]
  split_ifs with h
  · have k0:∏ j∈α.support,gQ k d r (MvPolynomial.X j) ^ α j =
     ∏ j∈α.support,(MvPolynomial.X j:R) ^ α j :=
     Finset.prod_congr rfl fun j y=>by
      have P:j.1<r:=by by_contra k6;exact(Finsupp.mem_support_iff.1 y) (h j (by omega))
      simp[coordProjEndo,P]
    rw[k0,←Finsupp.prod,←monomial_eq]
  · push Not at h;rcases h with⟨j,P,D⟩
    rw[Finset.prod_eq_zero (Finsupp.mem_support_iff.2 D),mul_zero]
    simp[coordProjEndo,show ¬j.1<r by omega,zero_pow D]
 have w:Flat σ.range R:=by
  let J:={β:Fin d →₀ ℕ // ∀ j:Fin d,j.1<r->β j=0}
  let lo:(Fin d →₀ ℕ)->(Fin d →₀ ℕ):=fun α =>equivFunOnFinite.symm fun j=>if j.1<r then α j else 0
  let hi:(Fin d →₀ ℕ)->J:=fun α =>
   ⟨equivFunOnFinite.symm fun j=>if j.1<r then 0 else α j,fun j y=>if_pos y⟩
  have I:∀ α,lo α+(hi α).1=α:=fun α=>i8 fun j=>by
   change(if j.1<r then α j else 0)+(if j.1<r then 0 else α j)=α j;split_ifs <;> simp
  have t:∀ p:R,(∀ α∈p.support,∀ j:Fin d,r≤j.1->α j=0)->p∈σ.range :=fun p hp=>⟨p,by
    have h1:σ p=∑ α∈p.support,σ (monomial α (p.coeff α)):=by conv_lhs=>rw[p.as_sum];rw[map_sum]
    rw[h1];conv_rhs=>rw[p.as_sum]
    exact sum_congr rfl fun α E=>by rw[n,if_pos (hp α E)]⟩
  have m:∀ s:σ.range,∀ α∈s.1.support,∀ j:Fin d,r≤j.1->α j=0:=by
   intro s α E j y;rcases s with⟨sv,p,k5⟩
   have N:sv=∑ g∈p.support,σ (monomial g (p.coeff g)):=by rw[←k5];conv_lhs=>rw[p.as_sum];rw[map_sum]
   change α∈sv.support at E;rw[N] at E;rcases Finset.mem_biUnion.1 (support_sum E) with⟨g,_,l⟩
   rw[n] at l;split_ifs at l with h
   · have Y:α=g:=by
      by_contra F;refine(MvPolynomial.mem_support_iff.1 l) ?_
      rw[coeff_monomial,if_neg (Ne.symm F)]
     exact Y▸h j y
   · simp at l
  let v:(J →₀ σ.range) →ₗ[σ.range] R :=Finsupp.lsum σ.range fun β =>
    ⟨⟨fun s=>s.1*monomial β.1 1,fun a b=>add_mul a.1 b.1 _⟩,fun a b=>mul_assoc a.1 b.1 _⟩
  let i:(Fin d →₀ ℕ)->k →+ (J →₀ σ.range):=fun α =>
   {
    toFun:=fun c=>Finsupp.single (hi α) ⟨monomial (lo α) c,t _ fun g l j y=>by
      have he:g=lo α:=by
       by_contra F;refine(MvPolynomial.mem_support_iff.1 l) ?_
       rw[coeff_monomial,if_neg (Ne.symm F)]
      rw[he];exact if_neg (by omega)⟩,
    map_zero':=by
     have:(⟨monomial (lo α) (0:k),t _ fun g l=>False.elim (by simp at l)⟩:σ.range)=0 :=
      i3 monomial_zero
     exact this▸single_zero (hi α),
    map_add':=fun a b=>by
     rw[←single_add];congr 1;exact i3 (map_add _ a b)}
  let q:R →+ (J →₀ σ.range) :=(liftAddHom i).comp coeffAddEquiv.toAddMonoidHom
  have o:∀ α c,q (monomial α c)=i α c:=fun α c =>liftAddHom_apply_single i α c
  have k1:LeftInverse q v:=fun u=>by
   induction u using induction_linear with
   | zero=>rw[map_zero,map_zero]
   | add a b S O=>rw[map_add,map_add,S,O]
   | single β s =>
    have hs_eq:s.1=∑ g∈s.1.support,monomial g (s.1.coeff g):=s.1.as_sum
    have K:v (Finsupp.single β s)=s.1*monomial β.1 1:=by simp[v]
    rw[K]
    have Q:s.1*monomial β.1 1 = ∑ g∈s.1.support,monomial (g+β.1) (s.1.coeff g):=by
     conv_lhs=>rw[hs_eq,sum_mul]
     exact sum_congr rfl fun g _=>by rw[monomial_mul,mul_one]
    rw[Q,map_sum]
    have z:∀ g,(l:g∈s.1.support) ->monomial g (s.1.coeff g)∈σ.range:=fun g l =>
     t _ fun δ k3 j y=>by
      have he:δ=g:=by
       by_contra F;apply MvPolynomial.mem_support_iff.1 k3
       rw[coeff_monomial,if_neg (Ne.symm F)]
      exact he▸m s g l j y
    have H:∀(g:Fin d →₀ ℕ) (l:g∈s.1.support),q (monomial (g+β.1) (s.1.coeff g)) =
      Finsupp.single β ⟨monomial g (s.1.coeff g),z g l⟩ :=
     fun g l=>by
     have Z:hi (g+β.1)=β:=i3 (i8 fun j=>by
      change(if j.1<r then 0 else g j+β.1 j)=β.1 j;split_ifs with y
      · exact(β.2 j y).symm
      · rw[m s g l j (by omega),zero_add])
     have k2:lo (g+β.1)=g:=i8 fun j=>by
      change(if j.1<r then g j+β.1 j else 0)=g j;split_ifs with y
      · rw[β.2 j y,add_zero]
      · exact(m s g l j (by omega)).symm
     rw[o];dsimp only[i,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
     have T:∀ pr,(⟨monomial (lo (g+β.1)) (s.1.coeff g),pr⟩:σ.range) =
      ⟨monomial g (s.1.coeff g),z g l⟩:=fun _ =>
      i3 (i0 (fun f=>monomial f (s.1.coeff g)) k2)
     rw[T,Z]
    rw[←sum_attach s.1.support,sum_congr rfl (fun x _=>H x.1 x.2),←Finsupp.single_finsetSum]
    congr 1;apply i3
    rw[coe_finsetSum]
    exact(sum_attach s.1.support (fun g=>monomial g (s.1.coeff g))).trans hs_eq.symm
  have k4:RightInverse q v:=fun p=>by
   induction p using MvPolynomial.induction_on' with
   | add a b S O=>rw[map_add,map_add,S,O]
   | monomial α c =>
    rw[o];have W:v (i α c) =monomial (lo α) c*monomial (hi α).1 1:=by simp[v,i]
    rw[W,monomial_mul,mul_one,I]
  let e:(J →₀ σ.range) ≃ₗ[σ.range] R :={v with invFun:=q,left_inv:=k1,right_inv:=k4}
  have _:Free σ.range (J →₀ σ.range):=Free.finsupp σ.range σ.range J
  exact Flat.of_linearEquiv e.symm
 let jr:Fin d:=⟨r,hr⟩
 have A:¬Injective (gQ k d r):=fun h =>MvPolynomial.X_ne_zero jr (h (by simp[coordProjEndo,jr]))
 have G:¬Flat R (gy R σ):=bQ A;have U:=cS σ B w;have M:=aT R (gy R σ);have V:=bi k d
 have L:IsStablyRegularCoherentRing (gA R σ) :=⟨aP M (aE R _ V),aN U (aM R _ (b8 V))⟩
 have hgd:=bR k d 0 σ fun p=>by
  have:eval 0 (σ p)=eval 0 p:=by
   induction p using MvPolynomial.induction_on' with
   | add a b S O=>rw[map_add,map_add,map_add,S,O]
   | monomial α c =>
    rw[n];split_ifs with h
    · rfl
    · push Not at h;rcases h with⟨j,_,D⟩
      rw[map_zero,eval_monomial,Finsupp.prod,
       Finset.prod_eq_zero (Finsupp.mem_support_iff.2 D) (zero_pow D),mul_zero]
  rw[this]
 exact⟨B,w,A,G,L,hgd.1,hgd.2⟩
private lemma dw {R : Type u} [gS R] [IsDedekindDomain R]
 (I : h5 R) : gB R I:=by
 classical
 by_cases S:I = ⊥
 · refine Projective.of_lifting_property fun{A B} _ _ _ _ _ g _ =>
    ⟨0,LinearMap.ext fun⟨x,W⟩=>by
     have O:x=0:=by rwa[S,Ideal.mem_bot] at W
     subst O;exact(map_zero _).trans (map_zero g).symm⟩
 · let K:=FractionRing R;have b:Injective (iE R K):=injective R K;let w:FractionalIdeal (gW R) K:=I
   have t:w≠0:=FractionalIdeal.coeIdeal_ne_zero.2 S;have d:w*w⁻¹=1:=mul_inv_cancel₀ t
   let Q:FractionalIdeal (gW R) K:=w⁻¹
   have T:(1:K)∈((w:gM R K)*(Q:gM R K)):=by
    rw[←FractionalIdeal.coe_mul,d];exact(FractionalIdeal.mem_one_iff (gW R)).2 ⟨1,map_one _⟩
   have c:∃(m:ℕ) (a:Fin m->I) (q:Fin m->K),(∀ i (x:I),∃ r:R,iE R K r=iE R K x.1*q i) ∧
    ∑ i,iE R K (a i).1*q i=1 :=
    Submodule.mul_induction_on T
     (fun u U v V=>by
      rcases(FractionalIdeal.mem_coeIdeal (gW R)).1 U with⟨r,P,rfl⟩
      refine⟨1,fun _=>⟨r,P⟩,fun _=>v,fun _ x=>?_,by simp⟩
      have N:iE R K x.1*v∈(1:FractionalIdeal (gW R) K):=by
       rw[←d];exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨x.1,x.2,rfl⟩) V
      exact(FractionalIdeal.mem_one_iff (gW R)).1 N)
     (fun _ _ ⟨z,J,h,H,o⟩ ⟨s,F,l,E,n⟩ =>
      ⟨z+s,addCases J F,addCases h l,fun i x=>addCases (motive:=fun j=>∃ r:R,
        iE R K r=iE R K x.1*addCases h l j)
        (fun j=>by simpa using H j x) (fun j=>by simpa using E j x) i,
       by rw[sum_univ_add];simp only[addCases_left,addCases_right,o,n]⟩)
   rcases c with⟨m,a,q,e,D⟩
   have G:∀ i (x:I),iE R K (e i x).choose=iE R K x.1*q i :=fun i x=>(e i x).choose_spec
   let k:Fin m->I →ₗ[R] R:=fun i =>
    {
     toFun:=fun x=>(e i x).choose,
     map_add':=fun x y=>b (by
      rw[map_add,(e i (x+y)).choose_spec,(e i x).choose_spec,(e i y).choose_spec]
      change iE R K (x.1+y.1)*q i=_;rw[map_add,add_mul]),
     map_smul':=fun r x=>b (by
      rw[RingHom.id_apply,smul_eq_mul,map_mul,(e i (r•x)).choose_spec,(e i x).choose_spec]
      change iE R K (r*x.1)*q i=_;rw[map_mul,mul_assoc])}
   let M:I →ₗ[R] (Fin m->R) :=⟨⟨fun x i=>k i x,fun x y=>funext fun i=>map_add (k i) x y⟩,
     fun r x=>funext fun i=>map_smul (k i) r x⟩
   let ret:(Fin m->R) →ₗ[R] I :=⟨⟨fun f=>∑ i,f i•a i,
     fun f g=>by simp only[Pi.add_apply,add_smul,iv]⟩,
     fun r f=>by
      simp only[Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]⟩
   have p:ret.comp M=ii:=LinearMap.ext fun x=>i3 (b (by
    have L:(∑ i,k i x•a i).1=∑ i,k i x*(a i).1:=map_sum I.subtype _ _
    change iE R K (∑ i,k i x•a i).1=iE R K x.1;rw[L,map_sum]
    calc ∑ i,iE R K (k i x*(a i).1)
     _ = ∑ i,(iE R K x.1*q i)*iE R K (a i).1 :=sum_congr rfl fun i _=>by
       rw[map_mul,show iE R K (k i x)=iE R K x.1*q i from G i x]
     _ = iE R K x.1*∑ i,iE R K (a i).1*q i:=by rw[mul_sum];exact sum_congr rfl fun i _=>by ring
     _ = iE R K x.1:=by rw[D,mul_one]))
   exact Projective.of_split M ret p
private lemma cT (R : Type u) [gS R] [IsDedekindDomain R] :
 gD R 1:=by
 classical
 have q:∀(ι:Type u) (N:gM R (ι →₀ R)),gB R N :=fun ι N=>by
   let r:=@WellOrderingRel ι;let lt:=r;have hwf:IsWellFounded ι WellOrderingRel:=inferInstance
   have htri:Std.Trichotomous r:=inferInstance;have htrans:IsTrans ι r:=inferInstance
   let T:ι->gM R (ι →₀ R):=fun i =>
    {
     carrier:={x∈N | ∀ j,lt i j->x j=0},
     zero_mem':=⟨N.zero_mem,fun _ _=>rfl⟩,
     add_mem':=fun hx hy=>⟨N.add_mem hx.1 hy.1,fun j n=>by
      rw[Finsupp.add_apply,hx.2 j n,hy.2 j n,add_zero]⟩,
     smul_mem':=fun r _ hx=>⟨N.smul_mem r hx.1,fun j n=>by
      rw[Finsupp.smul_apply,hx.2 j n,smul_zero]⟩}
   let π:∀ i,T i →ₗ[R] R:=fun i =>
    ⟨⟨fun x=>x.1 i,fun x y=>Finsupp.add_apply x.1 y.1 i⟩,fun r x=>Finsupp.smul_apply r x.1 i⟩
   let I:ι->h5 R:=fun i=>range (π i)
   have G:∀ i,∃ s:I i →ₗ[R] T i,(π i).rangeRestrict.comp s=ii :=fun i=>by
     let _:=dw (I i);exact projective_lifting_property (π i).rangeRestrict ii
      (π i).surjective_rangeRestrict
   choose e G using G
   have w:∀ i (u:I i),(e i u).1 i=u.1:=fun i u =>i0 Subtype.val (LinearMap.congr_fun (G i) u)
   have l:∀ i j (u:I i),lt i j->(e i u).1 j=0:=fun i j u=>(e i u).2.2 j
   let k:∀ i,I i →ₗ[R] N:=fun i =>
    {
     toFun:=fun u=>⟨(e i u).1,(e i u).2.1⟩,
     map_add':=fun a b=>i3 (by rw[map_add];rfl),
     map_smul':=fun r a=>i3 (by rw[map_smul];rfl)}
   let D:(Π₀ i:ι,I i) →ₗ[R] N:=lsum ℕ k
   have c:∀ s:gI ι,s.Nonempty->∃ m∈s,∀ j∈s,j=m∨lt j m:=by
    intro s;refine induction_on s (fun h=>False.elim (Finset.not_nonempty_empty h)) ?_
    intro a s _ ih _;by_cases hs:s.Nonempty
    · rcases ih hs with⟨m,hm,d⟩
      by_cases k4:lt a m
      · exact⟨m,Finset.mem_insert_of_mem hm,fun j n=>by
         rcases Finset.mem_insert.1 n with rfl | F
         · exact Or.inr k4
         · exact d j F⟩
      · by_cases S:lt m a
        · exact⟨a,mem_insert_self a s,fun j n=>by
           rcases Finset.mem_insert.1 n with rfl | F
           · exact Or.inl rfl
           · rcases d j F with rfl | J
             · exact Or.inr S
             · exact Or.inr (htrans.trans j m a J S)⟩
        · have k7:a=m:=htri.trichotomous a m k4 S;subst k7
          exact⟨a,mem_insert_self a s,fun j n=>by
           rcases Finset.mem_insert.1 n with rfl | F
           · exact Or.inl rfl
           · exact d j F⟩
    · rw[Finset.not_nonempty_iff_eq_empty.1 hs]
      exact⟨a,Finset.mem_singleton_self a,fun j n=>Or.inl (Finset.mem_singleton.1 n)⟩
   have O:Injective D:=by
    rw[injective_iff_map_eq_zero];intro u hu;by_contra ka
    have k2:u.support.Nonempty:=Finset.nonempty_iff_ne_empty.2 fun h =>
     ka (DFinsupp.ext fun i=>Classical.not_not.1 fun hi =>
      Finset.notMem_empty i (h▸DFinsupp.mem_support_toFun u i |>.2 hi))
    rcases c u.support k2 with⟨m,hm,d⟩
    have hΦu:D u=∑ i∈u.support,k i (u i):=by
     simp[D,DFinsupp.lsum_apply_apply,DFinsupp.sumAddHom_apply,DFinsupp.sum]
    have hc:=i0 (fun x:N=>x.1 m) (hΦu.symm.trans hu)
    have k5:(∑ i∈u.support,k i (u i)).1 m=∑ i∈u.support,(e i (u i)).1 m:=by
     have:∀ t:gI ι,(∑ i∈t,k i (u i)).1 m=∑ i∈t,(e i (u i)).1 m :=
      fun t=>induction_on t rfl fun i t Z ih=>by rw[iu Z,iu Z];exact i0 (_ + ·) ih
     exact this _
    rw[k5,sum_eq_single m (fun j n J =>
     l j m (u j) ((d j n).resolve_left J))
     (fun h=>False.elim (h hm)),w] at hc
    exact(DFinsupp.mem_support_toFun u m).1 hm (i3 hc)
   have E:Surjective D:=by
    have H:∀ m:ι,∀ x:N,(∀ j∈x.1.support,j=m∨lt j m) ->x∈range D:=fun m =>
     hwf.wf.induction (C:=fun m=>∀ x:N,(∀ j∈x.1.support,j=m∨lt j m) ->x∈range D) m fun m ih x hx=>by
      have Y:x.1∈T m:=⟨x.2,fun j k1=>Finsupp.notMem_support_iff.1 fun n=>by
       rcases hx j n with rfl | J
       · exact irrefl_of lt j k1
       · exact irrefl_of lt m (htrans.trans m j m k1 J)⟩
      let z:I m:=⟨x.1 m,⟨⟨x.1,Y⟩,rfl⟩⟩;let x':N:=x-k m z;by_cases P:x'=0
      · exact⟨DFinsupp.single m z,by
         rw[show D (DFinsupp.single m z)=k m z from by simp[D]]
         exact(eq_of_sub_eq_zero P).symm⟩
      · have Q:x'.1.support.Nonempty:=Finsupp.support_nonempty_iff.2 fun h =>
         P (i3 h)
        rcases c x'.1.support Q with⟨o,W,V⟩
        have U:lt o m:=by
         have L:o≠m:=fun he=>by
          subst he;refine(Finsupp.mem_support_iff.1 W) ?_
          change x.1 o-(e o z).1 o=0;rw[w,sub_self]
         by_cases h1:o∈x.1.support
         · exact(hx o h1).resolve_left L
         · have h2:(e m z).1 o≠0:=fun h0 =>
            (Finsupp.mem_support_iff.1 W) (by
             change x.1 o-(e m z).1 o=0;rw[Finsupp.notMem_support_iff.1 h1,h0,sub_zero])
           by_cases k6:lt o m
           · exact k6
           · by_cases k0:lt m o
             · exact False.elim (h2 (l m o z k0))
             · exact False.elim (L (htri.trichotomous o m k6 k0))
        rcases ih o U x' V with⟨v,hv⟩
        exact⟨v+DFinsupp.single m z,by
         rw[map_add,hv,show D (DFinsupp.single m z)=k m z from by simp[D]]
         exact sub_add_cancel x (k m z)⟩
    intro x;by_cases k3:x=0
    · exact⟨0,k3▸map_zero D⟩
    · rcases c x.1.support (Finsupp.support_nonempty_iff.2 fun h =>
       k3 (i3 h)) with⟨m,_,d⟩
      exact H m x d
   have _:∀ i,gB R (I i):=fun i=>dw (I i)
   have k9:gB R (Π₀ i:ι,I i) :=Projective.of_lifting_property fun{A B} _ _ _ _ f g hf=>by
     have hi:∀ i,∃ li:I i →ₗ[R] A,f.comp li=g.comp (lsingle i):=fun i =>
      projective_lifting_property f (g.comp (lsingle i)) hf
     choose li k8 using hi
     exact⟨lsum ℕ li,DFinsupp.lhom_ext' fun i=>by
      ext u;simpa using LinearMap.congr_fun (k8 i) u⟩
   exact Projective.of_equiv (ofBijective D ⟨O,E⟩)
 intro M _ _;let p:(M →₀ R) →ₗ[R] M:=linearCombination R id;let K:=ker p
 exact .succ M (M →₀ R) K K.subtype p inferInstance i4 (cV R M) (range_subtype K) (.zero K (q M K))
private lemma f4 (R : Type u) [gS R] [IsDedekindDomain R]
 (σ : R →+* R) :
 IsStablyRegularCoherentRing (gA R σ) ∧ gD (gA R σ) 2 ∧gK (gA R σ) 2 ∧
  (Flat R (gy R σ)↔Injective σ∨IsField R):=by
 have c:gD R 1:=cT R;have f:gD (gA R σ) 2:=aE R _ c;have d:gK (gA R σ) 2 :=aM R _ (b8 c)
 have hFlat_of_inj:Injective σ->Flat R (gy R σ):=fun b=>by
  rw[IsDedekindDomain.flat_iff_torsion_eq_bot,Submodule.eq_bot_iff]
  rintro⟨a⟩ m;rcases m with⟨⟨r,l⟩,k⟩
  have i:σ r≠0:=fun h0=>nonZeroDivisors.ne_zero l (b (h0.trans σ.map_zero.symm))
  exact i0 EndoBimodule.mk ((mul_eq_zero.1 (i0 EndoBimodule.val k)).resolve_left i)
 have _:IsNoetherianRing Rᵐᵒᵖ:=isNoetherianRing_of_surjective R Rᵐᵒᵖ
  (b7 R).toRingHom (b7 R).surjective
 have g:IsStablyRegularCoherentRing (gA R σ):=by
  by_cases e:RingHom.ker σ = ⊥
  · exact bb R _
     ((c5 R _).2 (hFlat_of_inj ((injective_iff_ker_eq_bot σ).2 e)))
     c (b8 c)
  · have _:(RingHom.ker σ).IsPrime:=RingHom.ker_isPrime σ
    have _:(RingHom.ker σ).IsMaximal:=Ideal.IsPrime.isMaximal inferInstance e
    let _:h4 (R ⧸ RingHom.ker σ):=Ideal.Quotient.field (RingHom.ker σ)
    have j:IsField σ.range :=
     isField (Field.toIsField _) (RingHom.quotientKerEquivRange σ).symm.toMulEquiv
    exact⟨aP (aT R _) f,aN (cu σ j) d⟩
 refine⟨g,f,d,⟨fun hF=>?_,fun h=>?_⟩⟩
 · by_cases b:Injective σ
   · exact Or.inl b
   · exact False.elim (bQ b hF)
 · rcases h with b | hF
   · exact hFlat_of_inj b
   · let _:h4 R:=hF.toField;exact hFlat_of_inj (RingHom.injective σ)
private lemma dE (k : Type u) [h4 k] :
 gF (gH (Fin 2) k) (gy _ (blowupEndo k 2).toRingHom):=by
 classical
 let R:=gH (Fin 2) k;let σ:=(blowupEndo k 2).toRingHom;let M:=gy R σ;let T:=au R σ;let eNF:=bw R σ
 let mkExp:ℕ->ℕ->(Fin 2 →₀ ℕ):=fun a b=>equivFunOnFinite.symm ![a,b]
 let kx:Matrix (Fin 2) (Fin 2) ℕ:=fun i j=>if i.1=0 then 1 else if i=j then 1 else 0
 have k1:∀(α:Fin 2 →₀ ℕ) (c:k),σ (monomial α c)=monomial (mkExp (α 0+α 1) (α 1)) c :=fun α c=>by
   change monomialEndo k kx _ = _;rw[aQ]
   exact i0 (fun f=>monomial f c) (i8 fun i=>by
    fin_cases i <;> simp[kx,mkExp,sum_univ_two])
 have kh:∀ m (α:Fin 2 →₀ ℕ) (c:k),σ^[m] (monomial α c)=monomial (mkExp (α 0+m*α 1) (α 1)) c :=
  fun m=>by
   induction m with
   | zero=>
    intro α c;rw[iterate_zero_apply,zero_mul,add_zero];exact i0 (fun f=>monomial f c)
     (i8 fun i=>by fin_cases i <;> rfl)
   | succ m ih =>
    intro α c;rw[iterate_succ_apply',ih,k1];refine i0 (fun f=>monomial f c) (i8 fun i=>?_)
    fin_cases i
    · change(α 0+m*α 1)+α 1=α 0+(m+1)*α 1;ring
    · rfl
 have hinj:Injective σ:=bS (A:=kx) fun α₁ α₂ h=>by
  have h0:α₁ 0+α₁ 1=α₂ 0+α₂ 1:=by simpa[kx,sum_univ_two] using congrFun h 0
  have h1:α₁ 1=α₂ 1:=by simpa[kx,sum_univ_two] using congrFun h 1
  have wd:α₁ 0=α₂ 0:=by omega
  funext i;fin_cases i;exacts[wd,h1]
 have kb:∀(q:ℕ) (b:Fin q->R),(∃ j,b j≠0) ->
  ∃ a1:ℕ,∀ m ≥ a1,∀ c:Fin q->R,(∑ j,σ^[m+1] (b j)*c j=0) ->c∈span R {u:Fin q->R | ∃ B:Fin q->R,
    (∑ j,σ^[m] (b j)*B j=0)∧u=fun j=>σ (B j)}:=by
  intro q b ⟨k3,kf⟩
  let P:gI (Fin q×(Fin 2 →₀ ℕ)) :=Finset.univ.biUnion fun j=>(b j).support.image fun α=>(j,α)
  have hPne:P.Nonempty:=by
   rcases MvPolynomial.support_nonempty.2 kf with⟨kF,kC⟩
   exact⟨(k3,kF),Finset.mem_biUnion.2 ⟨k3,mem_univ k3,mem_image_of_mem _ kC⟩⟩
  let kr:Fin q×(Fin 2 →₀ ℕ)->ℕ:=fun x=>x.2 1;let e:ℕ:=(P.image kr).min' (hPne.image kr)
  have W:∀ j,∀ α∈(b j).support,e≤α 1:=fun j α G =>
   min'_le (P.image kr) (kr (j,α)) (mem_image_of_mem kr
    (Finset.mem_biUnion.2 ⟨j,mem_univ j,mem_image_of_mem _ G⟩))
  let Pr:gI (Fin q×(Fin 2 →₀ ℕ)):=P.filter fun x=>x.2 1=e
  have hPrne:Pr.Nonempty:=by
   rcases Finset.mem_image.1 (min'_mem (P.image fun x=>x.2 1) (hPne.image _)) with
    ⟨x,hx,w3⟩
   exact⟨x,Finset.mem_filter.2 ⟨hx,w3⟩⟩
  let y:ℕ:=(Pr.image fun x=>x.2 0).min' (hPrne.image _)
  rcases Finset.mem_image.1 (min'_mem (Pr.image fun x=>x.2 0) (hPrne.image _)) with
   ⟨⟨o,N⟩,kO,haStar⟩
  rcases Finset.mem_filter.1 kO with⟨ky,hrStar⟩
  have S:N∈(b o).support:=by
   rcases Finset.mem_biUnion.1 ky with⟨j',_,wc⟩
   rcases Finset.mem_image.1 wc with⟨wa,w0,kX⟩
   have h1:j'=o:=i0 Prod.fst kX;have h2:wa=N:=i0 Prod.snd kX;exact h1▸h2▸w0
  let kJ:Fin q×(Fin 2 →₀ ℕ)->ℕ:=fun x=>x.2 0
  have kg:∀ j,∀ α∈(b j).support,α 1=e->y≤α 0:=fun j α G hr =>
   min'_le (Pr.image kJ) (kJ (j,α)) (mem_image_of_mem kJ (Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨j,mem_univ j,mem_image_of_mem _ G⟩,hr⟩))
  refine⟨y,fun m hm c hc=>?_⟩
  have Y:∀ n ≥ y,∀ j,∀ α∈(b j).support,y+n*e≤α 0+n*α 1 :=fun n hn j α G=>by
    rcases eq_or_lt_of_le (W j α G) with hr | hr
    · have:=kg j α G hr.symm;rw[hr];omega
    · have:n*(e+1)≤n*α 1:=Nat.mul_le_mul_left n hr;rw[mul_add,mul_one] at this;omega
  let v:ℕ->Fin q->R:=fun n j=>∑ α∈(b j).support,monomial (mkExp (α 0+n*α 1-(y+n*e)) (α 1-e))
    ((b j).coeff α)
  have kS:∀ n ≥ y,∀ j,monomial (mkExp (y+n*e) e) 1*v n j=σ^[n] (b j) :=fun n hn j=>by
    have ke:σ^[n] (b j)=∑ α∈(b j).support,monomial (mkExp (α 0+n*α 1) (α 1)) ((b j).coeff α):=by
     conv_lhs=>rw[(b j).as_sum]
     have:∀ s:gI (Fin 2 →₀ ℕ),σ^[n] (∑ α∈s,monomial α ((b j).coeff α)) =
       ∑ α∈s,monomial (mkExp (α 0+n*α 1) (α 1)) ((b j).coeff α) :=
      fun s=>induction_on s (cw σ n) fun α s G ih=>by rw[iu G,iu G,f7,ih,kh]
     exact this _
    rw[ke,mul_sum];refine sum_congr rfl fun α G=>?_
    rw[monomial_mul,one_mul];refine i0 (fun f=>monomial f ((b j).coeff α)) (i8 fun i=>?_)
    fin_cases i
    · change(y+n*e)+(α 0+n*α 1-(y+n*e))=α 0+n*α 1;exact Nat.add_sub_of_le (Y n hn j α G)
    · change e+(α 1-e)=α 1;exact Nat.add_sub_of_le (W j α G)
  have km:∀ j,σ (v m j)=v (m+1) j:=fun j=>by
   simp only[v,map_sum,k1];refine sum_congr rfl fun α G=>?_
   refine i0 (fun f=>monomial f ((b j).coeff α)) (i8 fun i=>?_)
   fin_cases i
   · change(α 0+m*α 1-(y+m*e))+(α 1-e) =α 0+(m+1)*α 1-(y+(m+1)*e)
     have h1:=Y m hm j α G;have h2:=W j α G;rw[add_mul,one_mul,add_mul,one_mul];omega
   · rfl
  have kw:∀ n,(monomial (mkExp (y+n*e) e) (1:k))≠0 :=
   fun _=>MvPolynomial.monomial_eq_zero.not.2 one_ne_zero
  have O:∀ n ≥ y,∀ u:Fin q->R,(∑ j,σ^[n] (b j)*u j=0)↔(∑ j,v n j*u j=0):=fun n hn u=>by
   simp_rw [←kS n hn,mul_assoc,←mul_sum]
   exact⟨fun h=>(mul_eq_zero.1 h).resolve_left (kw n),fun h=>by rw[h,mul_zero]⟩
  let k9:k:=(b o).coeff N;have kT:k9≠0:=MvPolynomial.mem_support_iff.1 S
  have kB:∃ h:R,v (m+1) o=MvPolynomial.C k9+MvPolynomial.X 0*h:=by
   let h:R:=∑ α∈(b o).support.erase N,monomial
     (mkExp (α 0+(m+1)*α 1-(y+(m+1)*e)-1) (α 1-e))
     ((b o).coeff α)
   refine⟨h,?_⟩
   change ∑ α∈(b o).support,_ = _;rw[←add_sum_erase _ _ S];congr 1
   · have w1:N 0=y:=haStar;rw[w1,hrStar,tsub_self,tsub_self];exact i0 (fun f=>monomial f k9)
      (i8 fun i=>by fin_cases i <;> rfl)
   · rw[mul_sum];refine sum_congr rfl fun α G=>?_
     rcases Finset.mem_erase.1 G with⟨w9,kn⟩
     have wh:1≤α 0+(m+1)*α 1-(y+(m+1)*e):=by
      rcases eq_or_lt_of_le (W o α kn) with hr | hr
      · have w2:=kg o α kn hr.symm
        have wg:α 0≠y:=fun he=>w9 (i8 fun i=>by
         fin_cases i;exacts[he.trans haStar.symm,hr.symm.trans hrStar.symm])
        rw[←hr];omega
      · have h1:=Y m hm o α kn;rw[add_mul,one_mul,add_mul,one_mul];omega
     rw[MvPolynomial.X,monomial_mul,one_mul];refine i0 (fun f=>monomial f ((b o).coeff α))
      (i8 fun i=>?_)
     fin_cases i
     · simp[mkExp];omega
     · simp[mkExp]
  rcases kB with⟨hR,k7⟩
  let L:gM R (Fin q->R):=span R {u:Fin q->R | ∃ B:Fin q->R,(∑ j,σ^[m] (b j)*B j=0)∧u=fun j=>σ (B j)}
  have kj:∀ z:Fin q->R,(MvPolynomial.X 0:R)•z∈L->z∈L:=fun z kW=>by
   have kz:∑ j,v (m+1) j*z j=0:=by
    have kA:∀ u∈L,∑ j,v (m+1) j*u j=0:=fun u hu =>
     span_induction
      (fun w hw=>by
       rcases hw with⟨B,k0,rfl⟩
       simp_rw [←km,←map_mul];rw[←map_sum,(O m hm B).1 k0,map_zero])
      (by simp)
      (fun H U _ _ h₁ h₂=>by
       simp only[Pi.add_apply,mul_add,iv,h₁,h₂,add_zero])
      (fun r H _ h₁=>by
       simp only[Pi.smul_apply,smul_eq_mul]
       have hrw:∑ j,v (m+1) j*(r*H j)=r*∑ j,v (m+1) j*H j:=by
        rw[mul_sum];exact sum_congr rfl fun j _=>by ring
       rw[hrw,h₁,mul_zero]) hu
    have we:MvPolynomial.X 0*∑ j,v (m+1) j*z j=0:=by
     have w4:=kA ((MvPolynomial.X 0:R)•z) kW
     have hrw:MvPolynomial.X 0*∑ j,v (m+1) j*z j = ∑ j,v (m+1) j*(((MvPolynomial.X 0:R)•z) j):=by
      rw[mul_sum];refine sum_congr rfl fun j _=>?_
      simp only[Pi.smul_apply,smul_eq_mul];ring
     exact hrw.trans w4
    exact(mul_eq_zero.1 we).resolve_left (MvPolynomial.X_ne_zero 0)
   let κ:Fin q->Fin q->R:=fun i j =>(if j=i then v m o else 0)-(if j=o then v m i else 0)
   have kH:∀ i,(fun j=>σ (κ i j))∈L:=fun i=>io ⟨κ i,(O m hm _).2 (by
     simp only[κ,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
     rw[mul_comm (v m o) (v m i),sub_self]),rfl⟩
   have w6:v (m+1) o•z=∑ i,z i•(fun j=>σ (κ i j)):=by
    ext j;simp only[Pi.smul_apply,smul_eq_mul,Finset.sum_apply,κ,map_sub]
    have kU:∀(p:Prop) [Decidable p] (x:R),σ (if p then x else 0) =
     if p then σ x else 0:=fun p _ x=>by split_ifs <;> simp
    simp only[kU,km,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
    by_cases kZ:j=o
    · subst kZ;have h0:∑ i,z i*v (m+1) i=0:=by simpa[mul_comm] using kz
      simp only[↓reduceIte];rw[h0,sub_zero,mul_comm]
    · simp[kZ,mul_comm]
   have kt:v (m+1) o•z∈L :=w6▸L.sum_mem fun i _=>L.smul_mem (z i) (kH i)
   have ki:(MvPolynomial.C k9:R)•z∈L:=by
    have:(MvPolynomial.C k9:R)•z=v (m+1) o•z - hR•((MvPolynomial.X 0:R)•z):=by
     rw[k7,add_smul,←mul_smul,mul_comm hR,add_sub_cancel_right]
    exact this▸L.sub_mem kt (L.smul_mem hR kW)
   have:z=(MvPolynomial.C k9⁻¹:R)•((MvPolynomial.C k9:R)•z):=by
    rw[←mul_smul,←map_mul,inv_mul_cancel₀ kT,map_one,one_smul]
   exact this▸L.smul_mem _ ki
  let K:ℕ:=Finset.univ.sup fun j=>(c j).support.sup fun μ=>μ 1
  let I:Fin q->R:=fun j=>∑ μ∈(c j).support,monomial (mkExp (μ 0+(K-μ 1)) (μ 1)) ((c j).coeff μ)
  have kE:∀ j,σ (I j)=MvPolynomial.X 0 ^ K*c j:=fun j=>by
   simp only[I,map_sum,k1];conv_rhs=>rw[(c j).as_sum,mul_sum]
   refine sum_congr rfl fun μ w5=>?_
   have wi:μ 1≤K:=le_trans (le_sup (f:=fun ν:Fin 2 →₀ ℕ=>ν 1) w5)
    (le_sup (f:=fun i=>(c i).support.sup fun ν=>ν 1) (mem_univ j))
   rw[MvPolynomial.X_pow_eq_monomial,monomial_mul,one_mul]
   refine i0 (fun f=>monomial f ((c j).coeff μ)) (i8 fun i=>?_)
   fin_cases i
   · simp[mkExp];omega
   · simp[mkExp]
  have ko:∑ j,σ^[m] (b j)*I j=0:=(O m hm I).2 (hinj (by
   rw[map_zero,map_sum]
   have kK:∀ j,σ (v m j*I j) =(MvPolynomial.X 0:R) ^ K*(v (m+1) j*c j):=fun j=>by
    rw[map_mul,km,kE];ring
   rw[sum_congr rfl fun j _=>kK j,←mul_sum,(O (m+1) (by omega) c).1 hc,mul_zero]))
  have wb:((MvPolynomial.X 0:R) ^ K)•c∈L :=io ⟨I,ko,funext fun j=>(kE j).symm⟩
  have kP:∀ n,((MvPolynomial.X 0:R) ^ n)•c∈L->c∈L:=fun n=>by
   induction n with
   | zero=>intro h;simpa using h
   | succ n ih=>intro h;apply ih;apply kj;rwa[←mul_smul,←pow_succ']
  exact kP K wb
 intro q d f hf;choose a ha using fun j=>(fw (d j) (f j)).1 (hf j)
 by_cases kl:∀ j,a j=0
 · have kV:rightSyzygySubmodule f = ⊤ := eq_top_iff.2 fun g _ =>
    sum_eq_zero fun j _=>by
     have:f j=0:=eNF.injective ((ha j).trans (by rw[kl j,c8,map_zero]))
     rw[this,zero_mul]
   rw[kV];exact Module.Finite.fg_top
 · push Not at kl;let D:ℕ:=Finset.univ.sup d;have k5:∀ j,d j≤D:=fun j=>le_sup (mem_univ j)
   let b:Fin q->R:=fun j=>σ^[D-d j] (a j)
   have kL:∃ j,b j≠0:=by
    rcases kl with⟨k3,kf⟩
    exact⟨k3,fun h0=>kf (hinj.iterate (D-d k3) (h0.trans (cw σ _).symm))⟩
   rcases kb q b kL with⟨a1,ku⟩
   let J:ℕ->gM R (Fin q->R):=fun s =>
    {
     carrier:={c | (∀ j,s<d j->c j=0) ∧ ∑ j,(if d j≤s then σ^[s-d j] (a j)*c j else 0)=0},
     zero_mem':=⟨fun _ _=>rfl,by simp⟩,
     add_mem':=fun{k2 Z} h₁ h₂=>⟨fun j hj=>by
      change k2 j+Z j=0;rw[h₁.1 j hj,h₂.1 j hj,add_zero],
      by
       have kq:∀ j,(if d j≤s then σ^[s-d j] (a j)*(k2 j+Z j) else 0) =
        (if d j≤s then σ^[s-d j] (a j)*k2 j else 0) +(if d j≤s then σ^[s-d j] (a j)*Z j else 0) :=
        fun j=>by
         split_ifs
         · exact mul_add _ _ _
         · exact(zero_add 0).symm
       dsimp only[Pi.add_apply];rw[sum_congr rfl fun j _=>kq j,iv,h₁.2,h₂.2,add_zero]⟩,
     smul_mem':=fun r {c} hc=>⟨fun j hj=>by
      change r*c j=0;rw[hc.1 j hj,mul_zero],
      by
       have kq:∀ j,(if d j≤s then σ^[s-d j] (a j)*(r*c j) else 0) =
        r*(if d j≤s then σ^[s-d j] (a j)*c j else 0) :=
        fun j=>by
         split_ifs
         · ring
         · exact(mul_zero r).symm
       dsimp only[Pi.smul_apply,smul_eq_mul]
       rw[sum_congr rfl fun j _=>kq j,←mul_sum,hc.2,mul_zero]⟩}
   have kM:∀ s,(J s).FG:=fun s=>IsNoetherian.noetherian (J s);choose ks kd using kM
   let l:ℕ->(Fin q->R)->(Fin q->(gA R σ)ᵐᵒᵖ):=fun s c j =>
    op (eNF.symm (if d j≤s then aG (s-d j) (c j) else 0))
   let kD:gI (Fin q->(gA R σ)ᵐᵒᵖ) :=(iq (D+a1+1)).biUnion fun s=>(ks s).image (l s)
   have k8:∀ s,∀ c∈J s,l s c∈rightSyzygySubmodule f:=fun s c hc=>by
    change ∑ j,f j*eNF.symm (if d j≤s then aG (s-d j) (c j) else 0)=0
    apply eNF.injective;rw[map_zero,map_sum]
    have kq:∀ j,eNF (f j*eNF.symm (if d j≤s then aG (s-d j) (c j) else 0)) =
     aG s (if d j≤s then σ^[s-d j] (a j)*c j else 0):=fun j=>by
     rw[map_mul,ha j,eNF.apply_symm_apply];split_ifs with h
     · rw[bg,show d j+(s-d j)=s by omega]
     · rw[mul_zero,c8]
    rw[sum_congr rfl fun j _=>kq j]
    apply cG;intro m;rw[c0];by_cases kQ:m=s
    · subst kQ
      have w7:∀ j,(aG (σ:=σ) m (if d j≤m then σ^[m-d j] (a j)*c j else 0)).c m =
       if d j≤m then σ^[m-d j] (a j)*c j else 0:=fun j=>by
       dsimp only[aG];exact single_eq_same
      rw[sum_congr rfl fun j _=>w7 j];exact hc.2
    · exact sum_eq_zero fun j _=>by simp[aG,Ne.symm kQ]
   refine⟨kD,le_antisymm ?_ fun g hg=>?_⟩
   · rw[Submodule.span_le];intro x hx;rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hx) with⟨s,_,hs⟩
     rcases Finset.mem_image.1 hs with⟨c,hc,rfl⟩
     exact k8 s c (kd s▸io (Finset.mem_coe.2 hc))
   · let Sp:=span (gA R σ)ᵐᵒᵖ (kD:Set (Fin q->(gA R σ)ᵐᵒᵖ))
     have F:∀ s k2 Z,l s (k2+Z)=l s k2+l s Z:=fun s k2 Z =>
      funext fun j=>i2 (by
       change eNF.symm _ = eNF.symm _+eNF.symm _;rw[←map_add];congr 1
       split_ifs
       · exact e0 _ _ _
       · exact(add_zero 0).symm)
     have E:∀ s (r:R) c,l s (r•c)=op (eNF.symm (aG 0 r))•l s c:=fun s r c =>
      funext fun j=>i2 (by
       change eNF.symm _ = eNF.symm _*eNF.symm _;rw[←map_mul];congr 1
       split_ifs
       · rw[bg,add_zero,iterate_zero_apply];exact i0 (aG (s-d j)) (mul_comm r (c j))
       · exact(zero_mul _).symm)
     have kc:∀ s,∀ c∈J s,l s c∈Sp:=fun s=>by
      by_cases hs:s≤D+a1
      · intro c hc;have kG:c∈span R (ks s:Set _):=kd s▸hc
        refine span_induction (p:=fun u _=>l s u∈Sp)
         (fun u hu=>io (Finset.mem_coe.2 (Finset.mem_biUnion.2
          ⟨s,Finset.mem_range.2 (by omega),mem_image_of_mem _ (Finset.mem_coe.1 hu)⟩)))
         (by
          convert Sp.zero_mem;ext j;apply i2
          change eNF.symm _ = 0;split_ifs <;> simp[c8])
         (fun H U _ _ h₁ h₂=>F s H U▸Sp.add_mem h₁ h₂)
         (fun r u _ hu=>E s r u▸Sp.smul_mem _ hu) kG
      · obtain⟨V,rfl⟩:∃ V,s=D+a1+(V+1):=⟨s-D-a1-1,by
        omega⟩
        clear hs
        induction V with
        | zero =>
         intro c hc
         have k4:∑ j,σ^[a1+1] (b j)*c j=0:=by
          have:=hc.2;refine(sum_congr rfl fun j _=>?_).trans this
          have kv:=k5 j;rw[if_pos (by omega)]
          simp only[b,←iterate_add_apply];exact i0 (fun n=>σ^[n] (a j)*c j) (by omega)
         refine span_induction
          (p:=fun u _=>l (D+a1+1) u∈Sp)
          (fun u hu=>by
           rcases hu with⟨B,k0,rfl⟩
           have Q:B∈J (D+a1):=⟨fun j hj=>absurd (k5 j) (by omega),by
            refine(sum_congr rfl fun j _=>?_).trans k0
            have kv:=k5 j;rw[if_pos (by omega)]
            simp only[b,←iterate_add_apply];exact i0 (fun n=>σ^[n] (a j)*B j) (by omega)⟩
           have kG:B∈span R (ks (D+a1):Set _):=kd _▸Q
           have kk:l (D+a1) B∈Sp :=
            span_induction (p:=fun u _=>l (D+a1) u∈Sp)
             (fun u hu=>io (Finset.mem_coe.2 (Finset.mem_biUnion.2
              ⟨D+a1,Finset.mem_range.2 (by omega),mem_image_of_mem _ (Finset.mem_coe.1 hu)⟩)))
             (by
              convert Sp.zero_mem;ext j;apply i2
              change eNF.symm _ = 0;split_ifs <;> simp[c8])
             (fun H U _ _ h₁ h₂=>F _ H U▸Sp.add_mem h₁ h₂)
             (fun r u _ hu=>E _ r u▸Sp.smul_mem _ hu) kG
           have ka:l (D+a1+1) (fun j=>σ (B j)) =op (eNF.symm (aG 1 1))•l (D+a1) B :=
            funext fun j=>i2 (by
             have kv:=k5 j;change eNF.symm _ = eNF.symm _*eNF.symm _;rw[←map_mul];congr 1
             rw[if_pos (by omega),if_pos (by omega),bg,iterate_one,
              mul_one,show D+a1-d j+1=D+a1+1-d j by omega])
           exact ka▸Sp.smul_mem _ kk)
          (by
           convert Sp.zero_mem;ext j;apply i2
           change eNF.symm _ = 0;split_ifs <;> simp[c8])
          (fun H U _ _ h₁ h₂=>F _ H U▸Sp.add_mem h₁ h₂)
          (fun r u _ hu=>E _ r u▸Sp.smul_mem _ hu)
          (ku a1 le_rfl c k4)
        | succ V ih =>
         intro c hc;let m:=a1+V+1
         have k4:∑ j,σ^[m+1] (b j)*c j=0:=by
          refine(sum_congr rfl fun j _=>?_).trans hc.2
          have kv:=k5 j;rw[if_pos (by omega)]
          simp only[b,←iterate_add_apply];exact i0 (fun n=>σ^[n] (a j)*c j) (by omega)
         refine span_induction
          (p:=fun u _=>l (D+a1+(V+1+1)) u∈Sp)
          (fun u hu=>by
           rcases hu with⟨B,k0,rfl⟩
           have Q:B∈J (D+a1+(V+1)) :=⟨fun j hj=>absurd (k5 j) (by omega),by
             refine(sum_congr rfl fun j _=>?_).trans k0
             have kv:=k5 j;rw[if_pos (by omega)]
             simp only[b,←iterate_add_apply];exact i0 (fun n=>σ^[n] (a j)*B j) (by omega)⟩
           have ka:l (D+a1+(V+1+1)) (fun j=>σ (B j)) =op (eNF.symm (aG 1 1))•l (D+a1+(V+1)) B :=
            funext fun j=>i2 (by
             have kv:=k5 j;change eNF.symm _ = eNF.symm _*eNF.symm _;rw[←map_mul];congr 1
             rw[if_pos (by omega),if_pos (by omega),bg,iterate_one,mul_one]
             exact i0 (aG · (σ (B j))) (by omega))
           exact ka▸Sp.smul_mem _ (ih B Q))
          (by
           convert Sp.zero_mem;ext j;apply i2
           change eNF.symm _ = 0;split_ifs <;> simp[c8])
          (fun H U _ _ h₁ h₂=>F _ H U▸Sp.add_mem h₁ h₂)
          (fun r u _ hu=>E _ r u▸Sp.smul_mem _ hu)
          (ku m (by omega) c k4)
     let k6:ℕ:=Finset.univ.sup fun j=>d j+(eNF (g j).unop).c.support.sup id
     let cg:ℕ->Fin q->R:=fun s j =>if d j≤s then (eNF (g j).unop).c (s-d j) else 0
     have kp:∀ s,cg s∈J s:=fun s =>
      ⟨fun j hj=>if_neg (by omega),by
       have hc:=i0 (fun z=>(eNF z).c s) (show ∑ j,f j*(g j).unop=0 from hg)
       rw[map_zero,map_sum,c0] at hc;refine(sum_congr rfl fun j _=>?_).trans hc
       rw[map_mul,ha j]
       have kY:∀(V:ℕ) (r:R) (w:T),(aG V r*w).c s=if V≤s then σ^[s-V] r*w.c (s-V) else 0 :=
        fun V r ⟨w⟩=>by
         induction w using induction_linear with
         | zero =>
          change(aG V r*(0:au R σ)).c s=_;rw[mul_zero];change(0:R)=_;split_ifs
          · exact(mul_zero _).symm
          · rfl
         | add u v hu hv =>
          change(aG V r*((⟨u⟩:au R σ)+(⟨v⟩:au R σ))).c s=_;rw[mul_add]
          change(aG V r*(⟨u⟩:au R σ)).c s +(aG V r*(⟨v⟩:au R σ)).c s=_;rw[hu,hv];split_ifs
          · exact(mul_add _ (u (s-V)) (v (s-V))).symm
          · exact add_zero 0
         | single m x =>
          change(aG V r*aG m x).c s=_;rw[bg];dsimp only[aG];by_cases h1:V+m=s
          · subst h1
            rw[single_eq_same,if_pos (Nat.le_add_right V m),Nat.add_sub_cancel_left,single_eq_same]
          · rw[single_eq_of_ne' h1];by_cases h2:V≤s
            · rw[if_pos h2,single_eq_of_ne' (by omega),mul_zero]
            · rw[if_neg h2]
       rw[kY];split_ifs with h
       · simp only[cg,if_pos h]
       · rfl⟩
     have kN:g=∑ s∈iq (k6+1),l s (cg s):=by
      ext j;apply i2;apply eNF.injective
      have kI:(∑ s∈iq (k6+1),l s (cg s) j).unop = ∑ s∈iq (k6+1),(l s (cg s) j).unop :=
       induction_on (iq (k6+1)) rfl fun s t kR ih=>by rw[iu kR,iu kR,unop_add,ih]
      rw[Finset.sum_apply,kI,map_sum];apply cG;intro m;rw[c0]
      simp only[l,unop_op,eNF.apply_symm_apply,cg];by_cases hm:m∈(eNF (g j).unop).c.support
      · have w8:d j+m≤k6:=le_trans (Nat.add_le_add_left (le_sup (f :=id) hm) _)
         (le_sup (f:=fun i=>d i+(eNF (g i).unop).c.support.sup id) (mem_univ j))
        rw[sum_eq_single (d j+m) (fun s _ hs=>by
         split_ifs with h
         · simp[aG,show s-d j≠m by omega]
         · rfl)
         (fun h=>False.elim (h (Finset.mem_range.2 (by omega)))),
         if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
        simp[aG]
      · rw[Finsupp.notMem_support_iff.1 hm];refine(sum_eq_zero fun s _=>?_).symm
        split_ifs with h
        · simp only[aG,single_apply];split_ifs with he
          · exact he▸Finsupp.notMem_support_iff.1 hm
          · rfl
        · rfl
     rw[kN];exact Sp.sum_mem fun s _=>kc s (cg s) (kp s)
private lemma du (k : Type u) [h4 k] {d : ℕ} (Q : 2 ≤ d) :
 let R:=gH (Fin d) k
 let σ:=(blowupEndo k d).toRingHom
 Injective (blowupEndo k d) ∧ ¬Flat R (gy R σ) ∧gZ (gA R σ) ∧gJ (gA R σ) ∧gP (gA R σ) (d+1) ∧
  gN (gA R σ) (d+1) ∧
  (gF R (gy R σ)↔d=2) ∧
  (∀ hd3:3≤d,¬(principalRightIdeal (gu R (gy R σ)
    (MvPolynomial.X ⟨1,Nat.lt_of_lt_of_le (by omega) hd3⟩)) ⊓
    principalRightIdeal (gu R (gy R σ) (MvPolynomial.X ⟨2,hd3⟩))).FG ∧
   ¬IsRightCoherentRing (gA R σ) ∧
   ¬gY (gA R σ)):=by
 intro R σ;let A:Matrix (Fin d) (Fin d) ℕ:=fun i j =>if i.1=0 then 1 else if i=j then 1 else 0
 have c:Injective (blowupEndo k d) :=bS fun α₁ α₂ h=>by
   have B:∀ j:Fin d,j.1≠0->α₁ j=α₂ j:=fun j g=>by
    have:=congrFun h j
    simp only[if_neg g,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at this;exact this
   have E:=congrFun h ⟨0,by omega⟩;simp only[if_true,one_mul] at E
   have z:α₁ ⟨0,by omega⟩=α₂ ⟨0,by omega⟩:=by
    rw[←add_sum_erase _ _ (mem_univ (⟨0,by omega⟩:Fin d)),
     ←add_sum_erase _ _ (mem_univ (⟨0,by omega⟩:Fin d))] at E
    have I:∑ j∈Finset.univ.erase (⟨0,by omega⟩:Fin d),α₁ j =
     ∑ j∈Finset.univ.erase (⟨0,by omega⟩:Fin d),α₂ j :=
     sum_congr rfl fun j g=>B j fun N =>(Finset.mem_erase.1 g).1 (Fin.ext N)
    omega
   funext j;by_cases g:j.1=0
   · exact(show j=⟨0,by omega⟩ from Fin.ext g)▸z
   · exact B j g
 have e:¬Flat R (gy R σ) :=
  dm (A:=A) (i:=⟨0,by omega⟩) (j₁:=⟨0,by omega⟩)
   (j₂:=⟨1,by omega⟩) (fun h=>by have:=i0 Fin.val h;simp at this)
   (by simp[A]) (by simp[A])
 have t:gJ (gA R σ) :=bc R _ (bi k d)
 have hgd:=bR k d (fun _=>1) σ fun p=>by change eval _ (monomialEndo k A p)=0↔_;rw[d3]
 have q:∀ hd3:3≤d,¬(principalRightIdeal (gu R (gy R σ) (MvPolynomial.X ⟨1,by omega⟩)) ⊓
   principalRightIdeal (gu R (gy R σ) (MvPolynomial.X ⟨2,by omega⟩))).FG:=fun hd3=>by
  let a:Fin d:=⟨0,by omega⟩;let j₁:Fin d:=⟨1,by omega⟩;let j₂:Fin d:=⟨2,by omega⟩
  have D:∀(j:Fin d),j.1≠0->∀ n,σ^[n] (MvPolynomial.X j) =
   monomial (Finsupp.single a n+Finsupp.single j 1) 1:=fun j g n=>by
   induction n with
   | zero=>rw[iterate_zero_apply,single_zero,zero_add,MvPolynomial.X]
   | succ n ih =>
    rw[iterate_succ_apply',ih];change monomialEndo k A _ = _;rw[aQ]
    refine i0 (fun f=>monomial f (1:k)) (i8 fun i=>?_)
    change ∑ l,A i l*(Finsupp.single a n l+Finsupp.single j 1 l) =
     Finsupp.single a (n+1) i+Finsupp.single j 1 i
    have hj0:j≠a:=fun h=>g (i0 Fin.val h);by_cases s:i.1=0
    · have b:i=a:=Fin.ext s;subst b
      have G:∑ l:Fin d,Finsupp.single a n l=n:=by
       rw[sum_eq_single a (fun l _ y=>single_eq_of_ne y)
        (fun h=>False.elim (h (mem_univ a))),single_eq_same]
      have H:∑ l:Fin d,Finsupp.single j 1 l=1:=by
       rw[sum_eq_single j (fun l _ y=>single_eq_of_ne y)
        (fun h=>False.elim (h (mem_univ j))),single_eq_same]
      have r:∑ x:Fin d,A a x*(Finsupp.single a n x+Finsupp.single j 1 x) =
       (∑ l,Finsupp.single a n l)+∑ l,Finsupp.single j 1 l:=by
       rw[←iv];refine sum_congr rfl fun l _=>?_
       change(if (0:ℕ)=0 then 1 else _)*_ = _;simp
      rw[r,G,H,single_eq_same,single_eq_of_ne hj0.symm,add_zero]
    · have b:i≠a:=fun h=>s (i0 Fin.val h)
      simp only[A,if_neg s,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,single_eq_of_ne b]
  refine cn c (MvPolynomial.X_ne_zero j₁) (MvPolynomial.X_ne_zero j₂)
   (fun n=>monomial (Finsupp.single a n) 1) (fun n=>?_) fun n=>?_
  · rw[D j₁ (by
    simp[j₁]),D j₂ (by simp[j₂])]
    have v:(Finsupp.single a n+Finsupp.single j₁ 1) ⊓
     (Finsupp.single a n+Finsupp.single j₂ 1)=Finsupp.single a n:=by
     ext i;change min (Finsupp.single a n i+Finsupp.single j₁ 1 i)
      (Finsupp.single a n i+Finsupp.single j₂ 1 i)=Finsupp.single a n i
     by_cases w:i=j₁
     · have F:j₁≠j₂:=fun h=>by
        have:=i0 Fin.val h;simp[j₁,j₂] at this
       rw[w,single_eq_same,single_eq_of_ne F,add_zero];exact min_eq_right (le_succ _)
     · rw[single_eq_of_ne w,add_zero];exact min_eq_left (Nat.le_add_right _ _)
    have K:=eW (k:=k)
     (Finsupp.single a n+Finsupp.single j₁ 1)
     (Finsupp.single a n+Finsupp.single j₂ 1)
    rwa[v] at K
  · change ¬_∣monomialEndo k A _;rw[aQ,cR];intro J;have E:=J a
    have P:(∑ l,A a l*Finsupp.single a n l)=n:=by
     rw[sum_eq_single a (fun l _ y=>by rw[single_eq_of_ne y,mul_zero])
      (fun h=>False.elim (h (mem_univ a))),single_eq_same]
     simp[A,a]
    have z:n+1≤∑ l,A a l*Finsupp.single a n l:=by simpa using E
    omega
 refine⟨c,e,cC R c,t,hgd.1,hgd.2,⟨fun L=>by by_contra O;exact q (by omega) (bN L _ _),
   fun he=>by subst he;exact dE k⟩,
  fun hd3=>?_⟩
 have m:=q hd3
 have o:¬IsRightCoherentRing (gA R σ):=fun M =>m (bN (bD R _ M) _ _);exact⟨m,o,fun h=>o h.2.1⟩
end Priv

/-- Chase criterion for right coherence, closure of left coherence under finite presentation of
finitely generated submodules of finitely presented modules, left coherence of left Noetherian
rings, implication from right coherence to graded right coherence for tensor algebras, and the
Gersten--Waldhausen criterion inferring left and two-sided regular coherence from coherence and
finite global dimension. -/
theorem coherent_and_regular_coherent_foundations (S : Type u) [Ring S] : (IsRightCoherentRing S ↔
      (∀ a : S, (rightAnnihilatorIdeal a).FG) ∧ (∀ I J : Ideal Sᵐᵒᵖ, I.FG → J.FG → (I ⊓ J).FG)) ∧
    (IsRightCoherentRing S ↔ ∀ (q : ℕ) (f : Fin q → S), (rightSyzygySubmodule f).FG) ∧
    (IsLeftCoherentRing S → ∀ (M : Type u) [AddCommGroup M] [Module S M],
        Module.FinitePresentation S M →
        ∀ N : Submodule S M, N.FG → Module.FinitePresentation S N) ∧
    (IsNoetherianRing S → IsLeftCoherentRing S) ∧
    (∀ g : ℕ, IsLeftCoherentRing S → LeftGlobalDimLE S g → IsLeftRegularCoherentRing S) ∧
    (∀ g₁ g₂ : ℕ, IsCoherentRing S → LeftGlobalDimLE S g₁ → RightGlobalDimLE S g₂ →
      IsRegularCoherentRing S) :=
  ⟨(eu Sᵐᵒᵖ).trans
      ⟨fun h => ⟨fun a => by
          have heq : rightAnnihilatorIdeal a = d6 (MulOpposite.op a) := by
            ext x
            exact ⟨fun hx => congrArg MulOpposite.op hx, fun hx => congrArg MulOpposite.unop hx⟩
          exact heq ▸ h.2 (MulOpposite.op a), h.1⟩,
        fun h => ⟨h.2, fun a => by
          have heq : d6 a = rightAnnihilatorIdeal a.unop := by
            ext x
            exact ⟨fun hx => congrArg MulOpposite.unop hx, fun hx => congrArg MulOpposite.op hx⟩
          exact heq ▸ h.1 a.unop⟩⟩,
    cd S,
    fun hS _ _ _ hM N hN => @el S _ hS _ _ _ hM N hN,
    fun hN => @dF S _ hN,
    fun _ hC hg => ax hC hg,
    fun _ _ hC h1 h2 =>
      ⟨ax hC.1 h1,
        ax hC.2 h2⟩⟩

/-- Universal property, injectivity of the degree-`0` embedding `iota_0 : R -> T_R(M)`, uniqueness
up to ring isomorphism, and implication from right coherence to graded right coherence for the
tensor algebra `T_R(M)` of an arbitrary `(R, R)`-bimodule `M`, together with isomorphism
invariance of coherence, stable coherence, global dimension, and regular coherence. -/
theorem tensorRing_universal_and_invariance (R M : Type u) [Ring R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    IsTensorRingOf R M (TensorRing R M) ∧ Function.Injective (tensorRingIota0 R M) ∧
    (∀ (T : Type u) [Ring T], IsTensorRingOf R M T → Nonempty (TensorRing R M ≃+* T)) ∧
    (IsRightCoherentRing (TensorRing R M) → IsGradedRightCoherentTensorRing R M) ∧
    (∀ (S₁ S₂ : Type u) [Ring S₁] [Ring S₂], (S₁ ≃+* S₂) →
      (IsCoherentRing S₁ ↔ IsCoherentRing S₂) ∧
      (IsStablyCoherentRing S₁ ↔ IsStablyCoherentRing S₂) ∧
      (IsRegularCoherentRing S₁ ↔ IsRegularCoherentRing S₂) ∧
      (IsStablyRegularCoherentRing S₁ ↔ IsStablyRegularCoherentRing S₂)) :=
  ⟨eR R M,
    ex R M,
    fun T _ hT => eH R M T hT,
    bD R M,
    fun _ _ _ _ e =>
      ⟨and_congr (aX e) (c6 e),
        and_congr (c3 e) (de e),
        and_congr (cs e) (e6 e),
        and_congr (cy e)
          (dG e)⟩⟩

/-- Unconditional left coherence and left stable coherence of the tensor algebra `T_R(M)` for
every left Noetherian (not necessarily commutative) ring `R` and every right-projective
`(R, R)`-bimodule `M` (of arbitrary, possibly infinite right rank and arbitrary left `R`-action).
-/
theorem tensorRing_left_stably_coherent (R M : Type u) [Ring R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Module.Projective Rᵐᵒᵖ M] :
    IsLeftCoherentRing (TensorRing R M) ∧ IsLeftStablyCoherentRing (TensorRing R M) :=
  ⟨bE R M, aT R M⟩

/-- Universal two-sided global dimension bound `l.gldim(T_R(M)) <= l.gldim(R) + 1` and
`r.gldim(T_R(M)) <= r.gldim(R) + 1` for every right-projective `(R, R)`-bimodule `M` (with no
assumption on the left `R`-module structure of `M`), noncommutative Hilbert syzygy bound on
finite-rank polynomial extensions, and unconditional left and left stably regular coherence of
`T_R(M)` when `R` is left Noetherian of finite left global dimension. -/
theorem tensorRing_globalDim_and_left_stably_regular_coherent (R M : Type u) [Ring R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Module.Projective Rᵐᵒᵖ M] :
    (∀ g : ℕ, LeftGlobalDimLE R g → LeftGlobalDimLE (TensorRing R M) (g + 1)) ∧
    (∀ g : ℕ, RightGlobalDimLE R g → RightGlobalDimLE (TensorRing R M) (g + 1)) ∧
    (∀ g n : ℕ, LeftGlobalDimLE R g →
      LeftGlobalDimLE (PolyExt (TensorRing R M) (ULift.{u} (Fin n))) (g + 1 + n)) ∧
    (IsNoetherianRing R → ∀ g : ℕ, LeftGlobalDimLE R g →
      IsLeftRegularCoherentRing (TensorRing R M) ∧
      IsLeftStablyRegularCoherentRing (TensorRing R M)) :=
  ⟨fun _ hg => aE R M hg,
    fun _ hg => aM R M hg,
    fun _ n hg => cO (aE R M hg) n,
    fun hN _ hg =>
      let _ := hN
      have hS := bc R M hg
      ⟨ax (bE R M)
          (aE R M hg), hS⟩⟩

/-- Two-sided stable coherence and two-sided stably regular coherence of `T_R(M)` (of arbitrary,
possibly infinite rank on both sides) for every two-sided Noetherian ring `R` and every
`(R, R)`-bimodule `M` that is projective both as a left `R`-module and as a right `R`-module. -/
theorem tensorRing_two_sided_projective_regular_coherent (R M : Type u) [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Module.Projective R M] [Module.Projective Rᵐᵒᵖ M] : IsCoherentRing (TensorRing R M) ∧
    IsStablyCoherentRing (TensorRing R M) ∧
    (∀ g₁ g₂ : ℕ, LeftGlobalDimLE R g₁ → RightGlobalDimLE R g₂ →
      IsRegularCoherentRing (TensorRing R M) ∧ IsStablyRegularCoherentRing (TensorRing R M) ∧
      LeftGlobalDimLE (TensorRing R M) (g₁ + 1) ∧
      RightGlobalDimLE (TensorRing R M) (g₂ + 1)) := by
  have hLSC := aT R M
  have hRSC := d5 R M
  have hLC := bE R M
  have hRC : IsRightCoherentRing (TensorRing R M) :=
    (aX (bj (TensorRing R M)ᵐᵒᵖ)).1 (hRSC (ULift (Fin 0)))
  refine ⟨⟨hLC, hRC⟩, ⟨hLSC, hRSC⟩, fun g₁ g₂ hg₁ hg₂ => ?_⟩
  have ht₁ := aE R M hg₁
  have ht₂ := aM R M hg₂
  exact ⟨⟨ax hLC ht₁,
      ax hRC ht₂⟩,
    ⟨aP hLSC ht₁,
      aN hRSC ht₂⟩, ht₁, ht₂⟩

/-- General noncommutative and commutative Emerton theorem for tensor algebras: if `R` is right
Noetherian and `M` is right finitely generated and left flat (`IsLeftFlatMod R M`, which agrees
with `Module.Flat R M` when `R` is commutative), then `T_R(M)` is right coherent and right stably
coherent; if in addition `R` is left Noetherian and `M` is right projective, then `T_R(M)` is
two-sided stably coherent, and under finite left and right global dimensions of `R`, `T_R(M)` is
two-sided regular coherent and two-sided stably regular coherent. -/
theorem tensorRing_emerton_two_sided_stably_regular_coherent :
    (∀ (R M : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
        [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
        [Module.Finite Rᵐᵒᵖ M], IsLeftFlatMod R M →
        IsRightCoherentRing (TensorRing R M) ∧ IsRightStablyCoherentRing (TensorRing R M)) ∧
    (∀ (R M : Type u) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
        [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
        [Module.Projective Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (g₁ g₂ : ℕ),
      IsLeftFlatMod R M → LeftGlobalDimLE R g₁ → RightGlobalDimLE R g₂ →
        IsCoherentRing (TensorRing R M) ∧ IsStablyCoherentRing (TensorRing R M) ∧
        IsRegularCoherentRing (TensorRing R M) ∧ IsStablyRegularCoherentRing (TensorRing R M)) ∧
    (∀ (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M],
      IsLeftFlatMod R M ↔ Module.Flat R M) ∧ (∀ (R M : Type u) [CommRing R] [IsNoetherianRing R]
        [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
        [Module.Projective Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] [Module.Flat R M] (g : ℕ),
      LeftGlobalDimLE R g → IsRegularCoherentRing (TensorRing R M) ∧
        IsStablyRegularCoherentRing (TensorRing R M) ∧ LeftGlobalDimLE (TensorRing R M) (g + 1) ∧
        RightGlobalDimLE (TensorRing R M) (g + 1)) :=
  ⟨fun R M _ _ _ _ _ _ _ hF =>
      ⟨bB R M hF,
        bq R M hF⟩,
    fun R M _ _ _ _ _ _ _ _ _ _ _ hF hg₁ hg₂ =>
      have hLC := bE R M
      have hRC := bB R M hF
      ⟨⟨hLC, hRC⟩,
        ⟨aT R M,
          bq R M hF⟩,
        ⟨ax hLC (aE R M hg₁),
          ax hRC
            (aM R M hg₂)⟩,
        ⟨bc R M hg₁,
          aN
            (bq R M hF)
            (aM R M hg₂)⟩⟩,
    fun R M _ _ _ => c5 R M,
    fun R M _ _ _ _ _ _ _ _ hFl _ hg =>
      have hF := (c5 R M).2 hFl
      have hgR := b8 hg
      have _ : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_of_surjective R Rᵐᵒᵖ
        (b7 R).toRingHom (b7 R).surjective
      ⟨⟨ax (bE R M)
            (aE R M hg),
          ax
            (bB R M hF)
            (aM R M hgR)⟩,
        bb R M hF hg hgR,
        aE R M hg,
        aM R M hgR⟩⟩

/-- Genuine non-Noetherian two-sided stably regular coherent tensor algebras (in both left-finite
characteristic-free and non-left-finite imperfect Frobenius regimes): for every field `k` and
`e >= 2`, `k[X][t; X |-> X^e]` is a two-sided stably regular coherent domain of exact left and
right global dimension `2` with left-finite flat bimodule that is neither left nor right
Noetherian; for every prime `p`, the Frobenius skew polynomial ring over `F_p(u_0, u_1, ...)[X]`
is a two-sided stably regular coherent domain of exact left and right global dimension `2` whose
rank-`1` right-free bimodule is left flat but not left finitely generated, and which is neither
left nor right Noetherian. -/
theorem non_noetherian_stably_regular_coherent_separations :
    (∀ (k : Type u) [Field k] (e : ℕ), 2 ≤ e →
      Module.Flat (Polynomial k) (EndoBimodule (Polynomial k) (polyPowEndo k e).toRingHom) ∧
      Module.Finite (Polynomial k) (EndoBimodule (Polynomial k) (polyPowEndo k e).toRingHom) ∧
      IsDomain (SkewPoly (Polynomial k) (polyPowEndo k e).toRingHom) ∧
      IsStablyRegularCoherentRing (SkewPoly (Polynomial k) (polyPowEndo k e).toRingHom) ∧
      ExactLeftGlobalDim (SkewPoly (Polynomial k) (polyPowEndo k e).toRingHom) 2 ∧
      ExactRightGlobalDim (SkewPoly (Polynomial k) (polyPowEndo k e).toRingHom) 2 ∧
      ¬ IsNoetherianRing (SkewPoly (Polynomial k) (polyPowEndo k e).toRingHom) ∧
      ¬ IsNoetherianRing (SkewPoly (Polynomial k) (polyPowEndo k e).toRingHom)ᵐᵒᵖ) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)], Module.Flat (Polynomial (InfRatField p))
        (EndoBimodule (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) ∧
      ¬ Module.Finite (Polynomial (InfRatField p))
          (EndoBimodule (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) ∧
      IsDomain (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) ∧
      IsStablyRegularCoherentRing (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) ∧
      ExactLeftGlobalDim (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) 2 ∧
      ExactRightGlobalDim (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) 2 ∧
      ¬ IsNoetherianRing (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p)) ∧
      ¬ IsNoetherianRing (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p))ᵐᵒᵖ) :=
  ⟨fun k _ _ he => (fP k he).2, fun p _ => (fp p).2⟩

/-- Rank-`1` smooth surface domain disproof of right coherence, graded right coherence, and
two-sided regular coherence (in every characteristic): for every field `k`, `R = k[X_0, X_1]` is a
smooth commutative Noetherian domain over `k`, and for `sigma(X_0) = X_0^2, sigma(X_1) = X_0 X_1`
(`surfaceEndo k`), the bimodule `M = {}_sigma R_R` is `k`-central, indecomposable, free of rank `1`
on the right, and non-flat on the left, while `T = T_R(M)` is an integral domain that is left
stably regular coherent of exact left and right global dimension `3`, yet `X_0 T cap X_1 T` is not
finitely generated and `T` fails graded right coherence, right coherence, and regular coherence. -/
theorem surfaceEndo_disproves_right_regular_coherence (k : Type u) [Field k] :
    (¬ ∀ (R : Type u) [CommRing R] [Algebra k R],
        Algebra.Smooth k R → IsNoetherianRing R → IsDomain R →
        ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M],
          Module.Free Rᵐᵒᵖ M → Module.Finite Rᵐᵒᵖ M →
          IsCentralBimodule k R M → IsIndecomposableBimodule R M →
          IsRegularCoherentRing (TensorRing R M)) ∧ Algebra.Smooth k (MvPolynomial (Fin 2) k) ∧
    IsNoetherianRing (MvPolynomial (Fin 2) k) ∧ Function.Injective (surfaceEndo k) ∧
    IsCentralBimodule k (MvPolynomial (Fin 2) k)
      (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    IsIndecomposableBimodule (MvPolynomial (Fin 2) k)
      (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    Nonempty (Module.Basis (Fin 1) (MvPolynomial (Fin 2) k)ᵐᵒᵖ
      (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom)) ∧
    ¬ Module.Flat (MvPolynomial (Fin 2) k)
        (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    IsDomain (SkewPoly (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    IsLeftStablyRegularCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    ExactLeftGlobalDim (SkewPoly (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) 3 ∧
    ExactRightGlobalDim (SkewPoly (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) 3 ∧
    ¬ (principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
            (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) (MvPolynomial.X 0)) ⊓
        principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
            (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom)
            (MvPolynomial.X 1))).FG ∧ ¬ IsGradedRightCoherentTensorRing (MvPolynomial (Fin 2) k)
        (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    ¬ IsRightCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) ∧
    ¬ IsRegularCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) := by
  have hU := fo k (a := 2) (b := 1) (c := 1) (by omega) (by omega) (by omega)
  have hgd := bR k 2 (fun _ => 1) (surfaceEndo k).toRingHom fun p => by
    change MvPolynomial.eval _ (monomialEndo k _ p) = 0 ↔ _; rw [d3]
  have hm : (1 / (2 - 1) + 1 : ℕ) = 2 := rfl
  have hX01 : ¬ (principalRightIdeal
        (tensorRingIota0 (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom) (MvPolynomial.X 0)) ⊓
      principalRightIdeal
        (tensorRingIota0 (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (surfaceEndo k).toRingHom)
          (MvPolynomial.X 1))).FG := by
    let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![2, 1], ![0, 1]]
    let σ := (surfaceEndo k).toRingHom
    have h0 : ∀ n, σ^[n] (MvPolynomial.X 0) =
        MvPolynomial.monomial (Finsupp.single 0 (2 ^ n)) (1 : k) := fun n => by
      induction n with
      | zero => rw [Function.iterate_zero_apply, pow_zero, MvPolynomial.X]
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih]; change monomialEndo k A _ = _
          rw [aQ]
          exact congrArg (fun f => MvPolynomial.monomial f (1 : k))
            (Finsupp.ext fun i => by
              fin_cases i <;> simp [A, Fin.sum_univ_two, pow_succ, mul_comm 2])
    have h1 : ∀ n, σ^[n] (MvPolynomial.X 1) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![2 ^ n - 1, 1]) (1 : k) := fun n => by
      induction n with
      | zero =>
          rw [Function.iterate_zero_apply, MvPolynomial.X]
          exact congrArg (fun f => MvPolynomial.monomial f (1 : k))
            (Finsupp.ext fun i => by fin_cases i <;> simp)
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih]; change monomialEndo k A _ = _
          rw [aQ]
          refine congrArg (fun f => MvPolynomial.monomial f (1 : k)) (Finsupp.ext fun i => ?_)
          fin_cases i
          · change 2 * (2 ^ n - 1) + 1 * 1 = 2 ^ (n + 1) - 1
            have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega
          · simp [A, Fin.sum_univ_two]
    refine cn hU.1 (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
      (fun n => MvPolynomial.monomial (Finsupp.single 0 (2 ^ n - 1)) 1) (fun n => ?_) fun n => ?_
    · change IsGCD (σ^[n] (MvPolynomial.X 0)) (σ^[n] (MvPolynomial.X 1)) _; rw [h0, h1]
      have hinf : Finsupp.single (0 : Fin 2) (2 ^ n) ⊓
          Finsupp.equivFunOnFinite.symm ![2 ^ n - 1, 1] = Finsupp.single 0 (2 ^ n - 1) := by
        ext i; fin_cases i
        · simp
        · simp
      have hg := eW (k := k) (Finsupp.single (0 : Fin 2) (2 ^ n))
        (Finsupp.equivFunOnFinite.symm ![2 ^ n - 1, 1])
      rwa [hinf] at hg
    · change ¬ _ ∣ monomialEndo k A _; rw [aQ, cR]
      intro hle
      have h0' : 2 ^ (n + 1) - 1 ≤ 2 * (2 ^ n - 1) := by
        simpa [A, Fin.sum_univ_two] using hle 0
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ] at h0'; omega
  have hSm : Algebra.Smooth k (MvPolynomial (Fin 2) k) := ⟨inferInstance, inferInstance⟩
  exact ⟨fun H => hU.2.2.2.2.2.2 (H (MvPolynomial (Fin 2) k) hSm inferInstance
      inferInstance _ inferInstance inferInstance (ee k _ (surfaceEndo k))
      (dn _ _)),
    hSm, inferInstance, hU.1, ee k _ (surfaceEndo k),
    dn _ _, ⟨fJ _ _⟩, hU.2.1, hU.2.2.1,
    bc _ _ (bi k 2),
    hgd.1, hgd.2, hX01, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩

/-- Infinite upper-triangular family `sigma(X_0) = X_0^a, sigma(X_1) = X_0^b X_1^c` (`a > c >= 1`,
`b >= 1`) with exponent threshold `m = b / (a - c) + 1`, sharpness of that threshold at
`(a, b, c) = (2, 2, 1)` where `X_0 T cap X_1 T` is finitely generated while `X_0^3 T cap X_1 T`
is not, and failure of graded right coherence, right coherence, and regular coherence for the
symmetric toric endomorphism `sigma(X_0) = X_0^2 X_1, sigma(X_1) = X_0 X_1^2` (of exact left and
right global dimension `3`). -/
theorem planar_toric_non_right_coherence_and_sharpness (k : Type u) [Field k] :
    (∀ a b c : ℕ, c < a → 1 ≤ c → 1 ≤ b → Function.Injective (upperTriEndo k a b c) ∧
      ¬ Module.Flat (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom) ∧
      IsDomain (SkewPoly (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom) ∧
      ¬ (principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
              (EndoBimodule (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom)
              (MvPolynomial.X 0 ^ (b / (a - c) + 1))) ⊓ principalRightIdeal
            (tensorRingIota0 (MvPolynomial (Fin 2) k)
              (EndoBimodule (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom)
              (MvPolynomial.X 1))).FG ∧ ¬ IsGradedRightCoherentTensorRing (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom) ∧
      ¬ IsRightCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom) ∧
      ¬ IsRegularCoherentRing
          (SkewPoly (MvPolynomial (Fin 2) k) (upperTriEndo k a b c).toRingHom)) ∧
    (principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (upperTriEndo k 2 2 1).toRingHom)
          (MvPolynomial.X 0)) ⊓ principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (upperTriEndo k 2 2 1).toRingHom)
          (MvPolynomial.X 1))).FG ∧ (Function.Injective (symToricEndo k) ∧
      ¬ Module.Flat (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom) ∧
      IsDomain (SkewPoly (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom) ∧
      ExactLeftGlobalDim (SkewPoly (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom) 3 ∧
      ExactRightGlobalDim (SkewPoly (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom) 3 ∧
      ¬ (principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
              (EndoBimodule (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom)
              (MvPolynomial.X 0)) ⊓ principalRightIdeal (tensorRingIota0 (MvPolynomial (Fin 2) k)
              (EndoBimodule (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom)
              (MvPolynomial.X 1))).FG ∧ ¬ IsGradedRightCoherentTensorRing (MvPolynomial (Fin 2) k)
          (EndoBimodule (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom) ∧
      ¬ IsRightCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom) ∧
      ¬ IsRegularCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom)) :=
  ⟨fun _ _ _ hac hc hb => fo k hac hc hb,
    fd k,
    fN k⟩

/-- Rank-`2` smooth curve (Dedekind PID) disproof of right coherence, graded right coherence, and
two-sided regular coherence (in every characteristic): over the smooth Dedekind domain `R = k[X]`,
`CurveRankTwoBimodule k` is `k`-central, indecomposable, free of rank `2` on the right, and
non-flat on the left; `T = T_R(M)` is left stably regular coherent of exact left and right global
dimension `2`, yet `r.ann_T(X)` is not finitely generated, `X T` is not finitely presented, and
`T` fails graded right coherence, right coherence, and regular coherence. -/
theorem curveRankTwo_disproves_right_regular_coherence (k : Type u) [Field k] :
    Algebra.Smooth k (Polynomial k) ∧ IsDedekindDomain (Polynomial k) ∧
    Module.Free (Polynomial k)ᵐᵒᵖ (CurveRankTwoBimodule k) ∧
    Module.Finite (Polynomial k)ᵐᵒᵖ (CurveRankTwoBimodule k) ∧
    Nonempty (Module.Basis (Fin 2) (Polynomial k)ᵐᵒᵖ (CurveRankTwoBimodule k)) ∧
    IsCentralBimodule k (Polynomial k) (CurveRankTwoBimodule k) ∧
    IsIndecomposableBimodule (Polynomial k) (CurveRankTwoBimodule k) ∧
    ¬ Module.Flat (Polynomial k) (CurveRankTwoBimodule k) ∧
    IsLeftStablyRegularCoherentRing (TensorRing (Polynomial k) (CurveRankTwoBimodule k)) ∧
    ExactLeftGlobalDim (TensorRing (Polynomial k) (CurveRankTwoBimodule k)) 2 ∧
    ExactRightGlobalDim (TensorRing (Polynomial k) (CurveRankTwoBimodule k)) 2 ∧
    ¬ (rightAnnihilatorIdeal
        (tensorRingIota0 (Polynomial k) (CurveRankTwoBimodule k) Polynomial.X)).FG ∧
    ¬ Module.FinitePresentation (TensorRing (Polynomial k) (CurveRankTwoBimodule k))ᵐᵒᵖ
        (principalRightIdeal
          (tensorRingIota0 (Polynomial k) (CurveRankTwoBimodule k) Polynomial.X)) ∧
    ¬ IsGradedRightCoherentTensorRing (Polynomial k) (CurveRankTwoBimodule k) ∧
    ¬ IsRightCoherentRing (TensorRing (Polynomial k) (CurveRankTwoBimodule k)) ∧
    ¬ IsRegularCoherentRing (TensorRing (Polynomial k) (CurveRankTwoBimodule k)) :=
  have _ : Algebra.Smooth k (Polynomial k) :=
    @Algebra.Smooth.of_equiv k _ (MvPolynomial PUnit.{u + 1} k) (Polynomial k) _ _ _ _
      ⟨inferInstance, inferInstance⟩ (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1})
  ⟨inferInstance, inferInstance, fx k⟩

/-- Non-necessity of left flatness I (field-image endomorphisms): for every commutative Noetherian
ring `R` and every ring endomorphism `sigma : R ->+* R` whose image `sigma(R)` is a subfield of `R`
(with no surjectivity restriction on `sigma|_{sigma(R)}`), `R[t; sigma]` is two-sided stably
coherent, and two-sided stably regular coherent whenever `l.gldim(R) <= g`, while `{}_sigma R_R` is
never left flat when `R` is a non-field integral domain; explicitly realized by `frobAugEndo p` on
`F_p(u)[X]`, whose restriction to `sigma(R)` is strictly non-surjective and whose skew polynomial
ring has exact left and right global dimension `2`. -/
theorem field_image_two_sided_stably_regular_coherent :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (σ : R →+* R), IsField σ.range →
        IsStablyCoherentRing (SkewPoly R σ) ∧ (∀ g : ℕ, LeftGlobalDimLE R g →
          IsStablyRegularCoherentRing (SkewPoly R σ) ∧ LeftGlobalDimLE (SkewPoly R σ) (g + 1) ∧
          RightGlobalDimLE (SkewPoly R σ) (g + 1))) ∧
    (∀ (R : Type u) [CommRing R] [IsDomain R] (σ : R →+* R),
      IsField σ.range → ¬ IsField R → ¬ Module.Flat R (EndoBimodule R σ)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)], IsField (frobAugEndo p).range ∧
      (∃ y : (frobAugEndo p).range, ∀ x : (frobAugEndo p).range, frobAugEndo p x.1 ≠ y.1) ∧
      ¬ Module.Flat (Polynomial (UniRatField p))
          (EndoBimodule (Polynomial (UniRatField p)) (frobAugEndo p)) ∧ IsStablyRegularCoherentRing
        (SkewPoly (Polynomial (UniRatField p)) (frobAugEndo p)) ∧
      ExactLeftGlobalDim (SkewPoly (Polynomial (UniRatField p)) (frobAugEndo p)) 2 ∧
      ExactRightGlobalDim (SkewPoly (Polynomial (UniRatField p)) (frobAugEndo p)) 2) :=
  ⟨fun R _ _ σ hK =>
      have hL := aT R (EndoBimodule R σ)
      have hR := cu σ hK
      ⟨⟨hL, hR⟩, fun _ hg =>
        have ht₁ := aE R _ hg
        have ht₂ := aM R _ (b8 hg)
        ⟨⟨aP hL ht₁,
            aN hR ht₂⟩, ht₁, ht₂⟩⟩,
    fun _ _ _ σ hK hnF => bQ fun hinj =>
      hnF (MulEquiv.isField hK (RingEquiv.ofBijective σ.rangeRestrict
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), σ.rangeRestrict_surjective⟩).toMulEquiv),
    fun p _ =>
      have h := fQ p
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Non-necessity of left flatness II (idempotent flat retractions): for every commutative
Noetherian ring `R` and every idempotent endomorphism `sigma : R ->+* R` (`sigma^2 = sigma`) such
that `R` is flat over `sigma(R)`, `R[t; sigma]` is two-sided stably coherent, and two-sided stably
regular coherent whenever `l.gldim(R) <= g`; explicitly instantiated by the coordinate projections
`coordProjEndo k d r` on `k[X_0, ..., X_{d-1}]` for all `0 <= r < d`, yielding non-flat two-sided
stably regular coherent tensor algebras of exact left and right global dimension `d + 1`. -/
theorem idempotent_flat_retraction_stably_regular_coherent :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (σ : R →+* R),
      σ.comp σ = σ → Module.Flat σ.range R → IsStablyCoherentRing (SkewPoly R σ) ∧
        (∀ g : ℕ, LeftGlobalDimLE R g → IsStablyRegularCoherentRing (SkewPoly R σ) ∧
          LeftGlobalDimLE (SkewPoly R σ) (g + 1) ∧ RightGlobalDimLE (SkewPoly R σ) (g + 1))) ∧
    (∀ (k : Type u) [Field k] (d r : ℕ), r < d →
      (coordProjEndo k d r).toRingHom.comp (coordProjEndo k d r).toRingHom =
        (coordProjEndo k d r).toRingHom ∧
      Module.Flat (coordProjEndo k d r).toRingHom.range (MvPolynomial (Fin d) k) ∧
      ¬ Module.Flat (MvPolynomial (Fin d) k)
          (EndoBimodule (MvPolynomial (Fin d) k) (coordProjEndo k d r).toRingHom) ∧
      IsStablyRegularCoherentRing
        (SkewPoly (MvPolynomial (Fin d) k) (coordProjEndo k d r).toRingHom) ∧ ExactLeftGlobalDim
        (SkewPoly (MvPolynomial (Fin d) k) (coordProjEndo k d r).toRingHom) (d + 1) ∧
      ExactRightGlobalDim
        (SkewPoly (MvPolynomial (Fin d) k) (coordProjEndo k d r).toRingHom) (d + 1)) :=
  ⟨fun R _ _ σ hid hF =>
      have hL := aT R (EndoBimodule R σ)
      have hR := cS σ hid hF
      ⟨⟨hL, hR⟩, fun _ hg =>
        have ht₁ := aE R _ hg
        have ht₂ := aM R _ (b8 hg)
        ⟨⟨aP hL ht₁,
            aN hR ht₂⟩, ht₁, ht₂⟩⟩,
    fun k _ _ _ hr =>
      have h := fH k hr
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Unconditional Dedekind rank-`1` regular coherence theorem (sharp in both Krull dimension `<= 1`
and right rank `1`): for every Dedekind domain `R` and every ring endomorphism `sigma : R ->+* R`
(with no injectivity, surjectivity, flatness, or finiteness assumption), `R` has global dimension
at most `1`, the tensor algebra `T_R({}_sigma R_R) = R[t; sigma]` is unconditionally two-sided
regular coherent and two-sided stably regular coherent of left and right global dimension at most
`2`, and `{}_sigma R_R` is left flat if and only if `sigma` is injective or `R` is a field. -/
theorem dedekind_rank_one_unconditional_regular_coherent (R : Type u) [CommRing R]
    [IsDedekindDomain R] (σ : R →+* R) : LeftGlobalDimLE R 1 ∧
    IsRegularCoherentRing (SkewPoly R σ) ∧ IsStablyRegularCoherentRing (SkewPoly R σ) ∧
    LeftGlobalDimLE (SkewPoly R σ) 2 ∧ RightGlobalDimLE (SkewPoly R σ) 2 ∧
    (Module.Flat R (EndoBimodule R σ) ↔ Function.Injective σ ∨ IsField R) := by
  have hgR := cT R
  rcases f4 R σ with ⟨hSRC, hgL, hgRi, hF⟩
  have hLC : IsLeftCoherentRing (SkewPoly R σ) :=
    (aX (bj (SkewPoly R σ))).1 (hSRC.1.1 (ULift (Fin 0)))
  have hRC : IsRightCoherentRing (SkewPoly R σ) :=
    (aX (bj (SkewPoly R σ)ᵐᵒᵖ)).1
      (hSRC.2.1 (ULift (Fin 0)))
  exact ⟨hgR,
    ⟨ax hLC hgL,
      ax hRC hgRi⟩,
    hSRC, hgL, hgRi, hF⟩

/-- UFD gcd-stabilization obstruction to right coherence and graded right coherence: for every
unique factorization domain `R` and every injective ring endomorphism `sigma : R ->+* R`, if
`R[t; sigma]` is graded right coherent (in particular if it is right coherent), then for every pair
of nonzero elements `a, b in R` there exists `N` such that for all `n >= N`, `sigma` sends any gcd
of `(sigma^n(a), sigma^n(b))` to a gcd of `(sigma^{n+1}(a), sigma^{n+1}(b))`. -/
theorem ufd_gcd_stabilization_of_right_coherent (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (σ : R →+* R) (hσ : Function.Injective σ)
    (hG : IsGradedRightCoherentTensorRing R (EndoBimodule R σ))
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : R,
      IsGCD (σ^[n] a) (σ^[n] b) g → IsGCD (σ^[n + 1] a) (σ^[n + 1] b) (σ g) :=
  dp hσ ha hb (bN hG a b)

/-- Complete characterization of left flatness for monomial endomorphisms `monomialEndo k A` on
`k[X_0, ..., X_{d-1}]`: `{}_{sigma_A} R_R` is left flat if and only if `A` is a generalized
permutation matrix with positive entries (one positive entry in each row and column and zeros
elsewhere), in which case `R[t; sigma_A]` is a two-sided stably regular coherent domain of left and
right global dimension at most `d + 1`. -/
theorem monomialEndo_flat_iff_generalized_perm (k : Type u) [Field k] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℕ) : (Module.Flat (MvPolynomial (Fin d) k)
        (EndoBimodule (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) ↔
      ∃ (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
        (∀ j : Fin d, 1 ≤ e j) ∧ ∀ i j : Fin d, A i j = if i = π j then e j else 0) ∧
    (Module.Flat (MvPolynomial (Fin d) k)
        (EndoBimodule (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) →
      IsDomain (SkewPoly (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) ∧
      IsStablyRegularCoherentRing
        (SkewPoly (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) ∧ ExactLeftGlobalDim
        (SkewPoly (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) (d + 1) ∧
      ExactRightGlobalDim
        (SkewPoly (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) (d + 1)) := by
  refine ⟨dz k A, fun hF => ?_⟩
  rcases (dz k A).1 hF with ⟨π, e, he, hA⟩
  have hinj : Function.Injective (monomialEndo k A) :=
    bS fun α₁ α₂ h => funext fun j => by
      have hi := congrFun h (π j)
      simp only [hA, ite_mul, zero_mul,
        show ∀ l : Fin d, (π j = π l) ↔ (l = j) from fun l => ⟨fun h' => π.injective h'.symm,
          fun h' => h' ▸ rfl⟩,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at hi
      exact Nat.eq_of_mul_eq_mul_left (he j) hi
  have hgR := bi k d
  have hgd := bR k d (fun _ => 1) (monomialEndo k A).toRingHom
    fun p => by change MvPolynomial.eval _ (monomialEndo k A p) = 0 ↔ _; rw [d3]
  have _ : IsNoetherianRing (MvPolynomial (Fin d) k)ᵐᵒᵖ := isNoetherianRing_of_surjective _ _
    (b7 (MvPolynomial (Fin d) k)).toRingHom (b7 _).surjective
  exact ⟨cC _ hinj,
    bb _ _
      ((c5 _ _).2 hF) hgR (b8 hgR),
    hgd.1, hgd.2⟩

/-- Sharp dimensional dichotomy for graded right coherence of affine origin blow-up skew polynomial
algebras `blowupEndo k d` (`d >= 2`): for every `d >= 2`, `sigma_{bl, d}` is injective and non-flat
and `T_d = R[t; sigma_{bl, d}]` is a left stably regular coherent domain of exact left and right
global dimension `d + 1`, while `T_d` is graded right coherent if and only if `d = 2` (in which
case every pair of nonzero polynomials in `k[X_0, X_1]` enjoys asymptotic gcd-stabilization under
`blowupEndo k 2`, whereas for every `d >= 3` the intersection `X_1 T_d cap X_2 T_d` is not finitely
generated and `T_d` fails graded right coherence, right coherence, and regular coherence). -/
theorem blowup_graded_right_coherence_dichotomy (k : Type u) [Field k] : (∀ d : ℕ, 2 ≤ d →
      Function.Injective (blowupEndo k d) ∧ ¬ Module.Flat (MvPolynomial (Fin d) k)
          (EndoBimodule (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) ∧
      IsDomain (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) ∧
      IsLeftStablyRegularCoherentRing
        (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) ∧ ExactLeftGlobalDim
        (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) (d + 1) ∧
      ExactRightGlobalDim (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) (d + 1) ∧
      (IsGradedRightCoherentTensorRing (MvPolynomial (Fin d) k)
          (EndoBimodule (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) ↔ d = 2)) ∧
    (∀ a b : MvPolynomial (Fin 2) k, a ≠ 0 → b ≠ 0 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : MvPolynomial (Fin 2) k,
        IsGCD ((blowupEndo k 2).toRingHom^[n] a) ((blowupEndo k 2).toRingHom^[n] b) g →
        IsGCD ((blowupEndo k 2).toRingHom^[n + 1] a) ((blowupEndo k 2).toRingHom^[n + 1] b)
          (blowupEndo k 2 g)) ∧ (∀ (d : ℕ) (hd : 3 ≤ d), ¬ (principalRightIdeal
            (tensorRingIota0 (MvPolynomial (Fin d) k)
              (EndoBimodule (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom)
              (MvPolynomial.X ⟨1, Nat.lt_of_succ_lt hd⟩)) ⊓ principalRightIdeal
            (tensorRingIota0 (MvPolynomial (Fin d) k)
              (EndoBimodule (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom)
              (MvPolynomial.X ⟨2, hd⟩))).FG ∧
      ¬ IsRightCoherentRing (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom) ∧
      ¬ IsRegularCoherentRing (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom)) :=
  ⟨fun _ hd =>
      have h := du k hd
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
    fun _ _ ha hb => ufd_gcd_stabilization_of_right_coherent _ _
      (du k (le_refl 2)).1 (dE k) ha hb,
    fun _ hd => (du k (le_trans (Nat.le_succ 2) hd)).2.2.2.2.2.2.2 hd⟩

end Mathoverflow431591

end
