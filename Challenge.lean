module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow431591

universe u

noncomputable abbrev PolyExt (S : Type u) [Semiring S] (J : Type u) : Type u :=
  AddMonoidAlgebra S (J →₀ ℕ)

def IsLeftCoherentRing (S : Type u) [Ring S] : Prop :=
  ∀ I : Ideal S, I.FG → Module.FinitePresentation S I

def IsRightCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftCoherentRing Sᵐᵒᵖ

def IsCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftCoherentRing S ∧ IsRightCoherentRing S

def IsLeftStablyCoherentRing (S : Type u) [Ring S] : Prop :=
  ∀ J : Type u, IsLeftCoherentRing (PolyExt S J)

def IsRightStablyCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyCoherentRing Sᵐᵒᵖ

def IsStablyCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyCoherentRing S ∧ IsRightStablyCoherentRing S

inductive HasFGLeftProjRes (S : Type u) [Ring S] :
    ∀ (_ : ℕ) (M : Type u) [AddCommGroup M] [Module S M], Prop
  | zero (M : Type u) [AddCommGroup M] [Module S M] :
      Module.Finite S M → Module.Projective S M → HasFGLeftProjRes S 0 M
  | succ {n : ℕ} (M : Type u) [AddCommGroup M] [Module S M]
      (P : Type u) [AddCommGroup P] [Module S P] (K : Type u) [AddCommGroup K] [Module S K]
      (i : K →ₗ[S] P) (p : P →ₗ[S] M) : Module.Finite S P → Module.Projective S P →
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      HasFGLeftProjRes S n K → HasFGLeftProjRes S (n + 1) M

def IsLeftRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftCoherentRing S ∧
    ∀ (M : Type u) [AddCommGroup M] [Module S M],
      Module.FinitePresentation S M → ∃ n : ℕ, HasFGLeftProjRes S n M

def IsRightRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftRegularCoherentRing Sᵐᵒᵖ

def IsRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftRegularCoherentRing S ∧ IsRightRegularCoherentRing S

def IsLeftStablyRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyCoherentRing S ∧
    ∀ n : ℕ, IsLeftRegularCoherentRing (PolyExt S (ULift.{u} (Fin n)))

def IsRightStablyRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyRegularCoherentRing Sᵐᵒᵖ

def IsStablyRegularCoherentRing (S : Type u) [Ring S] : Prop :=
  IsLeftStablyRegularCoherentRing S ∧ IsRightStablyRegularCoherentRing S

inductive LeftProjDimLE (S : Type u) [Ring S] :
    ∀ (_ : ℕ) (M : Type u) [AddCommGroup M] [Module S M], Prop
  | zero (M : Type u) [AddCommGroup M] [Module S M] :
      Module.Projective S M → LeftProjDimLE S 0 M
  | succ {n : ℕ} (M : Type u) [AddCommGroup M] [Module S M]
      (P : Type u) [AddCommGroup P] [Module S P] (K : Type u) [AddCommGroup K] [Module S K]
      (i : K →ₗ[S] P) (p : P →ₗ[S] M) : Module.Projective S P →
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      LeftProjDimLE S n K → LeftProjDimLE S (n + 1) M

def LeftGlobalDimLE (S : Type u) [Ring S] (g : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module S M], LeftProjDimLE S g M

def RightGlobalDimLE (S : Type u) [Ring S] (g : ℕ) : Prop :=
  LeftGlobalDimLE Sᵐᵒᵖ g

def ExactLeftGlobalDim (S : Type u) [Ring S] (g : ℕ) : Prop :=
  LeftGlobalDimLE S g ∧ ∀ h : ℕ, h < g → ¬ LeftGlobalDimLE S h

def ExactRightGlobalDim (S : Type u) [Ring S] (g : ℕ) : Prop :=
  ExactLeftGlobalDim Sᵐᵒᵖ g

def principalRightIdeal {S : Type u} [Ring S] (a : S) : Ideal Sᵐᵒᵖ :=
  Ideal.span {MulOpposite.op a}

def rightAnnihilatorIdeal {S : Type u} [Ring S] (a : S) : Ideal Sᵐᵒᵖ where
  carrier := {x : Sᵐᵒᵖ | a * MulOpposite.unop x = 0}
  add_mem' {x y} hx hy :=
    (mul_add a (MulOpposite.unop x) (MulOpposite.unop y)).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))
  zero_mem' := mul_zero a
  smul_mem' c {x} hx :=
    (mul_assoc a (MulOpposite.unop x) (MulOpposite.unop c)).symm.trans
      ((congrArg (· * MulOpposite.unop c) hx).trans (zero_mul (MulOpposite.unop c)))

def bimodTensorKer (R : Type u) [Ring R] (N : Type u) [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (M : Type u) [AddCommGroup M] [Module R M] : AddSubgroup (FreeAbelianGroup (N × M)) :=
  AddSubgroup.closure
    ({z | ∃ n₁ n₂ m, z = FreeAbelianGroup.of (n₁ + n₂, m) -
        FreeAbelianGroup.of (n₁, m) - FreeAbelianGroup.of (n₂, m)} ∪
     {z | ∃ n m₁ m₂, z = FreeAbelianGroup.of (n, m₁ + m₂) -
        FreeAbelianGroup.of (n, m₁) - FreeAbelianGroup.of (n, m₂)} ∪
     {z | ∃ (r : R) (n : N) (m : M),
        z = FreeAbelianGroup.of (MulOpposite.op r • n, m) - FreeAbelianGroup.of (n, r • m)})

abbrev BimodTensor (R : Type u) [Ring R] (N : Type u) [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  FreeAbelianGroup (N × M) ⧸ bimodTensorKer R N M

def bimodTmul (R : Type u) [Ring R] {N : Type u} [AddCommGroup N] [Module Rᵐᵒᵖ N]
    {M : Type u} [AddCommGroup M] [Module R M] (n : N) (m : M) : BimodTensor R N M :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (n, m))

def IsLeftFlatMod (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module Rᵐᵒᵖ N₁] [AddCommGroup N₂] [Module Rᵐᵒᵖ N₂]
    (f : N₁ →ₗ[Rᵐᵒᵖ] N₂), Function.Injective f →
    ∀ (k : ℕ) (n : Fin k → N₁) (m : Fin k → M),
      (∑ i : Fin k, bimodTmul R (f (n i)) (m i)) = 0 →
      (∑ i : Fin k, bimodTmul R (n i) (m i)) = 0

def IsCentralBimodule (k R : Type u) [CommSemiring k] [Ring R] [Algebra k R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (c : k) (m : M), algebraMap k R c • m = MulOpposite.op (algebraMap k R c) • m

def IsGCD {R : Type u} [CommMonoidWithZero R] (a b g : R) : Prop :=
  g ∣ a ∧ g ∣ b ∧ ∀ c : R, c ∣ a → c ∣ b → c ∣ g

def IsIndecomposableBimodule (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Prop :=
  Nontrivial M ∧
    ∀ e : M →+ M,
      (∀ (r : R) (m : M), e (r • m) = r • e m) →
      (∀ (r : R) (m : M), e (MulOpposite.op r • m) = MulOpposite.op r • e m) →
      (∀ m : M, e (e m) = e m) →
      (∀ m : M, e m = 0) ∨ (∀ m : M, e m = m)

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

abbrev TensorRing (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Type u :=
  RingQuot (TensorRingRel R M)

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

def tensorRingIota1 (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : M →+ TensorRing R M where
  toFun m := RingQuot.mkRingHom (TensorRingRel R M) (FreeAlgebra.ι ℤ (Sum.inr m))
  map_zero' :=
    (RingQuot.mkRingHom_rel TensorRingRel.modZero).trans
      (RingQuot.mkRingHom (TensorRingRel R M)).map_zero
  map_add' m n :=
    (RingQuot.mkRingHom_rel (TensorRingRel.modAdd m n)).trans
      ((RingQuot.mkRingHom (TensorRingRel R M)).map_add _ _)

def IsTensorRingOf (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    (T : Type u) [Ring T] : Prop :=
  ∃ (ι₀ : R →+* T) (ι₁ : M →+ T),
    (∀ (r : R) (m : M), ι₁ (r • m) = ι₀ r * ι₁ m) ∧
    (∀ (r : R) (m : M), ι₁ (MulOpposite.op r • m) = ι₁ m * ι₀ r) ∧
    ∀ (S : Type u) [Ring S] (f₀ : R →+* S) (f₁ : M →+ S),
      (∀ (r : R) (m : M), f₁ (r • m) = f₀ r * f₁ m) →
      (∀ (r : R) (m : M), f₁ (MulOpposite.op r • m) = f₁ m * f₀ r) →
      ∃! F : T →+* S, F.comp ι₀ = f₀ ∧ F.toAddMonoidHom.comp ι₁ = f₁

def tensorRingHomog (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : ℕ → AddSubgroup (TensorRing R M)
  | 0 => (tensorRingIota0 R M).range.toAddSubgroup
  | n + 1 =>
      AddSubgroup.closure {z | ∃ m : M, ∃ w ∈ tensorRingHomog R M n, z = tensorRingIota1 R M m * w}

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

def IsGradedRightCoherentTensorRing (R : Type u) [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (q : ℕ) (d : Fin q → ℕ) (f : Fin q → TensorRing R M),
    (∀ j : Fin q, f j ∈ tensorRingHomog R M (d j)) →
    (rightSyzygySubmodule f).FG

structure EndoBimodule (R : Type u) [Ring R] (σ : R →+* R) : Type u where
  val : R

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

instance instSMulCommEndoBimodule (R : Type u) [Ring R] (σ : R →+* R) :
    SMulCommClass R Rᵐᵒᵖ (EndoBimodule R σ) where
  smul_comm r s a := congrArg EndoBimodule.mk (mul_assoc (σ r) a.val (MulOpposite.unop s)).symm

abbrev SkewPoly (R : Type u) [Ring R] (σ : R →+* R) : Type u :=
  TensorRing R (EndoBimodule R σ)

noncomputable def monomialEndo (k : Type u) [CommRing k] {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval fun j : Fin d =>
    ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ A i j

noncomputable def surfaceEndo (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  monomialEndo k (Matrix.of ![![2, 1], ![0, 1]])

noncomputable def upperTriEndo (k : Type u) [CommRing k] (a b c : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  monomialEndo k (Matrix.of ![![a, b], ![0, c]])

noncomputable def symToricEndo (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  monomialEndo k (Matrix.of ![![2, 1], ![1, 2]])

noncomputable def blowupEndo (k : Type u) [CommRing k] (d : ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  monomialEndo k fun i j : Fin d =>
    if i.val = 0 then 1 else if i = j then 1 else 0

noncomputable def coordProjEndo (k : Type u) [CommRing k] (d r : ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval fun j : Fin d =>
    if j.val < r then MvPolynomial.X j else 0

noncomputable def polyPowEndo (k : Type u) [CommRing k] (e : ℕ) :
    Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval ((Polynomial.X : Polynomial k) ^ e)

noncomputable abbrev InfRatField (p : ℕ) [Fact (Nat.Prime p)] : Type :=
  FractionRing (MvPolynomial ℕ (ZMod p))

noncomputable abbrev UniRatField (p : ℕ) [Fact (Nat.Prime p)] : Type :=
  FractionRing (Polynomial (ZMod p))

noncomputable def infRatPolyFrobEndo (p : ℕ) [Fact (Nat.Prime p)] :
    Polynomial (InfRatField p) →+* Polynomial (InfRatField p) :=
  @frobenius (Polynomial (InfRatField p)) _ p
    (@ExpChar.prime _ _ p Fact.out (charP_of_injective_algebraMap' (ZMod p) p))

noncomputable def frobAugEndo (p : ℕ) [Fact (Nat.Prime p)] :
    Polynomial (UniRatField p) →+* Polynomial (UniRatField p) :=
  Polynomial.C.comp ((@frobenius (UniRatField p) _ p
    (@ExpChar.prime _ _ p Fact.out (charP_of_injective_algebraMap' (ZMod p) p))).comp
    (Polynomial.evalRingHom 0))

structure CurveRankTwoBimodule (k : Type u) [CommRing k] : Type u where
  fst : Polynomial k
  snd : Polynomial k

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

theorem coherent_and_regular_coherent_foundations (S : Type u) [Ring S] : (IsRightCoherentRing S ↔
      (∀ a : S, (rightAnnihilatorIdeal a).FG) ∧ (∀ I J : Ideal Sᵐᵒᵖ, I.FG → J.FG → (I ⊓ J).FG)) ∧
    (IsRightCoherentRing S ↔ ∀ (q : ℕ) (f : Fin q → S), (rightSyzygySubmodule f).FG) ∧
    (IsLeftCoherentRing S → ∀ (M : Type u) [AddCommGroup M] [Module S M],
        Module.FinitePresentation S M →
        ∀ N : Submodule S M, N.FG → Module.FinitePresentation S N) ∧
    (IsNoetherianRing S → IsLeftCoherentRing S) ∧
    (∀ g : ℕ, IsLeftCoherentRing S → LeftGlobalDimLE S g → IsLeftRegularCoherentRing S) ∧
    (∀ g₁ g₂ : ℕ, IsCoherentRing S → LeftGlobalDimLE S g₁ → RightGlobalDimLE S g₂ →
      IsRegularCoherentRing S) := by sorry

theorem tensorRing_universal_and_invariance (R M : Type u) [Ring R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    IsTensorRingOf R M (TensorRing R M) ∧ Function.Injective (tensorRingIota0 R M) ∧
    (∀ (T : Type u) [Ring T], IsTensorRingOf R M T → Nonempty (TensorRing R M ≃+* T)) ∧
    (IsRightCoherentRing (TensorRing R M) → IsGradedRightCoherentTensorRing R M) ∧
    (∀ (S₁ S₂ : Type u) [Ring S₁] [Ring S₂], (S₁ ≃+* S₂) →
      (IsCoherentRing S₁ ↔ IsCoherentRing S₂) ∧
      (IsStablyCoherentRing S₁ ↔ IsStablyCoherentRing S₂) ∧
      (IsRegularCoherentRing S₁ ↔ IsRegularCoherentRing S₂) ∧
      (IsStablyRegularCoherentRing S₁ ↔ IsStablyRegularCoherentRing S₂)) := by sorry

theorem tensorRing_left_stably_coherent (R M : Type u) [Ring R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Module.Projective Rᵐᵒᵖ M] :
    IsLeftCoherentRing (TensorRing R M) ∧ IsLeftStablyCoherentRing (TensorRing R M) := by sorry

theorem tensorRing_globalDim_and_left_stably_regular_coherent (R M : Type u) [Ring R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Module.Projective Rᵐᵒᵖ M] :
    (∀ g : ℕ, LeftGlobalDimLE R g → LeftGlobalDimLE (TensorRing R M) (g + 1)) ∧
    (∀ g : ℕ, RightGlobalDimLE R g → RightGlobalDimLE (TensorRing R M) (g + 1)) ∧
    (∀ g n : ℕ, LeftGlobalDimLE R g →
      LeftGlobalDimLE (PolyExt (TensorRing R M) (ULift.{u} (Fin n))) (g + 1 + n)) ∧
    (IsNoetherianRing R → ∀ g : ℕ, LeftGlobalDimLE R g →
      IsLeftRegularCoherentRing (TensorRing R M) ∧
      IsLeftStablyRegularCoherentRing (TensorRing R M)) := by sorry

theorem tensorRing_two_sided_projective_regular_coherent (R M : Type u) [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [Module.Projective R M] [Module.Projective Rᵐᵒᵖ M] : IsCoherentRing (TensorRing R M) ∧
    IsStablyCoherentRing (TensorRing R M) ∧
    (∀ g₁ g₂ : ℕ, LeftGlobalDimLE R g₁ → RightGlobalDimLE R g₂ →
      IsRegularCoherentRing (TensorRing R M) ∧ IsStablyRegularCoherentRing (TensorRing R M) ∧
      LeftGlobalDimLE (TensorRing R M) (g₁ + 1) ∧
      RightGlobalDimLE (TensorRing R M) (g₂ + 1)) := by sorry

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
        RightGlobalDimLE (TensorRing R M) (g + 1)) := by sorry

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
      ¬ IsNoetherianRing (SkewPoly (Polynomial (InfRatField p)) (infRatPolyFrobEndo p))ᵐᵒᵖ) := by
  sorry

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
  sorry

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
      ¬ IsRegularCoherentRing (SkewPoly (MvPolynomial (Fin 2) k) (symToricEndo k).toRingHom)) := by
  sorry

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
    ¬ IsRegularCoherentRing (TensorRing (Polynomial k) (CurveRankTwoBimodule k)) := by sorry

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
      ExactRightGlobalDim (SkewPoly (Polynomial (UniRatField p)) (frobAugEndo p)) 2) := by sorry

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
        (SkewPoly (MvPolynomial (Fin d) k) (coordProjEndo k d r).toRingHom) (d + 1)) := by sorry

theorem dedekind_rank_one_unconditional_regular_coherent (R : Type u) [CommRing R]
    [IsDedekindDomain R] (σ : R →+* R) : LeftGlobalDimLE R 1 ∧
    IsRegularCoherentRing (SkewPoly R σ) ∧ IsStablyRegularCoherentRing (SkewPoly R σ) ∧
    LeftGlobalDimLE (SkewPoly R σ) 2 ∧ RightGlobalDimLE (SkewPoly R σ) 2 ∧
    (Module.Flat R (EndoBimodule R σ) ↔ Function.Injective σ ∨ IsField R) := by sorry

theorem ufd_gcd_stabilization_of_right_coherent (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (σ : R →+* R) (hσ : Function.Injective σ)
    (hG : IsGradedRightCoherentTensorRing R (EndoBimodule R σ))
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : R,
      IsGCD (σ^[n] a) (σ^[n] b) g → IsGCD (σ^[n + 1] a) (σ^[n + 1] b) (σ g) := by sorry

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
        (SkewPoly (MvPolynomial (Fin d) k) (monomialEndo k A).toRingHom) (d + 1)) := by sorry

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
      ¬ IsRegularCoherentRing (SkewPoly (MvPolynomial (Fin d) k) (blowupEndo k d).toRingHom)) := by
  sorry

end Mathoverflow431591

end
