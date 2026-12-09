/-
Copyright (c) 2024 Antoine Chambert-Loir, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, María Inés de Frutos-Fernández
-/
import DividedPowers.DPAlgebra.Graded.Basic
import DividedPowers.DPAlgebra.Init
import Mathlib.RingTheory.Ideal.IsAugmentation

/-!
# The degree zero submodule of the universal divided power algebra

Let `R` be a ring and `M` be an `R`-module. We show that the degree zero submodule of the universal
divided power algebra of `M` is isomorphic to `R`.

## Main definitions

* `DividedPowerAlgebra.algebraMapInv`: the natural map from `DividedPowerAlgebra R M` to `R`.

* `DividedPowerAlgebra.ringEquivDegreeZero`: the restriction of `algebraMapInv R M` to
  `grade R M 0`, as a ring isomorphism from `grade R M 0` to `R`.

## Main results

* `DividedPowerAlgebra.isAugmentation_augIdeal` : `augIdeal R M` is an augmentation ideal of the
  `R`-algebra `DividedPowerAlgebra R M`.
-/


universe u v

noncomputable section

namespace DividedPowerAlgebra

open DirectSum Finset Function Ideal Ideal.Quotient MvPolynomial RingEquiv RingQuot

section CommSemiring

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

section GradeZero
/-- The natural map from `DividedPowerAlgebra R M` to `R`. -/
def algebraMapInv : DividedPowerAlgebra R M →ₐ[R] R :=
  lift (dividedPowersBot R) (0 : M →ₗ[R] R)
    (fun _ => by simp only [LinearMap.zero_apply, mem_bot])

theorem algebraMapInv_dp (n : ℕ) (m : M) :
    algebraMapInv R M (dp R n m) = if n = 0 then 1 else 0 := by
  classical
  rw [algebraMapInv, lift_apply_dp, dividedPowersBot_dpow_eq]
  aesop

theorem proj'_zero_comp_algebraMap (x : R) :
  ((proj' R M 0 ∘ algebraMap R (DividedPowerAlgebra R M)) x).val =
    (algebraMap R (DividedPowerAlgebra R M)) x := by
  simp [coe_proj'_apply]
  rfl -- defeq abuse?

theorem coe_proj'_zero_algebraMap_apply (x : R) :
    proj' R M 0 (algebraMap R (DividedPowerAlgebra R M) x) = 
      algebraMap R (DividedPowerAlgebra R M) x := by
  simp only [coe_proj'_apply, GradedAlgebra.proj_apply, decompose_algebraMap]
  rfl -- defeq abuse?

/-- `algebraMapInv R M` is a left inverse to `algebraMap R (DividedPowerAlgebra R M`. -/
theorem algebraMap_leftInverse :
    Function.LeftInverse (algebraMapInv R M) (algebraMap R (DividedPowerAlgebra R M)) := fun m => by
  simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

@[simp] theorem algebraMap_inj (x y : R) :
    (algebraMap R (DividedPowerAlgebra R M) x = algebraMap R (DividedPowerAlgebra R M) y) ↔ x = y :=
  (algebraMap_leftInverse R M).injective.eq_iff

@[simp] theorem algebraMap_eq_zero_iff (x : R) :
    algebraMap R (DividedPowerAlgebra R M) x = 0 ↔ x = 0 :=
  map_eq_zero_iff (algebraMap _ _) (algebraMap_leftInverse _ _).injective

@[simp] theorem algebraMap_eq_one_iff (x : R) :
    algebraMap R (DividedPowerAlgebra R M) x = 1 ↔ x = 1 :=
  map_eq_one_iff (algebraMap _ _) (algebraMap_leftInverse _ _).injective

theorem algebraMapInv_eq_zero_of_degree_pos {n : ℕ} (hn : 0 < n) (x : grade R M n) :
    (algebraMapInv R M) x = 0 := by
  rcases x with ⟨a, ha⟩
  simp only
  rw [← submodule_span_prod_dp_eq_grade] at ha
  · induction ha using Submodule.span_induction with
    | zero => simp
    | mem a ha => 
      simp only [Set.mem_range, PSigma.exists, exists_prop] at ha
      rcases ha with ⟨r, hr, ha⟩
      have hr' : ∃ i, i ∈ r.support := by
        rw [← nonempty_def]
        rw [Nat.pos_iff_ne_zero] at hn
        contrapose hn
        simp only [Finsupp.support_nonempty_iff, ne_eq, not_not] at hn
        simp [← hr, hn]
      rcases hr' with ⟨i, hi⟩
      rw [← ha, map_finsuppProd]
      apply Finset.prod_eq_zero hi
      simp only [Finsupp.mem_support_iff, ne_eq] at hi
      simp only [algebraMapInv_dp, if_neg hi]
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | smul r a _ ha => simp [map_smul, ha]

theorem algebraMap_right_inv_of_degree_zero (x : grade R M 0) :
    (algebraMap R (DividedPowerAlgebra R M)) ((algebraMapInv R M) x) = x := by
  rcases x with ⟨a, ha⟩
  simp only
  rw [← submodule_span_prod_dp_eq_grade] at ha
  · induction ha using Submodule.span_induction with
    | zero => simp
    | mem a ha => 
      simp only [Set.mem_range, PSigma.exists, exists_prop] at ha
      rcases ha with ⟨r, hr, ha⟩
      rw [Finsupp.degree_eq_zero_iff] at hr
      simp [← ha, hr]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, smul_eq_mul, map_mul, ha, Algebra.smul_def]
  
/-- The augmentation ideal in the `DividedPowerAlgebra R M`, that is, the kernel of the map
  `algebraMapInv R M`.  -/
def augIdeal : (Ideal (DividedPowerAlgebra R M) : Type (max u v)) :=
  RingHom.ker (algebraMapInv R M)

theorem mem_augIdeal_iff (f : DividedPowerAlgebra R M) :
    f ∈ augIdeal R M ↔ algebraMapInv R M f = 0 := by
  rw [augIdeal, RingHom.mem_ker]

instance [DecidableEq R] : DecidablePred (fun x ↦ x ∈ augIdeal R M) := by
    intro x
    simp only [mem_augIdeal_iff]
    infer_instance

/-- For `Nontrivial R`, `dp R n m` is contained in the augmentation ideal iff `0 < n`. -/
theorem dp_mem_augIdeal_iff [Nontrivial R] (n : ℕ) (m : M) :
    dp R n m ∈ augIdeal R M ↔ 0 < n := by
  simp [mem_augIdeal_iff, algebraMapInv_dp]

/-- `dp R n m` is contained in the augmentation ideal for `0 < n` -/
theorem dp_mem_augIdeal {n : ℕ} (hn : 0 < n) (m : M) :
    dp R n m ∈ augIdeal R M := by
  rw [mem_augIdeal_iff, algebraMapInv_dp]
  aesop

/-- The image of `embed` is contained in the augmentation ideal -/
theorem embed_mem_augIdeal (m : M) : embed R M m ∈ augIdeal R M := by
  simp [mem_augIdeal_iff, embed_def, algebraMapInv_dp]

/-- The restriction of `algebraMapInv R M` to `grade R M 0`, as a ring isomorphism from
  `grade R M 0` to `R`. -/
def ringEquivDegreeZero :
    RingEquiv (grade R M 0) R where
  toFun x      := algebraMapInv R M x.1
  invFun       := proj' R M 0 ∘ algebraMap R (DividedPowerAlgebra R M)
  left_inv _   := by
    simp [algebraMap_right_inv_of_degree_zero, ← Subtype.coe_inj, coe_proj'_apply]
  right_inv _   := by
    simp only
    rw [proj'_zero_comp_algebraMap, algebraMap_leftInverse]
  map_mul' x y := by rw [← _root_.map_mul, GradedAlgebra.GradeZero.coe_mul]
  map_add' x y := by rw [← _root_.map_add, Submodule.coe_add]

theorem algebraMapInv_eq_proj'_zero (x : DividedPowerAlgebra R M) :
    algebraMap R (DividedPowerAlgebra R M) (algebraMapInv R M x) = (proj' R M 0) x := by
  induction x using Decomposition.inductionOn (grade R M) with
  | zero => simp
  | @homogeneous i x => 
    rcases Nat.eq_zero_or_pos i with (hi | hi)
    · subst hi
      simp [algebraMap_right_inv_of_degree_zero, coe_proj'_apply]   
    · rw [algebraMapInv_eq_zero_of_degree_pos R M hi x, coe_proj'_apply, map_zero,
        GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ x.prop (Nat.ne_zero_of_lt hi)]
  | add a a' h h' => simp [map_add, h, h']

theorem mem_augIdeal_iff_proj'_zero_eq_zero (x : DividedPowerAlgebra R M) :
    x ∈ augIdeal R M ↔ proj' R M 0 x = 0 := by
  simp [mem_augIdeal_iff, ← Subtype.coe_inj, ← algebraMapInv_eq_proj'_zero]

theorem augIdeal_eq_span :
    augIdeal R M = span (Set.image2 (dp R) {n : ℕ | 0 < n} Set.univ) := by
  classical
  apply le_antisymm
  · intro a ha
    suffices ∀ i > 0, ∀ a ∈ grade R M i, a ∈ span (Set.image2 (dp R) {n | 0 < n} Set.univ) by
      rw [← sum_support_decompose (grade R M) a]
      apply Submodule.sum_mem
      intro i hi
      generalize DirectSum.decompose (grade R M) a i = x
      simp only [DFinsupp.mem_support_toFun, ne_eq] at hi
      rcases Nat.eq_zero_or_pos i with (rfl | hi)
      · rw [mem_augIdeal_iff_proj'_zero_eq_zero, ← Subtype.coe_inj, coe_proj'_apply,
        GradedAlgebra.proj_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_eq_zero] at ha
        contradiction
      · apply this i hi
        exact Submodule.coe_mem x
    intro i hi x hx
    rw [← submodule_span_prod_dp_eq_grade] at hx
    rw [← Submodule.restrictScalars_mem R]
    suffices Submodule.span R (Set.range fun 
      (x : (x : M →₀ ℕ) ×' Finsupp.degree x = i) ↦ x.fst.prod fun i k ↦ dp R k i) ≤ Submodule.restrictScalars R (span (Set.image2 (dp R) {n | 0 < n} Set.univ)) by
      exact this hx
    rw [Submodule.span_le]
    intro b hb
    simp only [Submodule.coe_restrictScalars, SetLike.mem_coe]
    simp only [Set.mem_range, PSigma.exists, exists_prop] at hb
    rcases hb with ⟨k, hk, hb⟩
    have : ∃ m, m ∈ k.support := by 
      rw [← nonempty_def, Finsupp.support_nonempty_iff]
      aesop
    rcases this with ⟨m, hmn⟩
    rw [← Finsupp.mul_prod_erase _ m _ hmn] at hb
    rw [← hb]
    apply Ideal.mul_mem_right
    simp only [Set.image2]
    apply Ideal.span_mono (s := {dp R (k m) m})
    · simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, Set.singleton_subset_iff]
      rw [Finsupp.mem_support_iff] at hmn
      refine ⟨k m, Nat.zero_lt_of_ne_zero hmn, by simp⟩
    · exact Submodule.mem_span_singleton_self (dp R (k m) m)
  · rw [span_le]
    intro f
    simp only [Set.mem_image2, Set.mem_setOf_eq, Set.mem_univ, true_and, SetLike.mem_coe,
      forall_exists_index, and_imp]
    intro n hn m hf
    rw [← hf, mem_augIdeal_iff, algebraMapInv, lift_apply_dp]
    simp_rw [LinearMap.zero_apply]
    rw [DividedPowers.dpow_eval_zero _ (ne_of_gt hn)]

theorem lift_augIdeal_le 
    {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : DividedPowers I) (φ : M →ₗ[R] A) (hφ : ∀ m, φ m ∈ I) :
    Ideal.map (lift hI φ hφ) (augIdeal R M) ≤ I := by
  rw [augIdeal_eq_span, Ideal.map_span, Ideal.span_le]
  rintro y ⟨x, ⟨n, hn, m, _, rfl⟩, rfl⟩
  simp only [lift_apply_dp]
  refine hI.dpow_mem (ne_of_gt hn) (hφ m)

theorem lift_mem_of_mem_augIdeal
    {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : DividedPowers I) (φ : M →ₗ[R] A) (hφ : ∀ m, φ m ∈ I) (x : DividedPowerAlgebra R M)
    (hx : x ∈ augIdeal R M) : lift hI φ hφ x ∈ I :=
  (lift_augIdeal_le R M hI φ hφ) (mem_map_of_mem _ hx)

end GradeZero

/-- The natural ring homomorphism `RingHom (DividedPowerAlgebra R M) →+* R` obtained as the
  composition `(ringEquivDegreeZero R M).toFun ∘ proj' R M 0`. -/
def proj0RingHom : RingHom (DividedPowerAlgebra R M) R where
  toFun := (ringEquivDegreeZero R M).toFun ∘ proj' R M 0
  map_one' := by
    simp only [toEquiv_eq_coe, Equiv.toFun_as_coe, coe_toEquiv, comp_apply, proj'_zero_one R M]
    exact (ringEquivDegreeZero R M).map_one
  map_mul' x y := by
    simp only [toEquiv_eq_coe, Equiv.toFun_as_coe, coe_toEquiv, comp_apply]
    rw [← _root_.map_mul, proj'_zero_mul]
  map_zero' := by
    simp only [toEquiv_eq_coe, Equiv.toFun_as_coe, coe_toEquiv, comp_apply, map_zero]
  map_add' := by
    simp only [toEquiv_eq_coe, Equiv.toFun_as_coe, coe_toEquiv, comp_apply, map_add, forall_const]

/-- The degree 0 part of `DividedPowerAlgebra R M` as an `R`-subalgebra. -/
def gradeZeroSubalgebra : Subalgebra R (DividedPowerAlgebra R M) where
  carrier         := grade R M 0
  add_mem'        := add_mem
  mul_mem' ha hb  := mul_mem R M ha hb
  algebraMap_mem' := SetLike.algebraMap_mem_graded (grade R M)

theorem gradeZeroSubalgebra_toSubmodule :
    Subalgebra.toSubmodule (gradeZeroSubalgebra R M) = grade R M 0 := rfl

/-- `gradeZeroSubalgebra R M` is the smallest `R`-subalgebra of `DividedPowerAlgebra R M`, i.e.,
  the image of `algebraMap R DividedPowerAlgebra R M`. -/
theorem gradeZeroSubalgebra_eq_bot : gradeZeroSubalgebra R M = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Algebra.mem_bot]
  convert Set.mem_range_self ((algebraMapInv R M) p)
  exact (algebraMap_right_inv_of_degree_zero R M ⟨p, hp⟩).symm

section IsScalarTower

variable (S : Type*) [CommSemiring S] [Algebra R S] {N : Type*} [AddCommGroup N] [Module R N]
  [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N)
  [Algebra R (DividedPowerAlgebra S N)] [IsScalarTower R S (DividedPowerAlgebra S N)]

theorem LinearMap.augIdeal_map_lift_le :
    (augIdeal R M).map (LinearMap.lift S f) ≤ augIdeal S N := by
  simp only [augIdeal_eq_span, Ideal.map_span, Ideal.span_le]
  rintro y ⟨x, ⟨n, hn, m, _, rfl⟩, rfl⟩
  simp only [LinearMap.lift_apply_dp]
  apply Ideal.subset_span
  exact ⟨ n, hn, f m, Set.mem_univ _, rfl⟩

end IsScalarTower

end CommSemiring

section CommRing

variable (R : Type u) (M : Type v) [CommRing R] [AddCommMonoid M] [Module R M]

section GradeZero

/-- The lift of the algebra morphism `algebraMapInv R M` to the quotient by the augmentation
  ideal. -/
def kerLiftAlg_algebraMapInv :
    (DividedPowerAlgebra R M ⧸ augIdeal R M) →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (algebraMapInv R M) (fun a ↦ by simp only [mem_augIdeal_iff, imp_self])

lemma kerLiftAlg_leftInverse :
    Function.LeftInverse (kerLiftAlg_algebraMapInv R M) (algebraMap R _) :=
  AlgHom.commutes (kerLiftAlg (algebraMapInv R M))

lemma kerLiftAlg_rightInverse :
    Function.RightInverse (kerLiftAlg_algebraMapInv R M) (algebraMap R _) :=
  Function.rightInverse_of_injective_of_leftInverse
    (RingHom.kerLift_injective _) (kerLiftAlg_leftInverse _ _)

section
variable {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)


-- A better proof should be possible
variable {R M f} in
theorem LinearMap.lift_mem_augIdeal_iff {x : DividedPowerAlgebra R M} :
    LinearMap.lift R f x ∈ augIdeal R N ↔ x ∈ augIdeal R M := by
  constructor
  · intro hx
    rw [mem_augIdeal_iff]
    set r := algebraMapInv R M x
    set y := x - algebraMap R _ r
    have hy : y ∈ augIdeal R M := by
      simp [y, mem_augIdeal_iff, r]
    have hx' : x = y + algebraMap R _ r := by simp [y]
    simp only [hx', map_add, AlgHom.commutes] at hx
    suffices LinearMap.lift R f y ∈ augIdeal R N by
      rw [mem_augIdeal_iff] at this
      rw [mem_augIdeal_iff, map_add, this, zero_add] at hx
      simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using hx
    exact LinearMap.augIdeal_map_lift_le R M R f (Ideal.mem_map_of_mem _ hy)
  · intro hx
    exact LinearMap.augIdeal_map_lift_le R M R f (Ideal.mem_map_of_mem _ hx)

theorem LinearMap.augIdeal_map_lift
    (hf : Function.Surjective f) :
    (augIdeal R M).map (LinearMap.lift R f) = augIdeal R N := by
  apply le_antisymm
  · exact LinearMap.augIdeal_map_lift_le R M R f
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.lift_surjective hf x
    apply Ideal.mem_map_of_mem
    rwa [LinearMap.lift_mem_augIdeal_iff] at hx

end

-- A better proof should be possible that avoids `sub`
/-- `augIdeal R M` is an augmentation ideal of the `R`-algebra `DividedPowerAlgebra R M`. -/
theorem isAugmentation_augIdeal : Ideal.IsAugmentation R (augIdeal R M) := by
  apply IsCompl.mk
  · simp_rw [Submodule.disjoint_def, Submodule.mem_one]
    rintro x ⟨r, rfl⟩
    simp [mem_augIdeal_iff]
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    simp only [Submodule.mem_sup, Submodule.mem_one, Submodule.restrictScalars_mem]
    exact ⟨algebraMap R _ (algebraMapInv R M p), Set.mem_range_self ((algebraMapInv R M) p), _,
      by simp [mem_augIdeal_iff], add_sub_cancel _ p⟩

-- A better proof should be possible…
/-- `augIdeal R M` is an augmentation ideal of the `gradeZeroSubalgebra R M`-algebra
  `DividedPowerAlgebra R M`. -/
theorem isAugmentation_augIdeal' :
    Ideal.IsAugmentation (gradeZeroSubalgebra R M) (augIdeal R M) := by
  apply IsCompl.mk
  · rw [Submodule.disjoint_def]
    intro x
    simp only [Submodule.mem_one, Subalgebra.algebraMap_apply, Subtype.exists, Algebra.mem_bot,
      gradeZeroSubalgebra_eq_bot, Set.mem_range, exists_prop, Submodule.restrictScalars_mem]
    rintro ⟨x, ⟨y, rfl⟩, rfl⟩ hy
    simpa [mem_augIdeal_iff] using hy
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    simp only [Submodule.mem_sup, Submodule.mem_one, Submodule.restrictScalars_mem, Subtype.exists]
    exact ⟨ algebraMap R _ (algebraMapInv R M p),
      ⟨⟨algebraMap R _ (algebraMapInv R M p), SetLike.algebraMap_mem_graded _ _, rfl⟩,
        ⟨p - algebraMap R _ (algebraMapInv R M p), by simp [mem_augIdeal_iff], add_sub_cancel _ _⟩⟩⟩

end GradeZero
