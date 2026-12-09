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

/- Will be deleted  -/
theorem algebraMapInv_mk (f : MvPolynomial (ℕ × M) R) :
    algebraMapInv R M (mkAlgHom R (Rel R M) f) = aeval (fun nm : ℕ × M => ite (0 < nm.1) (0 : R) 1) f := by
  rw [← AlgHom.comp_apply]
  apply AlgHom.congr_fun
  ext ⟨n, m⟩
  simp only [algebraMapInv, AlgHom.comp_apply, aeval_X]
  by_cases hn : 0 < n
  · rw [if_pos hn, lift_apply]
    simp only [LinearMap.zero_apply, aeval_X]
    rw [DividedPowers.dpow_eval_zero _ (ne_of_gt hn)]
  · rw [if_neg hn, lift_apply]
    rw [not_lt, le_zero_iff] at hn
    simp [hn, DividedPowers.dpow_zero _ (mem_bot.mpr rfl)]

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
  
  /- now useless !
theorem algebraMap_right_inv_of_degree_zero' (x : grade R M 0) :
    (algebraMap R (DividedPowerAlgebra R M)) ((algebraMapInv R M) x) = x := by
  classical
  obtain ⟨p, hp0, hpx⟩ := (mem_grade_iff' _).mp x.2
  suffices ∃ (a : R), p.val = C a by
    obtain ⟨a, ha⟩ := this
    simp only [← hpx, ha, mkAlgHom_C, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  use constantCoeff p.val
  ext exp
  simp only [coeff_C]
  split_ifs with hexp
  . rw [← hexp, constantCoeff_eq]
  . simp only [IsWeightedHomogeneous] at hp0
    by_contra h
    rw [eq_comm, ← Finsupp.support_eq_empty] at hexp
    obtain  ⟨nm, hnm⟩ := nonempty_of_ne_empty hexp
    specialize hp0 h
    simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_eq_zero_iff] at hp0
    specialize hp0 nm hnm
    simp only [smul_eq_mul, mul_eq_zero] at hp0
    rcases hp0 with hnm0 | hnm0
    . simp only [Finsupp.mem_support_iff] at hnm
      exact hnm hnm0
    . apply lt_irrefl 0
      nth_rewrite 2 [← hnm0]
      apply MvPolynomial.mem_supported.mp p.prop
      simp only [mem_coe, mem_vars_iff_mem_support, Finsupp.mem_support_iff, ne_eq, mem_support_iff]
      simp only [Finsupp.mem_support_iff] at hnm
      exact ⟨exp, h, hnm⟩
-/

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

theorem right_inv' (x : R) :
    (algebraMapInv R M) ((proj' R M 0 ∘ algebraMap R (DividedPowerAlgebra R M)) x).val = x := by
  rw [proj'_zero_comp_algebraMap, algebraMap_leftInverse]

theorem left_inv' (x : grade R M 0) :
    (proj' R M 0 ∘ algebraMap R (DividedPowerAlgebra R M)) ((algebraMapInv R M) x.val) = x := by
  simp [comp_apply, algebraMap_right_inv_of_degree_zero, ← Subtype.coe_inj, coe_proj'_apply]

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

/- doesn't work for the moment
theorem augIdeal_eq_span_for_monoid :
    -- (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    augIdeal R M = span (Set.image2 (dp R) {n : ℕ | 0 < n} Set.univ) := by
  classical
  have H : span (Set.image2 (dp R) {n | 0 < n} Set.univ) ≤ augIdeal R M := by
    rw [span_le]
    intro f
    simp only [Set.mem_image2, Set.mem_setOf_eq, Set.mem_univ, true_and, SetLike.mem_coe,
      forall_exists_index, and_imp]
    intro n hn m hf
    rw [← hf, mem_augIdeal_iff, algebraMapInv, lift_apply_dp]
    simp_rw [LinearMap.zero_apply]
    rw [DividedPowers.dpow_eval_zero _ (ne_of_gt hn)]
  apply le_antisymm _ H
  intro a ha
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
    · rcases x with ⟨x, hx⟩
      rw [← submodule_span_prod_dp_eq_grade] at hx
      simp only
      induction hx using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => 
          simp only [map_add, Submodule.coe_add, add_sub_add_comm]
          exact Ideal.add_mem _ hx hy
      | smul r x _ hx => 
          rw [map_smul, Submodule.coe_smul, ← smul_sub, Algebra.smul_def]
          exact mul_mem_left _ _ hx
      | mem x hx => 
        simp only [Set.mem_range] at hx
        rcases hx with ⟨n, hx⟩
        by_cases hn0 : n = 0
        · rw [hn0, Finsupp.prod_zero_index, eq_comm] at hx
          have := proj'_zero_comp_algebraMap R M 1
          simp only [comp_apply, map_one] at this
          simp [hx, this]
        · have : ∃ i, i ∈ n.support := by 
            rwa [← nonempty_def, Finsupp.support_nonempty_iff]
          rcases this with ⟨i, hin⟩
          rw [← Finsupp.mul_prod_erase _ i _ hin, mul_comm] at hx
          have this : (proj' R M 0 x : DividedPowerAlgebra R M) = 0 := by
            rw [← algebraMapInv_eq_proj'_zero, ← hx, map_mul, map_mul]
            convert mul_zero _
            simp only [Finsupp.mem_support_iff, ne_eq] at hin
            rw [algebraMapInv_dp, if_neg hin, map_zero]
          rw [this, sub_zero, ← hx]
          apply Ideal.mul_mem_left
          simp only [Set.image2]
          apply Ideal.span_mono (s := {dp R (n i) i})
          · simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, Set.singleton_subset_iff]
            rw [Finsupp.mem_support_iff] at hin
            refine ⟨n i, Nat.zero_lt_of_ne_zero hin, by simp⟩
          · exact Submodule.mem_span_singleton_self (dp R (n i) i)
          sorry
       
    

    specialize this a
    rw [mem_augIdeal_iff_proj'_zero_eq_zero] at ha
    simpa only [ha, ZeroMemClass.coe_zero, sub_zero] using this
  intro a
  have H : a ∈ (⊤ : Submodule R _) := Submodule.mem_top
  rw [← submodule_span_prod_dp_eq_top] at H
-/

-- For AddCommGroup, this works!
theorem augIdeal_eq_span 
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    augIdeal R M = span (Set.image2 (dp R) {n : ℕ | 0 < n} Set.univ) := by
  classical
  apply le_antisymm
  · intro a ha
    suffices ∀ a, a - proj' R M 0 a ∈ span (Set.image2 (dp R) {n | 0 < n} Set.univ) by
      specialize this a
      rw [mem_augIdeal_iff_proj'_zero_eq_zero] at ha
      simpa only [ha, ZeroMemClass.coe_zero, sub_zero] using this
    intro a
    have H : a ∈ (⊤ : Submodule R _) := Submodule.mem_top
    rw [← submodule_span_prod_dp_eq_top] at H
    induction H using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => 
        simp only [map_add, Submodule.coe_add, add_sub_add_comm]
        exact Ideal.add_mem _ hx hy
    | smul r x _ hx => 
        rw [map_smul, Submodule.coe_smul, ← smul_sub, Algebra.smul_def]
        exact mul_mem_left _ _ hx
    | mem x hx => 
      simp only [Set.mem_range] at hx
      rcases hx with ⟨n, hx⟩
      by_cases hn0 : n = 0
      · rw [hn0, Finsupp.prod_zero_index, eq_comm] at hx
        have := proj'_zero_comp_algebraMap R M 1
        simp only [comp_apply, map_one] at this
        simp [hx, this]
      · have : ∃ i, i ∈ n.support := by 
          rwa [← nonempty_def, Finsupp.support_nonempty_iff]
        rcases this with ⟨i, hin⟩
        rw [← Finsupp.mul_prod_erase _ i _ hin, mul_comm] at hx
        have this : (proj' R M 0 x : DividedPowerAlgebra R M) = 0 := by
          rw [← algebraMapInv_eq_proj'_zero, ← hx, map_mul, map_mul]
          convert mul_zero _
          simp only [Finsupp.mem_support_iff, ne_eq] at hin
          rw [algebraMapInv_dp, if_neg hin, map_zero]
        rw [this, sub_zero, ← hx]
        apply Ideal.mul_mem_left
        simp only [Set.image2]
        apply Ideal.span_mono (s := {dp R (n i) i})
        · simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, Set.singleton_subset_iff]
          rw [Finsupp.mem_support_iff] at hin
          refine ⟨n i, Nat.zero_lt_of_ne_zero hin, by simp⟩
        · exact Submodule.mem_span_singleton_self (dp R (n i) i)
  · rw [span_le]
    intro f
    simp only [Set.mem_image2, Set.mem_setOf_eq, Set.mem_univ, true_and, SetLike.mem_coe,
      forall_exists_index, and_imp]
    intro n hn m hf
    rw [← hf, mem_augIdeal_iff, algebraMapInv, lift_apply_dp]
    simp_rw [LinearMap.zero_apply]
    rw [DividedPowers.dpow_eval_zero _ (ne_of_gt hn)]

end GradeZero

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

/- should be deleted -/
theorem coeff_zero_of_mem_augIdeal {f : MvPolynomial (ℕ × M) R}
    (hf : f ∈ supported R {nm : ℕ × M | 0 < nm.fst}) (hf0 : mkAlgHom R _ f ∈ augIdeal R M) :
    coeff 0 f = 0 := by
  simp only [augIdeal, RingHom.mem_ker] at hf0
  rw [← hf0, algebraMapInv_mk R M, eq_comm]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Finset.sum_eq_single 0]
  . simp only [monomial_zero', aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  · intro b hb hb0
    rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    convert mul_zero (coeff b f)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hb0
    rw [Finsupp.prod]
    apply Finset.prod_eq_zero hi
    have hi' : 0 < i.fst := by
      apply mem_supported.mp hf
      rw [Finset.mem_coe, mem_vars_iff_mem_support]
      exact ⟨b, ⟨hb, hi⟩⟩
    rw [if_pos hi']
    exact zero_pow (Finsupp.mem_support_iff.mp hi)
  · intro hf'
    rw [monomial_zero', aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ←
      notMem_support_iff.mp hf']

/- This version uses polynomials and should be revised -/
theorem augIdeal_eq_span' : augIdeal R M = span (Set.image2 (dp R) {n : ℕ | 0 < n} Set.univ) := by
  classical
  apply le_antisymm
  · intro f0 hf0
    obtain ⟨⟨f, hf⟩, rfl⟩ := surjective_of_supported R M f0
    have hf0' : coeff 0 f = 0 := coeff_zero_of_mem_augIdeal R M hf hf0
    simp only [AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply] at hf0 ⊢
    rw [f.as_sum, map_sum]
    refine Ideal.sum_mem _ ?_
    intro c hc
    rw [monomial_eq, Finsupp.prod]
    simp only [_root_.map_mul]
    refine' mul_mem_left _ _ _
    suffices supp_ss : ↑c.support ⊆ {nm : ℕ × M | 0 < nm.fst} by
      by_cases hc0 : c.support.Nonempty
      · obtain ⟨⟨n, m⟩, hnm⟩ := hc0
        rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem hnm]
        simp only [_root_.map_mul, map_pow]
        apply mul_mem_right _ _
          (pow_mem_of_mem _ _ _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hnm)))
        exact subset_span ⟨n, by simpa only [Set.mem_setOf_eq] using supp_ss hnm, m, trivial , rfl⟩
      · -- case where c.support is empty : c = 0 ; contradiction
        rw [not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hc0
        rw [hc0] at hc
        exact absurd hf0' (mem_support_iff.mp hc)
    · -- proof of supp_ss
      intro nm hnm
      apply mem_supported.mp hf
      simp only [mem_vars_iff_mem_support, mem_coe]
      refine ⟨c, hc, hnm⟩
  · rw [span_le]
    intro f
    simp only [Set.mem_image2, Set.mem_setOf_eq, Set.mem_univ, true_and, SetLike.mem_coe,
      forall_exists_index, and_imp]
    intro n hn m hf
    rw [← hf, mem_augIdeal_iff, algebraMapInv, lift_apply_dp]
    simp_rw [LinearMap.zero_apply]
    rw [DividedPowers.dpow_eval_zero _ (ne_of_gt hn)]

theorem lift_augIdeal_le 
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : DividedPowers I) (φ : M →ₗ[R] A) (hφ : ∀ m, φ m ∈ I) :
    Ideal.map (lift hI φ hφ) (augIdeal R M) ≤ I := by
  rw [augIdeal_eq_span, Ideal.map_span, Ideal.span_le]
  rintro y ⟨x, ⟨n, hn, m, _, rfl⟩, rfl⟩
  simp only [lift_apply_dp]
  refine hI.dpow_mem (ne_of_gt hn) (hφ m)

theorem lift_mem_of_mem_augIdeal
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : DividedPowers I) (φ : M →ₗ[R] A) (hφ : ∀ m, φ m ∈ I) (x : DividedPowerAlgebra R M)
    (hx : x ∈ augIdeal R M) : lift hI φ hφ x ∈ I :=
  (lift_augIdeal_le R M hI φ hφ) (mem_map_of_mem _ hx)

section

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
variable (S : Type*) [CommRing S] [Algebra R S] {N : Type*} [AddCommGroup N] [Module R N]
  [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N)
  [Algebra R (DividedPowerAlgebra S N)] [IsScalarTower R S (DividedPowerAlgebra S N)]

theorem LinearMap.augIdeal_map_lift_le :
    (augIdeal R M).map (LinearMap.lift S f) ≤ augIdeal S N := by
  simp only [augIdeal_eq_span, Ideal.map_span, Ideal.span_le]
  rintro y ⟨x, ⟨n, hn, m, _, rfl⟩, rfl⟩
  simp only [LinearMap.lift_apply_dp]
  apply Ideal.subset_span
  exact ⟨ n, hn, f m, Set.mem_univ _, rfl⟩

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

/-- The restriction of `algebraMapInv R M` to `grade R M 0`, as a ring isomorphism from
  `grade R M 0` to `R`. -/
def ringEquivDegreeZero :
    RingEquiv (grade R M 0) R where
  toFun x      := algebraMapInv R M x.1
  invFun       := proj' R M 0 ∘ algebraMap R (DividedPowerAlgebra R M)
  left_inv     := left_inv' R M
  right_inv    := right_inv' R M
  map_mul' x y := by rw [← _root_.map_mul]; rfl
  map_add' x y := by rw [← _root_.map_add]; rfl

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

theorem algebraMap_mem_grade_zero  (r : R) :
    (algebraMap R (DividedPowerAlgebra R M)) r ∈ grade R M 0 := by
  rw [mem_grade_iff]
  use C r
  constructor
  · simp only [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_C Prod.fst r
  · rw [mkAlgHom_C]

/-- The degree 0 part of `DividedPowerAlgebra R M` as an `R`-subalgebra. -/
def gradeZeroSubalgebra : Subalgebra R (DividedPowerAlgebra R M) where
  carrier         := grade R M 0
  add_mem'        := add_mem
  mul_mem' ha hb  := mul_mem R M ha hb
  algebraMap_mem' := algebraMap_mem_grade_zero  R M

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
      ⟨⟨algebraMap R _ (algebraMapInv R M p), algebraMap_mem_grade_zero R M _, rfl⟩,
        ⟨p - algebraMap R _ (algebraMapInv R M p), by simp [mem_augIdeal_iff], add_sub_cancel _ _⟩⟩⟩

end GradeZero
