import Mathlib.Algebra.DirectSum.Decomposition

/-! generalization of GradedRing.proj etc.

done in #46873 -/

variable {ι R M σ : Type*}

namespace DirectSum

variable [DecidableEq ι] [AddCommMonoid M]
variable [SetLike σ M] [AddSubmonoidClass σ M] (ℳ : ι → σ)

variable [Decomposition ℳ]

section AddCommGroup

theorem mem_iff {i : ι} {m : M} : m ∈ ℳ i ↔ ∀ j ≠ i, decompose ℳ m j = 0 := by
  classical
  refine ⟨fun hm j hij ↦ ?_, fun h ↦ ?_⟩
  · simp [← Subtype.coe_inj, decompose_of_mem_ne ℳ hm hij.symm]
  · rw [← Decomposition.left_inv (ℳ := ℳ) m , coeAddMonoidHom_eq_dfinsuppSum]
    apply dfinsuppSum_mem
    intro j hj
    by_cases hij : j = i
    · exact hij ▸ SetLike.coe_mem _
    · exact absurd (h j hij) hj

section Proj

/-- The projection maps of a graded additive monoid. -/
def proj' (i : ι) : M →+ ℳ i :=
  (DFinsupp.evalAddMonoidHom i).comp (DirectSum.decomposeAddEquiv ℳ).toAddMonoidHom

@[simp]
theorem proj'_apply (i : ι) (r : M) :
    proj' ℳ i r = decompose ℳ r i :=
  rfl

/-- The projection maps of a graded additive monoid as endomorphisms. -/
def proj (i : ι) : M →+ M :=
  (AddSubmonoidClass.subtype (ℳ i)).comp (proj' ℳ i)

@[simp]
theorem proj_apply (i : ι) (r : M) :
    proj ℳ i r = decompose ℳ r i :=
  rfl

theorem proj_recompose' (a : ⨁ i, ℳ i) (i : ι) :
    proj ℳ i ((decompose ℳ).symm a) = (decompose ℳ).symm (DirectSum.of _ i (a i)) := by
  rw [proj_apply, decompose_symm_of, Equiv.apply_symm_apply]

theorem proj_recompose (a : ⨁ i, ℳ i) (i : ι) :
    proj ℳ i ((decompose ℳ).symm a) = a i := by
  simp

theorem mem_support_iff [∀ (i) (x : ℳ i), Decidable (x ≠ 0)] (r : M) (i : ι) :
    i ∈ (decompose ℳ r).support ↔ proj ℳ i r ≠ 0 :=
  DFinsupp.mem_support_iff.trans ZeroMemClass.coe_eq_zero.not.symm

end Proj

end AddCommGroup

section Module

variable [Semiring R] [Module R M] (ℳ : ι → Submodule R M)

variable [Decomposition ℳ]

/-- The projection maps of a graded module. -/
def lproj' (i : ι) : M →ₗ[R] ℳ i :=
  (component R ι (fun i ↦ ℳ i) i) ∘ₗ (decomposeLinearEquiv ℳ)

@[simp]
theorem lproj'_apply (i : ι) (r : M) :
    lproj' ℳ i r = decompose ℳ r i :=
  rfl

/-- The projection maps of a graded module as endomorphisms. -/
def lproj (i : ι) : M →ₗ[R] M := (Submodule.subtype (ℳ i)) ∘ₗ (lproj' ℳ i)

@[simp]
theorem lproj_apply (i : ι) (r : M) :
    lproj ℳ i r = decompose ℳ r i :=
  rfl

end Module
