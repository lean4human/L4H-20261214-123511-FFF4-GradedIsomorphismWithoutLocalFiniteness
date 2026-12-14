import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

open DirectSum

universe u v w

/-- Dramburg's Remark 6.3(2), extending Theorem 1.2 beyond locally finite gradings. -/
def wishpool_target_prop : Prop :=
  ∀ (k : Type u) (A : Type v) (B : Type w)
    [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (gA : ℤ → Submodule k A) (gB : ℤ → Submodule k B)
    [GradedAlgebra gA] [GradedAlgebra gB],
    (∀ i < 0, gA i = ⊥) →
    (∀ i < 0, gB i = ⊥) →
    IsSemisimpleRing (gA 0) →
    IsSemisimpleRing (gB 0) →
    Algebra.adjoin k ((gA 0 : Set A) ∪ (gA 1 : Set A)) = ⊤ →
    Algebra.adjoin k ((gB 0 : Set B) ∪ (gB 1 : Set B)) = ⊤ →
    Nonempty (A ≃ₐ[k] B) →
    ∃ φ : A ≃ₐ[k] B, ∀ i : ℤ, Set.image (fun a : A => φ a) (gA i : Set A) = (gB i : Set B)
