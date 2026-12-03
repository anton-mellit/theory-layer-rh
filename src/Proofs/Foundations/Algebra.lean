import Mathlib
import Foundations

/-!
# The book's ordered rings as Mathlib ordered rings

Untrusted proof code for the book `RH.Books.Foundations`. A type with the book's structure `OrderedRing` gets
Mathlib's structures `CommRing`, `LinearOrder` and `IsStrictOrderedRing`, with the same operations. The instances
are scoped: they are active only in the namespace `RH.Proofs.Foundations`.
-/

namespace RH.Proofs.Foundations

open RH.Foundations (Arithmetic OrderedRing Integers Reals NumberSystem)

section

variable {A : Type} [OrderedRing A]

private theorem zero_add' (a : A) : Arithmetic.add Arithmetic.zero a = a := by
  rw [OrderedRing.add_comm]; exact OrderedRing.add_zero a

/-- The book's ordered ring as a commutative ring of Mathlib, with the same operations. -/
@[reducible] def commRing : CommRing A :=
  letI : Zero A := ⟨Arithmetic.zero⟩
  letI : One A := ⟨Arithmetic.one⟩
  letI : Add A := ⟨Arithmetic.add⟩
  letI : Mul A := ⟨Arithmetic.mul⟩
  letI : Neg A := ⟨Arithmetic.neg⟩
  CommRing.ofMinimalAxioms OrderedRing.add_assoc zero_add'
    (fun a => by
      show Arithmetic.add (Arithmetic.neg a) a = Arithmetic.zero
      rw [OrderedRing.add_comm]; exact OrderedRing.add_neg a)
    OrderedRing.mul_assoc OrderedRing.mul_comm
    (fun a => by
      show Arithmetic.mul Arithmetic.one a = a
      rw [OrderedRing.mul_comm]; exact OrderedRing.mul_one a)
    OrderedRing.mul_add

scoped instance (priority := 50) : CommRing A := commRing

theorem add_def (a b : A) : Arithmetic.add a b = a + b := rfl
theorem mul_def (a b : A) : Arithmetic.mul a b = a * b := rfl
theorem neg_def (a : A) : Arithmetic.neg a = -a := rfl
theorem zero_def : (Arithmetic.zero : A) = 0 := rfl
theorem one_def : (Arithmetic.one : A) = 1 := rfl

/-- The book's order as a linear order of Mathlib: `a < b` is `Order.lt a b` and `a ≤ b` is `a < b ∨ a = b`. -/
@[reducible] noncomputable def linearOrder : LinearOrder A where
  lt a b := RH.Foundations.Order.lt a b
  le a b := RH.Foundations.Order.lt a b ∨ a = b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h | rfl
    · rcases hbc with h' | rfl
      · exact Or.inl (OrderedRing.lt_trans _ _ _ h h')
      · exact Or.inl h
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact OrderedRing.lt_irrefl _ (OrderedRing.lt_trans _ _ _ h h')
      · exact OrderedRing.lt_irrefl _ h
    · rintro ⟨h | rfl, h'⟩
      · exact h
      · exact absurd (Or.inr rfl) h'
  le_antisymm a b hab hba := by
    rcases hab with h | rfl
    · rcases hba with h' | rfl
      · exact absurd (OrderedRing.lt_trans _ _ _ h h') (OrderedRing.lt_irrefl _)
      · rfl
    · rfl
  le_total a b := by
    rcases OrderedRing.lt_total a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

noncomputable scoped instance (priority := 50) : LinearOrder A := linearOrder

theorem lt_def (a b : A) : RH.Foundations.Order.lt a b ↔ a < b := Iff.rfl
theorem le_def (a b : A) : (RH.Foundations.Order.lt a b ∨ a = b) ↔ a ≤ b := Iff.rfl

theorem add_lt_add_right' {a b : A} (h : a < b) (c : A) : a + c < b + c :=
  OrderedRing.add_lt_add a b c h

scoped instance (priority := 50) : IsOrderedAddMonoid A where
  add_le_add_left a b h c := by
    rcases h with h | rfl
    · exact Or.inl (add_lt_add_right' h c)
    · exact le_rfl

scoped instance (priority := 50) : ZeroLEOneClass A := ⟨Or.inl OrderedRing.zero_lt_one⟩

scoped instance (priority := 50) : Nontrivial A :=
  ⟨⟨0, 1, fun h => OrderedRing.lt_irrefl (0 : A) (by
    have h1 : RH.Foundations.Order.lt (0 : A) 1 := OrderedRing.zero_lt_one
    rw [← h] at h1; exact h1)⟩⟩

scoped instance (priority := 50) : IsStrictOrderedRing A :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb => OrderedRing.mul_pos a b ha hb

end

end RH.Proofs.Foundations
