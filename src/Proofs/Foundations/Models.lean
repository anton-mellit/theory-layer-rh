import Proofs.Foundations.Algebra

/-!
# The integers and the real numbers of the book are those of Mathlib

Untrusted proof code for the book `RH.Books.Foundations`: every model of the book's integers consists of the integer
multiples of `1`; every model of the book's real numbers is isomorphic to `ℝ`; a number system exists; and the claims
`IntegersUnique`, `RealsUnique`, `CastUnique`.
-/

namespace RH.Proofs.Foundations

open RH.Foundations (Arithmetic OrderedRing Integers Reals NumberSystem)

/-! ## The integers -/

/-- In a model of the integers there is nothing between `0` and `1`. -/
theorem one_le_of_pos {Z : Type} [Integers Z] (x : Z) (h0 : 0 < x) : 1 ≤ x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, ⟨hm0, hm1⟩, hmin⟩ :=
    Integers.wellOrdered (fun y : Z => 0 < y ∧ y < 1) ⟨x, h0, hlt⟩ (fun n hn => hn.1)
  have h : m ≤ m * m := hmin (m * m) ⟨mul_pos hm0 hm0, by nlinarith⟩
  nlinarith

/-- Every non-negative element of a model of the integers is a natural number. -/
theorem exists_natCast_of_nonneg {Z : Type} [Integers Z] (n : Z) (h : 0 ≤ n) : ∃ k : ℕ, n = (k : Z) := by
  by_contra hne
  have hpos : 0 < n := lt_of_le_of_ne h (fun h0 => hne ⟨0, by rw [← h0, Nat.cast_zero]⟩)
  obtain ⟨m, ⟨hm0, hm⟩, hmin⟩ :=
    Integers.wellOrdered (fun y : Z => 0 < y ∧ ¬ ∃ k : ℕ, y = (k : Z)) ⟨n, hpos, hne⟩ (fun n hn => hn.1)
  have h1 : 1 ≤ m := one_le_of_pos m hm0
  rcases eq_or_lt_of_le h1 with h1 | h1
  · exact hm ⟨1, by rw [← h1, Nat.cast_one]⟩
  · have hk : ∃ k : ℕ, m - 1 = (k : Z) := by
      by_contra hk
      have : m ≤ m - 1 := hmin (m - 1) ⟨sub_pos.2 h1, hk⟩
      linarith
    obtain ⟨k, hk⟩ := hk
    exact hm ⟨k + 1, by push_cast; rw [← hk]; ring⟩

/-- Every element of a model of the integers is an integer. -/
theorem exists_intCast {Z : Type} [Integers Z] (n : Z) : ∃ k : ℤ, n = (k : Z) := by
  rcases le_total 0 n with h | h
  · obtain ⟨k, hk⟩ := exists_natCast_of_nonneg n h
    exact ⟨k, by rw [hk, Int.cast_natCast]⟩
  · obtain ⟨k, hk⟩ := exists_natCast_of_nonneg (-n) (neg_nonneg.2 h)
    exact ⟨-(k : ℤ), by rw [Int.cast_neg, Int.cast_natCast, ← hk, neg_neg]⟩

/-- An additive map between ordered rings which sends `1` to `1` sends every integer to itself. -/
theorem additive_intCast {A B : Type} [OrderedRing A] [OrderedRing B] (f : A → B) (h1 : f 1 = 1)
    (hadd : ∀ a b, f (a + b) = f a + f b) (k : ℤ) : f (k : A) = (k : B) := by
  have h : (AddMonoidHom.mk' f hadd).comp (Int.castAddHom A) = Int.castAddHom B :=
    AddMonoidHom.ext_int (by simpa using h1)
  exact DFunLike.congr_fun h k

/-! ## The real numbers -/

section RealField

variable {R : Type} [Reals R]

/-- A model of the real numbers as a field of Mathlib, extending the ring structure `commRing`; the inverse is
chosen. -/
@[reducible] noncomputable def field : Field R where
  __ := (commRing : CommRing R)
  inv a := if h : a = 0 then 0 else Classical.choose (Reals.exists_inv a h)
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_inv_cancel a h := by
    show a * (if h : a = 0 then 0 else Classical.choose (Reals.exists_inv a h)) = 1
    rw [dite_eq_right h]; exact Classical.choose_spec (Reals.exists_inv a h)
  inv_zero := dite_eq_left rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- In a model of the real numbers, every non-empty set bounded above has a least upper bound. -/
theorem exists_isLUB (S : Set R) (hne : S.Nonempty) (hb : BddAbove S) : ∃ c, IsLUB S c := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, h1, h2⟩ := Reals.complete (fun x => x ∈ S) hne ⟨b, fun x hx => hb hx⟩
  exact ⟨c, fun x hx => h1 x hx, fun b hb => h2 b (fun x hx => hb hx)⟩

/-- A model of the real numbers is Archimedean. -/
theorem exists_nat_ge' (x : R) : ∃ n : ℕ, x ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := exists_isLUB (Set.range (Nat.cast : ℕ → R)) ⟨0, 0, Nat.cast_zero⟩
    ⟨x, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
  have h1 : ¬ (c - 1) ∈ upperBounds (Set.range (Nat.cast : ℕ → R)) := fun hu => by
    have := hc.2 hu; linarith
  have h2 : ∃ n : ℕ, c - 1 < n := by
    by_contra h2
    push Not at h2
    exact h1 (by rintro _ ⟨n, rfl⟩; exact h2 n)
  obtain ⟨n, hn⟩ := h2
  have h3 : ((n + 1 : ℕ) : R) ≤ c := hc.1 ⟨n + 1, rfl⟩
  push_cast at h3
  linarith

attribute [local instance] field

theorem archimedean : Archimedean R := archimedean_iff_nat_le.2 exists_nat_ge'

attribute [local instance] archimedean

open ConditionallyCompleteLinearOrderedField in
theorem inducedOrderRingHom_strictMono : StrictMono (inducedOrderRingHom R ℝ) :=
  (OrderHomClass.mono (inducedOrderRingHom R ℝ)).strictMono_of_injective
    (inducedOrderRingHom R ℝ : R →+* ℝ).injective

open ConditionallyCompleteLinearOrderedField in
theorem inducedOrderRingHom_surjective : Function.Surjective (inducedOrderRingHom R ℝ) := by
  have hmono : StrictMono (inducedOrderRingHom R ℝ) := inducedOrderRingHom_strictMono
  have hq : ∀ q : ℚ, inducedOrderRingHom R ℝ (q : R) = q := fun q => map_ratCast _ q
  intro y
  obtain ⟨c, hc⟩ := exists_isLUB {x : R | inducedOrderRingHom R ℝ x ≤ y}
    (by
      obtain ⟨q, hqy⟩ := exists_rat_lt y
      exact ⟨q, by show _ ≤ y; rw [hq]; exact hqy.le⟩)
    (by
      obtain ⟨q, hqy⟩ := exists_rat_gt y
      refine ⟨q, fun x hx => ?_⟩
      have hx' : inducedOrderRingHom R ℝ x ≤ y := hx
      exact (hmono.lt_iff_lt.1 (by rw [hq]; exact lt_of_le_of_lt hx' hqy)).le)
  refine ⟨c, le_antisymm ?_ ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hub : (q : R) ∈ upperBounds {x : R | inducedOrderRingHom R ℝ x ≤ y} := fun x hx => by
      have hx' : inducedOrderRingHom R ℝ x ≤ y := hx
      exact (hmono.lt_iff_lt.1 (by rw [hq]; exact lt_of_le_of_lt hx' hq1)).le
    have h3 := hmono.monotone (hc.2 hub)
    rw [hq] at h3
    exact absurd hq2 (not_lt.2 h3)
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hmem : (q : R) ∈ {x : R | inducedOrderRingHom R ℝ x ≤ y} := by
      show _ ≤ y; rw [hq]; exact hq2.le
    have h3 := hmono.monotone (hc.1 hmem)
    rw [hq] at h3
    exact absurd hq1 (not_lt.2 h3)

open ConditionallyCompleteLinearOrderedField in
/-- A model of the real numbers is isomorphic to `ℝ` (stated with the field structure `field`). -/
noncomputable def realEquivAux : R ≃+*o ℝ :=
  { RingEquiv.ofBijective (inducedOrderRingHom R ℝ : R →+* ℝ)
      ⟨(inducedOrderRingHom R ℝ : R →+* ℝ).injective, inducedOrderRingHom_surjective⟩ with
    map_le_map_iff' := fun {_ _} => inducedOrderRingHom_strictMono.le_iff_le }

end RealField

/-- A model of the real numbers is isomorphic to `ℝ`, as an ordered ring. -/
noncomputable def realEquiv (R : Type) [Reals R] : R ≃+*o ℝ := realEquivAux

/-! ## A number system exists -/

/-- Mathlib's integers are a model of the book's integers. -/
@[instance_reducible] def intIntegers : Integers ℤ where
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b
  lt a b := a < b
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  lt_irrefl := lt_irrefl
  lt_trans _ _ _ := lt_trans
  lt_total := lt_trichotomy
  add_lt_add a b c h := Int.add_lt_add_right h c
  mul_pos _ _ := mul_pos
  zero_lt_one := Int.one_pos
  wellOrdered S hne hpos := by
    obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := S) ⟨0, fun z hz => le_of_lt (hpos z hz)⟩ hne
    exact ⟨m, hm, fun n hn => lt_or_eq_of_le (hmin n hn)⟩

/-- Mathlib's real numbers are a model of the book's real numbers. -/
@[instance_reducible] noncomputable def realReals : Reals ℝ where
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b
  lt a b := a < b
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  lt_irrefl := lt_irrefl
  lt_trans _ _ _ := lt_trans
  lt_total := lt_trichotomy
  add_lt_add a b c h := add_lt_add_left h c
  mul_pos _ _ := mul_pos
  zero_lt_one := one_pos
  exists_inv a h := ⟨a⁻¹, mul_inv_cancel₀ h⟩
  complete S hne hb := by
    obtain ⟨b, hb⟩ := hb
    have hlub : IsLUB {x | S x} (sSup {x | S x}) :=
      Real.isLUB_sSup hne ⟨b, fun x hx => le_of_lt_or_eq (hb x hx)⟩
    exact ⟨_, fun x hx => lt_or_eq_of_le (hlub.1 hx),
      fun b hb => lt_or_eq_of_le (hlub.2 fun x hx => le_of_lt_or_eq (hb x hx))⟩

/-- The number system of Mathlib: `ℤ`, `ℝ` and the canonical inclusion. -/
noncomputable def mathlibNumberSystem : NumberSystem :=
  @NumberSystem.mk ℤ ℝ intIntegers realReals (fun n => (n : ℝ)) Int.cast_one Int.cast_add

theorem numbersExist : Nonempty NumberSystem := ⟨mathlibNumberSystem⟩

/-! ## Uniqueness -/

/-- The inclusion of a number system is the canonical map. -/
theorem cast_intCast (N : NumberSystem) (k : ℤ) : N.cast (k : N.Z) = (k : N.R) :=
  additive_intCast N.cast N.cast_one N.cast_add k

theorem integersUnique (N N' : NumberSystem) : RH.Foundations.IntegersUnique N N' := by
  have hf : ∀ k : ℤ, ((Classical.choose (exists_intCast (k : N.Z)) : ℤ) : N'.Z) = (k : N'.Z) := fun k => by
    have h := Classical.choose_spec (exists_intCast (k : N.Z))
    rw [← Int.cast_inj.1 h]
  refine ⟨fun n => ((Classical.choose (exists_intCast n) : ℤ) : N'.Z), ⟨?_, ?_, ?_⟩, fun g hg => ?_⟩
  · show ((Classical.choose (exists_intCast (1 : N.Z)) : ℤ) : N'.Z) = 1
    have := hf 1
    rw [Int.cast_one, Int.cast_one] at this
    exact this
  · intro a b
    obtain ⟨ka, rfl⟩ := exists_intCast a
    obtain ⟨kb, rfl⟩ := exists_intCast b
    show ((Classical.choose (exists_intCast ((ka : N.Z) + (kb : N.Z))) : ℤ) : N'.Z) =
      ((Classical.choose (exists_intCast (ka : N.Z)) : ℤ) : N'.Z) +
        ((Classical.choose (exists_intCast (kb : N.Z)) : ℤ) : N'.Z)
    rw [← Int.cast_add, hf, hf, hf, Int.cast_add]
  · intro a b
    obtain ⟨ka, rfl⟩ := exists_intCast a
    obtain ⟨kb, rfl⟩ := exists_intCast b
    show ((Classical.choose (exists_intCast ((ka : N.Z) * (kb : N.Z))) : ℤ) : N'.Z) =
      ((Classical.choose (exists_intCast (ka : N.Z)) : ℤ) : N'.Z) *
        ((Classical.choose (exists_intCast (kb : N.Z)) : ℤ) : N'.Z)
    rw [← Int.cast_mul, hf, hf, hf, Int.cast_mul]
  · funext n
    obtain ⟨k, rfl⟩ := exists_intCast n
    show g (k : N.Z) = ((Classical.choose (exists_intCast (k : N.Z)) : ℤ) : N'.Z)
    rw [hf, additive_intCast g hg.1 hg.2.1]

theorem realsUnique (N N' : NumberSystem) : RH.Foundations.RealsUnique N N' := by
  refine ⟨fun x => (realEquiv N'.R).symm (realEquiv N.R x), ⟨?_, ?_, ?_⟩, fun g hg => ?_⟩
  · show (realEquiv N'.R).symm (realEquiv N.R 1) = 1
    rw [map_one, map_one]
  · intro a b
    show (realEquiv N'.R).symm (realEquiv N.R (a + b)) = _ + _
    rw [map_add, map_add]
  · intro a b
    show (realEquiv N'.R).symm (realEquiv N.R (a * b)) = _ * _
    rw [map_mul, map_mul]
  · obtain ⟨h1, hadd, hmul⟩ := hg
    have h0 : g 0 = 0 := by
      have h : g (0 + 0) = g 0 + g 0 := hadd 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    let G : N.R →+* N'.R :=
      { toFun := g, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
    have h : ((realEquiv N'.R : N'.R →+* ℝ).comp (G.comp ((realEquiv N.R).symm : ℝ →+* N.R))) = RingHom.id ℝ :=
      Subsingleton.elim _ _
    funext x
    have h2 : realEquiv N'.R (g ((realEquiv N.R).symm (realEquiv N.R x))) = realEquiv N.R x :=
      DFunLike.congr_fun h (realEquiv N.R x)
    rw [OrderRingIso.symm_apply_apply] at h2
    show g x = (realEquiv N'.R).symm (realEquiv N.R x)
    rw [← h2, OrderRingIso.symm_apply_apply]

theorem castUnique (N : NumberSystem) : RH.Foundations.CastUnique N := by
  intro f h1 hadd
  funext n
  obtain ⟨k, rfl⟩ := exists_intCast n
  rw [cast_intCast, additive_intCast f h1 hadd]

end RH.Proofs.Foundations
