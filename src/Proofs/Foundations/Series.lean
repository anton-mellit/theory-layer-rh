import Proofs.Foundations.Models

/-!
# Complex numbers, series, the exponential and the logarithm of the book, in Mathlib's terms

Untrusted proof code for the book `RH.Books.Foundations`: the book's complex numbers are identified with `ℂ`, and the
book's notions `TendsTo`, `HasSum`, `HasPowerSeriesSum`, `IsExp`, `IsLog` are expressed through Mathlib's. The claims
`SumUnique`, `ExpExistsUnique`, `LogExistsUnique` follow.
-/

namespace RH.Proofs.Foundations

open RH.Foundations (Arithmetic OrderedRing Integers Reals NumberSystem)
open Filter Topology

variable (N : NumberSystem)

/-- The book's complex numbers as Mathlib's: `(x, y) ↦ e x + e y · i`, with `e` the isomorphism `N.R ≃ ℝ`. -/
noncomputable def toC : N.C ≃ ℂ where
  toFun z := ⟨realEquiv N.R z.re, realEquiv N.R z.im⟩
  invFun w := ⟨(realEquiv N.R).symm w.re, (realEquiv N.R).symm w.im⟩
  left_inv z := by cases z; simp
  right_inv w := by apply Complex.ext <;> simp

variable {N}

theorem toC_re (z : N.C) : (toC N z).re = realEquiv N.R z.re := rfl
theorem toC_im (z : N.C) : (toC N z).im = realEquiv N.R z.im := rfl
theorem toC_zero : toC N Arithmetic.zero = 0 := by
  apply Complex.ext
  · exact map_zero (realEquiv N.R)
  · exact map_zero (realEquiv N.R)
theorem toC_one : toC N Arithmetic.one = 1 := by
  apply Complex.ext
  · exact map_one (realEquiv N.R)
  · exact map_zero (realEquiv N.R)
theorem toC_add (z w : N.C) : toC N (Arithmetic.add z w) = toC N z + toC N w := by
  apply Complex.ext
  · exact map_add (realEquiv N.R) z.re w.re
  · exact map_add (realEquiv N.R) z.im w.im
theorem toC_neg (z : N.C) : toC N (Arithmetic.neg z) = -toC N z := by
  apply Complex.ext
  · exact map_neg (realEquiv N.R) z.re
  · exact map_neg (realEquiv N.R) z.im
theorem toC_mul (z w : N.C) : toC N (Arithmetic.mul z w) = toC N z * toC N w := by
  apply Complex.ext
  · show realEquiv N.R (z.re * w.re + -(z.im * w.im)) = _
    simp [toC_re, toC_im, sub_eq_add_neg]
  · show realEquiv N.R (z.re * w.im + z.im * w.re) = _
    simp [toC_re, toC_im]
theorem toC_ofReal (x : N.R) : toC N (RH.Foundations.Complex.ofReal x) = ((realEquiv N.R x : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · exact map_zero (realEquiv N.R)
theorem realEquiv_normSq (z : N.C) : realEquiv N.R z.normSq = Complex.normSq (toC N z) := by
  show realEquiv N.R (z.re * z.re + z.im * z.im) = _
  simp [Complex.normSq_apply, toC_re, toC_im]

theorem toC_symm_zero : (toC N).symm 0 = Arithmetic.zero := by
  rw [Equiv.symm_apply_eq, toC_zero]

/-- A natural number `k` with `n = k`, for `n ≥ 0` in a model of the integers (and `0` for negative `n`). -/
noncomputable def natOf {Z : Type} [Integers Z] (n : Z) : ℕ :=
  if h : 0 ≤ n then Classical.choose (exists_natCast_of_nonneg n h) else 0

theorem natOf_natCast {Z : Type} [Integers Z] (k : ℕ) : natOf (k : Z) = k := by
  have h : (0 : Z) ≤ (k : Z) := Nat.cast_nonneg k
  unfold natOf
  simp only [h, ↓reduceDIte]
  exact (Nat.cast_injective (Classical.choose_spec (exists_natCast_of_nonneg (k : Z) h))).symm

theorem natOf_zero {Z : Type} [Integers Z] : natOf (0 : Z) = 0 := by
  have := natOf_natCast (Z := Z) 0
  rwa [Nat.cast_zero] at this

theorem normSq_sub_lt_iff (a b : N.C) (ε : N.R) :
    RH.Foundations.Order.lt (RH.Foundations.Complex.normSq (Arithmetic.add a (Arithmetic.neg b))) ε ↔
      dist (toC N a) (toC N b) ^ 2 < realEquiv N.R ε := by
  refine (map_lt_map_iff (realEquiv N.R)).symm.trans ?_
  rw [realEquiv_normSq, toC_add, toC_neg, Complex.normSq_eq_norm_sq, Complex.dist_eq, sub_eq_add_neg]

/-- The book's convergence of a sequence indexed by the integers is convergence along `m + k`, `k` natural. -/
theorem tendsTo_iff_shift (m : N.Z) (S : N.Z → N.C) (L : N.C) :
    RH.Foundations.TendsTo N S L ↔
      Tendsto (fun k : ℕ => toC N (S (m + (k : N.Z)))) atTop (𝓝 (toC N L)) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    have hε' : (0 : N.R) < (realEquiv N.R).symm (ε ^ 2) :=
      (map_lt_map_iff (realEquiv N.R)).1 (by simpa using pow_pos hε 2)
    obtain ⟨n₀, hn₀⟩ := h _ hε'
    obtain ⟨j, rfl⟩ := exists_intCast n₀
    obtain ⟨i, rfl⟩ := exists_intCast m
    refine ⟨(j - i).toNat, fun k hk => ?_⟩
    have hle : ((j : ℤ) : N.Z) ≤ (i : N.Z) + (k : N.Z) := by
      have : j ≤ i + (k : ℤ) := by omega
      exact_mod_cast (Int.cast_le (R := N.Z)).2 this
    have := (normSq_sub_lt_iff _ _ _).1 (hn₀ _ hle)
    rw [OrderRingIso.apply_symm_apply] at this
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  · intro h ε hε
    have hε0 : (0 : N.R) < ε := hε
    have hε1 : (0 : ℝ) < realEquiv N.R ε := by
      have := (map_lt_map_iff (realEquiv N.R)).2 hε0
      rwa [map_zero] at this
    obtain ⟨K, hK⟩ := h _ (Real.sqrt_pos.2 hε1)
    refine ⟨m + (K : N.Z), fun n hn => ?_⟩
    have hn' : (m + (K : N.Z)) ≤ n := hn
    have hK0 : (0 : N.Z) ≤ (K : N.Z) := Nat.cast_nonneg K
    have h0 : (0 : N.Z) ≤ n - m := by linarith
    obtain ⟨k, hk⟩ := exists_natCast_of_nonneg _ h0
    have hnk : n = m + (k : N.Z) := by rw [← hk]; ring
    subst hnk
    have hKk : K ≤ k := by
      have : (K : N.Z) ≤ (k : N.Z) := by linarith
      exact_mod_cast this
    rw [normSq_sub_lt_iff]
    exact (Real.lt_sqrt dist_nonneg).1 (hK k hKk)

/-- The book's convergence of a sequence indexed by the integers is convergence along the natural numbers. -/
theorem tendsTo_iff (S : N.Z → N.C) (L : N.C) :
    RH.Foundations.TendsTo N S L ↔ Tendsto (fun k : ℕ => toC N (S (k : N.Z))) atTop (𝓝 (toC N L)) := by
  have := tendsTo_iff_shift (0 : N.Z) S L
  simpa only [zero_add] using this

/-- The partial sums of the book are finite sums. -/
theorem partialSums_eq {m : N.Z} {a S : N.Z → N.C} (h : RH.Foundations.IsPartialSums N m a S) (k : ℕ) :
    toC N (S (m + (k : N.Z))) = ∑ i ∈ Finset.range k, toC N (a (m + (i : N.Z))) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty]
    rw [h.1, toC_zero]
  | succ k ih =>
    have hle : m ≤ m + (k : N.Z) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have := h.2 _ hle
    have e : m + ((k + 1 : ℕ) : N.Z) = Arithmetic.add (m + (k : N.Z)) Arithmetic.one := by
      push_cast; exact (add_assoc _ _ _).symm
    rw [e, this, toC_add, ih, Finset.sum_range_succ]

/-- The book's sum of a series starting at `m` is the limit of the partial sums. -/
theorem hasSum_iff (m : N.Z) (a : N.Z → N.C) (L : N.C) :
    RH.Foundations.HasSum N m a L ↔
      Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, toC N (a (m + (i : N.Z)))) atTop (𝓝 (toC N L)) := by
  constructor
  · rintro ⟨S, hS, hT⟩
    have := (tendsTo_iff_shift m S L).1 hT
    simpa only [partialSums_eq hS] using this
  · intro h
    let S : N.Z → N.C := fun n =>
      (toC N).symm (∑ i ∈ Finset.range (natOf (n - m)), toC N (a (m + (i : N.Z))))
    have hS : ∀ k : ℕ, S (m + (k : N.Z)) =
        (toC N).symm (∑ i ∈ Finset.range k, toC N (a (m + (i : N.Z)))) := by
      intro k
      show (toC N).symm _ = _
      rw [add_sub_cancel_left, natOf_natCast]
    refine ⟨S, ⟨?_, ?_⟩, ?_⟩
    · have := hS 0
      simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty] at this
      rw [this]; exact toC_symm_zero
    · intro n hn
      have hn' : m ≤ n := hn
      obtain ⟨k, hk⟩ := exists_natCast_of_nonneg (n - m) (sub_nonneg.2 hn')
      have hnk : n = m + (k : N.Z) := by rw [← hk]; ring
      subst hnk
      have e : Arithmetic.add (m + (k : N.Z)) Arithmetic.one = m + ((k + 1 : ℕ) : N.Z) := by
        push_cast; exact add_assoc _ _ _
      rw [e, hS, hS, Finset.sum_range_succ]
      apply (toC N).injective
      rw [toC_add]; simp
    · rw [tendsTo_iff_shift m]
      simpa only [hS, Equiv.apply_symm_apply] using h

/-- The powers of the book are powers. -/
theorem powers_eq {h : N.C} {q : N.Z → N.C} (hq : RH.Foundations.IsPowers N h q) (k : ℕ) :
    toC N (q (k : N.Z)) = toC N h ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, pow_zero, ← toC_one]; exact congrArg _ hq.1
  | succ k ih =>
    have := hq.2 (k : N.Z) (show (0 : N.Z) ≤ (k : N.Z) from Nat.cast_nonneg k)
    have e : ((k + 1 : ℕ) : N.Z) = Arithmetic.add (k : N.Z) Arithmetic.one := by push_cast; rfl
    rw [e, this, toC_mul, ih, pow_succ]

/-- The book's sum of a power series is the limit of the partial sums of `Σ cᵢ hⁱ`. -/
theorem hasPowerSeriesSum_iff (c : N.Z → N.C) (h L : N.C) :
    RH.Foundations.HasPowerSeriesSum N c h L ↔
      Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, toC N (c (i : N.Z)) * toC N h ^ i) atTop (𝓝 (toC N L)) := by
  have hs := fun q : N.Z → N.C => hasSum_iff (0 : N.Z) (fun n => Arithmetic.mul (c n) (q n)) L
  constructor
  · rintro ⟨q, hq, hsum⟩
    have := (hs q).1 hsum
    simpa only [zero_add, toC_mul, powers_eq hq] using this
  · intro h'
    let q : N.Z → N.C := fun n => (toC N).symm (toC N h ^ natOf n)
    have hq : ∀ k : ℕ, q (k : N.Z) = (toC N).symm (toC N h ^ k) := fun k => by
      show (toC N).symm _ = _
      rw [natOf_natCast]
    refine ⟨q, ⟨?_, ?_⟩, (hs q).2 ?_⟩
    · have := hq 0
      rw [Nat.cast_zero, pow_zero] at this
      show q 0 = _
      rw [this, Equiv.symm_apply_eq, toC_one]
    · intro n hn
      obtain ⟨k, rfl⟩ := exists_natCast_of_nonneg n hn
      have e : Arithmetic.add (k : N.Z) Arithmetic.one = ((k + 1 : ℕ) : N.Z) := by push_cast; rfl
      rw [e, hq, hq]
      apply (toC N).injective
      rw [toC_mul]; simp [pow_succ]
    · simpa only [zero_add, toC_mul, hq, Equiv.apply_symm_apply] using h'

/-- The inverse factorials of the book are the inverse factorials. -/
theorem inverseFactorials_eq {c : N.Z → N.C} (hc : RH.Foundations.IsInverseFactorials N c) (k : ℕ) :
    toC N (c (k : N.Z)) = ((k.factorial : ℂ))⁻¹ := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, inv_one, ← toC_one]; exact congrArg _ hc.1
  | succ k ih =>
    have := hc.2 (k : N.Z) (show (0 : N.Z) ≤ (k : N.Z) from Nat.cast_nonneg k)
    have e : Arithmetic.add (k : N.Z) Arithmetic.one = (((k + 1 : ℕ) : ℤ) : N.Z) := by push_cast; rfl
    rw [e, cast_intCast] at this
    have h2 := congrArg (toC N) this
    rw [toC_mul, toC_ofReal, ih, map_intCast] at h2
    rw [Nat.factorial_succ]
    push_cast at h2 ⊢
    have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [mul_inv, ← h2]
    field_simp

theorem exp_tendsto (z : ℂ) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, ((i.factorial : ℂ))⁻¹ * z ^ i) atTop (𝓝 (Complex.exp z)) := by
  have := (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat
  rw [← Complex.exp_eq_exp_ℂ] at this
  simpa only [div_eq_inv_mul] using this

/-- The book's exponential function is Mathlib's. -/
theorem isExp_iff (E : N.C → N.C) :
    RH.Foundations.IsExp N E ↔ ∀ z, toC N (E z) = Complex.exp (toC N z) := by
  constructor
  · rintro ⟨c, hc, hE⟩ z
    have := (hasPowerSeriesSum_iff c z (E z)).1 (hE z)
    simp only [inverseFactorials_eq hc] at this
    exact tendsto_nhds_unique this (exp_tendsto _)
  · intro h
    let c : N.Z → N.C := fun n => (toC N).symm (((natOf n).factorial : ℂ))⁻¹
    have hc : ∀ k : ℕ, c (k : N.Z) = (toC N).symm ((k.factorial : ℂ))⁻¹ := fun k => by
      show (toC N).symm _ = _
      rw [natOf_natCast]
    refine ⟨c, ⟨?_, ?_⟩, fun z => ?_⟩
    · have := hc 0
      rw [Nat.cast_zero] at this
      show c 0 = _
      rw [this, Equiv.symm_apply_eq, toC_one]; simp
    · intro n hn
      obtain ⟨k, rfl⟩ := exists_natCast_of_nonneg n hn
      have e : Arithmetic.add (k : N.Z) Arithmetic.one = (((k + 1 : ℕ) : ℤ) : N.Z) := by push_cast; rfl
      have e' : (((k + 1 : ℕ) : ℤ) : N.Z) = ((k + 1 : ℕ) : N.Z) := Int.cast_natCast _
      rw [e, cast_intCast, e', hc, hc]
      apply (toC N).injective
      rw [toC_mul, toC_ofReal, map_intCast]
      have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      simp [Nat.factorial_succ]
      field_simp
    · rw [hasPowerSeriesSum_iff, h z]
      simpa only [hc, Equiv.apply_symm_apply] using exp_tendsto (toC N z)

/-- The book's logarithm, for the exponential function, is given by Mathlib's real exponential. -/
theorem isLog_iff (E : N.C → N.C) (hE : RH.Foundations.IsExp N E) (x y : N.R) :
    RH.Foundations.IsLog N E x y ↔ Real.exp (realEquiv N.R y) = realEquiv N.R x := by
  unfold RH.Foundations.IsLog
  rw [← (toC N).injective.eq_iff, (isExp_iff E).1 hE, toC_ofReal, toC_ofReal, ← Complex.ofReal_exp,
    Complex.ofReal_inj]

variable (N)

theorem sumUnique : RH.Foundations.SumUnique N := by
  intro m a L L' h h'
  exact (toC N).injective (tendsto_nhds_unique ((hasSum_iff m a L).1 h) ((hasSum_iff m a L').1 h'))

theorem expExistsUnique : RH.Foundations.ExpExistsUnique N := by
  refine ⟨fun z => (toC N).symm (Complex.exp (toC N z)), (isExp_iff _).2 fun z => by simp, fun E hE => ?_⟩
  funext z
  apply (toC N).injective
  rw [(isExp_iff E).1 hE z]; simp

theorem logExistsUnique : RH.Foundations.LogExistsUnique N := by
  intro x hx
  have hx0 : (0 : N.R) < x := hx
  have hx1 : (0 : ℝ) < realEquiv N.R x := by
    have := (map_lt_map_iff (realEquiv N.R)).2 hx0
    rwa [map_zero] at this
  refine ⟨(realEquiv N.R).symm (Real.log (realEquiv N.R x)), fun E hE => ?_, fun y hy => ?_⟩
  · rw [isLog_iff E hE]; simp [Real.exp_log hx1]
  · obtain ⟨E, hE, -⟩ := expExistsUnique N
    have := (isLog_iff E hE x y).1 (hy E hE)
    apply (realEquiv N.R).injective
    simp [← this]

end RH.Proofs.Foundations
