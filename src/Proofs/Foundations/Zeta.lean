import Proofs.Foundations.Series

/-!
# Analytic functions and the zeta function of the book, in Mathlib's terms

Untrusted proof code for the book `RH.Books.Foundations`: the book's `IsAnalyticAt` is Mathlib's `AnalyticAt`, a
function satisfying the book's `IsZeta` is Mathlib's `riemannZeta` away from `1`. The claim `ZetaExistsUnique`
follows, and the book's `RiemannHypothesis` follows from Mathlib's.
-/

namespace RH.Proofs.Foundations

open RH.Foundations (Arithmetic OrderedRing Integers Reals NumberSystem)
open Filter Topology

variable {N : NumberSystem}

/-- Analyticity at a point of a function `ℂ → ℂ`, through partial sums of a power series which converge on a
disc given by the square of its radius. -/
theorem analyticAt_iff_powerSeries (F : ℂ → ℂ) (z₀ : ℂ) :
    (∃ a : ℕ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ w, Complex.normSq (w - z₀) < ρ →
      Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, a i * (w - z₀) ^ i) atTop (𝓝 (F w))) ↔
      AnalyticAt ℂ F z₀ := by
  constructor
  · rintro ⟨a, ρ, hρ, H⟩
    let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)
    have hp : ∀ (n : ℕ) (y : ℂ), (p n fun _ => y) = a n * y ^ n := by
      intro n y; simp [p, mul_comm]
    have hpn : ∀ n : ℕ, ‖p n‖ = ‖a n‖ := fun n => ContinuousMultilinearMap.norm_mkPiRing _
    obtain ⟨t, ht, htρ⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 < ρ := by
      refine ⟨Real.sqrt ρ / 2, by positivity, ?_⟩
      have := Real.sq_sqrt hρ.le
      nlinarith
    have key : ∀ y : ℂ, ‖y‖ ≤ t →
        Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, a i * y ^ i) atTop (𝓝 (F (z₀ + y))) := by
      intro y hy
      have h := H (z₀ + y) (by
        rw [add_sub_cancel_left, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg y])
      simpa using h
    let t' : NNReal := ⟨t, ht.le⟩
    have hrad : (t' : ENNReal) ≤ p.radius := by
      apply p.le_radius_of_tendsto (l := 0)
      show Tendsto (fun n => ‖p n‖ * t ^ n) atTop (𝓝 0)
      have h := key (t : ℂ) (by simp [abs_of_pos ht])
      have h2 := (h.comp (tendsto_add_atTop_nat 1)).sub h
      simp only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] at h2
      have h3 := h2.norm
      simp only [norm_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht] at h3
      simpa [hpn] using h3
    have hball : HasFPowerSeriesOnBall F p z₀ (t' : ENNReal) := by
      refine ⟨hrad, by exact_mod_cast (show (0 : NNReal) < t' from ht), ?_⟩
      intro y hy
      have hy' : ‖y‖ < t := by
        rw [Metric.eball_coe, mem_ball_zero_iff] at hy; exact hy
      have h1 := p.hasSum (Metric.eball_subset_eball hrad hy)
      have h2 := h1.tendsto_sum_nat
      simp only [hp] at h2
      rw [← tendsto_nhds_unique h2 (key y hy'.le)]
      exact h1
    exact hball.analyticAt
  · rintro ⟨p, r, hf⟩
    obtain ⟨δ, hδ0, hδr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf.r_pos
    have hδ : (0 : ℝ) < δ := by exact_mod_cast hδ0
    refine ⟨p.coeff, (δ : ℝ) ^ 2, by positivity, fun w hw => ?_⟩
    rw [Complex.normSq_eq_norm_sq] at hw
    have hw' : ‖w - z₀‖ < δ := by
      by_contra hc
      nlinarith [norm_nonneg (w - z₀), not_lt.mp hc]
    have hmem : w - z₀ ∈ Metric.eball (0 : ℂ) r := by
      apply Metric.eball_subset_eball hδr.le
      rw [Metric.eball_coe, mem_ball_zero_iff]; exact hw'
    have h := (hf.hasSum hmem).tendsto_sum_nat
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
      add_sub_cancel] at h
    simpa [mul_comm] using h

theorem toC_ne_one {s : N.C} : toC N s ≠ 1 ↔ s ≠ Arithmetic.one := by
  rw [← toC_one (N := N)]; exact (toC N).injective.ne_iff

/-- The book's analyticity at a point is Mathlib's. -/
theorem isAnalyticAt_iff (f : N.C → N.C) (z : N.C) :
    RH.Foundations.IsAnalyticAt N f z ↔ AnalyticAt ℂ (fun w => toC N (f ((toC N).symm w))) (toC N z) := by
  rw [← analyticAt_iff_powerSeries]
  have hsymm : ∀ x : ℝ, realEquiv N.R ((realEquiv N.R).symm x) = x := fun x =>
    (realEquiv N.R).toEquiv.apply_symm_apply x
  have hlt : ∀ (w : N.C) (r : N.R),
      RH.Foundations.Order.lt (RH.Foundations.Complex.normSq (Arithmetic.add w (Arithmetic.neg z))) r ↔
        Complex.normSq (toC N w - toC N z) < realEquiv N.R r := by
    intro w r
    rw [sub_eq_add_neg, ← toC_neg, ← toC_add, ← realEquiv_normSq]
    exact (map_lt_map_iff (realEquiv N.R)).symm
  constructor
  · rintro ⟨c, r, hr, H⟩
    refine ⟨fun i => toC N (c (i : N.Z)), realEquiv N.R r, ?_, fun w hw => ?_⟩
    · have h0 : realEquiv N.R 0 < realEquiv N.R r := (map_lt_map_iff (realEquiv N.R)).mpr hr
      rwa [map_zero] at h0
    · have hw' := (hlt ((toC N).symm w) r).mpr (by simpa using hw)
      have h := (hasPowerSeriesSum_iff _ _ _).mp (H _ hw')
      simpa [toC_add, toC_neg, sub_eq_add_neg] using h
  · rintro ⟨a, ρ, hρ, H⟩
    have hinv : ∀ i : ℕ, Function.invFun (fun k : ℕ => (k : N.Z)) (i : N.Z) = i :=
      Function.leftInverse_invFun (f := fun k : ℕ => (k : N.Z)) Nat.cast_injective
    refine ⟨fun n => (toC N).symm (a (Function.invFun (fun k : ℕ => (k : N.Z)) n)),
      (realEquiv N.R).symm ρ, ?_, fun w hw => ?_⟩
    · have h0 : (realEquiv N.R).symm 0 < (realEquiv N.R).symm ρ :=
        (map_lt_map_iff (realEquiv N.R).symm).mpr hρ
      rwa [map_zero] at h0
    · rw [hasPowerSeriesSum_iff]
      have hw' := (hlt w _).mp hw
      rw [hsymm] at hw'
      have h := H (toC N w) hw'
      simpa [hinv, toC_add, toC_neg, sub_eq_add_neg] using h

/-- The terms of the Dirichlet series of the zeta function. -/
theorem exp_neg_mul_log (w : ℂ) (i : ℕ) :
    Complex.exp (-(w * ((Real.log (1 + (i : ℝ)) : ℝ) : ℂ))) = 1 / ((i : ℂ) + 1) ^ w := by
  have hpos : (0 : ℝ) < 1 + (i : ℝ) := by positivity
  have hne : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
  rw [Complex.cpow_def_of_ne_zero hne, one_div, ← Complex.exp_neg, Complex.ofReal_log hpos.le]
  congr 2
  push_cast
  ring_nf

/-- The Dirichlet series of the zeta function, as a limit of partial sums. -/
theorem tendsto_zeta {w : ℂ} (hw : 1 < w.re) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, 1 / ((i : ℂ) + 1) ^ w) atTop (𝓝 (riemannZeta w)) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ w) := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)
    simpa using h
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  exact hs.hasSum.tendsto_sum_nat

theorem realEquiv_cast_one_add (i : ℕ) :
    realEquiv N.R (N.cast (Arithmetic.add Arithmetic.one (i : N.Z))) = 1 + (i : ℝ) := by
  have h : (Arithmetic.add Arithmetic.one (i : N.Z) : N.Z) = ((1 + (i : ℤ) : ℤ) : N.Z) := by
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast]; rfl
  rw [h, cast_intCast, map_intCast]
  push_cast; rfl

theorem one_add_natCast_pos (i : ℕ) :
    RH.Foundations.Order.lt (Arithmetic.zero : N.Z) (Arithmetic.add Arithmetic.one (i : N.Z)) := by
  show (0 : N.Z) < 1 + (i : N.Z)
  positivity

theorem one_lt_re_iff (s : N.C) : RH.Foundations.Order.lt Arithmetic.one s.re ↔ 1 < (toC N s).re := by
  rw [toC_re, ← map_one (realEquiv N.R)]
  exact (map_lt_map_iff (realEquiv N.R)).symm

/-- A function is a zeta function in the book's sense exactly when it is Mathlib's `riemannZeta` away from `1`. -/
theorem isZeta_iff (ζ : N.C → N.C) :
    RH.Foundations.IsZeta N ζ ↔ ∀ s : N.C, toC N s ≠ 1 → toC N (ζ s) = riemannZeta (toC N s) := by
  have hzeta : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ riemannZeta w := fun w hw =>
    DifferentiableOn.analyticAt (s := {1}ᶜ)
      (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hw)
  constructor
  · rintro ⟨hA, E, hE, hS⟩
    have hE' := (isExp_iff E).mp hE
    have hF : AnalyticOnNhd ℂ (fun w => toC N (ζ ((toC N).symm w))) {1}ᶜ := by
      intro w hw
      have h := (isAnalyticAt_iff ζ ((toC N).symm w)).mp
        (hA _ (toC_ne_one.mp (by simpa using hw)))
      simpa using h
    have hZ : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := fun w hw => hzeta w hw
    have hev : (fun w => toC N (ζ ((toC N).symm w))) =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
      have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
      have hw1 : (1 : ℝ) < w.re := hw
      obtain ⟨a, hD, hsum⟩ := hS ((toC N).symm w) ((one_lt_re_iff _).mpr (by simpa using hw1))
      have h := (hasSum_iff _ _ _).mp hsum
      have hterm : ∀ i : ℕ, toC N (a (Arithmetic.add Arithmetic.one (i : N.Z))) = 1 / ((i : ℂ) + 1) ^ w := by
        intro i
        obtain ⟨y, hy, hay⟩ := hD _ (one_add_natCast_pos i)
        rw [isLog_iff E hE, realEquiv_cast_one_add] at hy
        rw [hay, hE', toC_neg, toC_mul, toC_ofReal, Equiv.apply_symm_apply, ← exp_neg_mul_log, ← hy,
          Real.log_exp]
      exact tendsto_nhds_unique
        (h.congr fun k => Finset.sum_congr rfl fun i _ => hterm i) (tendsto_zeta hw1)
    have heq := hF.eqOn_of_preconnected_of_eventuallyEq hZ
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) hev
    intro s hs
    have h := heq (show toC N s ∈ ({1}ᶜ : Set ℂ) from hs)
    simpa using h
  · intro H
    have hsymm : ∀ x : ℝ, realEquiv N.R ((realEquiv N.R).symm x) = x := fun x =>
      (realEquiv N.R).toEquiv.apply_symm_apply x
    refine ⟨fun z hz => ?_, fun z => (toC N).symm (Complex.exp (toC N z)), ?_, fun s hs => ?_⟩
    · rw [isAnalyticAt_iff]
      have hz' : toC N z ≠ 1 := toC_ne_one.mpr hz
      refine (hzeta _ hz').congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hz'] with w hw
      exact (by simpa using H ((toC N).symm w) (by simpa using hw) : _ = riemannZeta w).symm
    · rw [isExp_iff]; intro z; simp
    · have hE : RH.Foundations.IsExp N (fun z => (toC N).symm (Complex.exp (toC N z))) := by
        rw [isExp_iff]; intro z; simp
      have hs1 : 1 < (toC N s).re := (one_lt_re_iff s).mp hs
      have hne : toC N s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
      let y : N.Z → N.R := fun n => (realEquiv N.R).symm (Real.log (realEquiv N.R (N.cast n)))
      refine ⟨fun n => (toC N).symm (Complex.exp (toC N
        (Arithmetic.neg (Arithmetic.mul s (RH.Foundations.Complex.ofReal (y n)))))), ?_, ?_⟩
      · intro n hn
        refine ⟨y n, ?_, rfl⟩
        rw [isLog_iff _ hE]
        simp only [y]
        rw [hsymm]
        apply Real.exp_log
        obtain ⟨k, rfl⟩ := exists_intCast n
        have hk : (0 : ℤ) < k := Int.cast_pos.mp (show (0 : N.Z) < (k : N.Z) from hn)
        rw [cast_intCast, map_intCast]
        exact_mod_cast hk
      · rw [hasSum_iff, H s hne]
        have hterm : ∀ i : ℕ, toC N ((toC N).symm (Complex.exp (toC N (Arithmetic.neg (Arithmetic.mul s
            (RH.Foundations.Complex.ofReal (y (Arithmetic.add Arithmetic.one (i : N.Z)))))))))
            = 1 / ((i : ℂ) + 1) ^ toC N s := by
          intro i
          simp only [y]
          rw [Equiv.apply_symm_apply, toC_neg, toC_mul, toC_ofReal, hsymm,
            realEquiv_cast_one_add, exp_neg_mul_log]
        exact (tendsto_zeta hs1).congr fun k => Finset.sum_congr rfl fun i _ => (hterm i).symm

variable (N)

theorem zetaExistsUnique : RH.Foundations.ZetaExistsUnique N := by
  intro s hs
  have hs' : toC N s ≠ 1 := toC_ne_one.mpr hs
  refine ⟨(toC N).symm (riemannZeta (toC N s)), fun ζ hζ => ?_, fun y hy => ?_⟩
  · rw [← (isZeta_iff ζ).mp hζ s hs']; simp
  · exact (hy (fun s => (toC N).symm (riemannZeta (toC N s)))
      ((isZeta_iff _).mpr fun s _ => by simp)).symm

/-- The book's Riemann hypothesis follows from Mathlib's. -/
theorem riemannHypothesis (h : _root_.RiemannHypothesis) : RH.Foundations.RiemannHypothesis N := by
  intro s h0 h1 ζ hζ hzero
  have h0' : 0 < (toC N s).re := by
    rw [toC_re, ← map_zero (realEquiv N.R)]
    exact (map_lt_map_iff (realEquiv N.R)).mpr h0
  have h1' : (toC N s).re < 1 := by
    rw [toC_re, ← map_one (realEquiv N.R)]
    exact (map_lt_map_iff (realEquiv N.R)).mpr h1
  have hne : toC N s ≠ 1 := fun h => by rw [h] at h1'; simp at h1'
  have hz : riemannZeta (toC N s) = 0 := by
    rw [← (isZeta_iff ζ).mp hζ s hne, hzero, toC_zero]
  have htriv : ¬∃ n : ℕ, toC N s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    rw [hn] at h0'
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at h0'
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hre := h (toC N s) hz htriv hne
  rw [toC_re] at hre
  apply (realEquiv N.R).injective
  show realEquiv N.R (s.re + s.re) = realEquiv N.R 1
  rw [map_add, map_one, hre]; norm_num

end RH.Proofs.Foundations
