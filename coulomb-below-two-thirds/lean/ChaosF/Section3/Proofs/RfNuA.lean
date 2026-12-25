module

public import ChaosF.Section3.Proofs.MxPack
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import ChaosF.Section3.Proofs.RfBase

/-! # Part F, Section 3: `refine:nu`, lattice count and line integral (FILE RfNuA, prefix `rf_nu_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Lattice boxes within `R ≥ 1` of a point. -/
lemma rf_nu_lattice (p : Phase) {R : ℝ} (hR : 1 ≤ R) (S : Finset cp_Lat) (hS : ∀ e ∈ S, ‖p - mx_pt e‖ ≤ R) :
    (S.card : ℝ) ≤ (5 * R) ^ 6 := by
  have key : ∀ (c : ℝ), ((Finset.Icc ⌈c - 1 / 2 - R⌉ ⌊c - 1 / 2 + R⌋).card : ℝ) ≤ 5 * R := by
    intro c
    rw [Int.card_Icc]
    have h1 : (⌊c - 1 / 2 + R⌋ : ℝ) ≤ c - 1 / 2 + R := Int.floor_le _
    have h2 : c - 1 / 2 - R ≤ (⌈c - 1 / 2 - R⌉ : ℝ) := Int.le_ceil _
    set z : ℤ := ⌊c - 1 / 2 + R⌋ + 1 - ⌈c - 1 / 2 - R⌉ with hz
    have hz' : (z : ℝ) ≤ 5 * R := by rw [hz]; push_cast; linarith
    rcases le_total 0 z with h0 | h0
    · have e : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      rw [e]; exact hz'
    · rw [Int.toNat_of_nonpos h0, Nat.cast_zero]; linarith
  set F : Pos → Finset (Fin 3 → ℤ) := fun c =>
    Fintype.piFinset (fun k => Finset.Icc ⌈c k - 1 / 2 - R⌉ ⌊c k - 1 / 2 + R⌋) with hF
  have hFc : ∀ c : Pos, ((F c).card : ℝ) ≤ (5 * R) ^ 3 := by
    intro c
    rw [hF]
    simp only [Fintype.card_piFinset]
    rw [Nat.cast_prod, Fin.prod_univ_three, pow_three, ← mul_assoc]
    have h0 : (0:ℝ) ≤ 5 * R := by linarith
    exact mul_le_mul (mul_le_mul (key _) (key _) (Nat.cast_nonneg _) h0) (key _) (Nat.cast_nonneg _) (mul_nonneg h0 h0)
  have hsub : S ⊆ F p.1 ×ˢ F p.2 := by
    intro e he
    have h := hS e he
    rw [Prod.norm_def] at h
    have h1 : ‖p.1 - mx_lat e.1‖ ≤ R := (le_max_left _ _).trans h
    have h2 : ‖p.2 - mx_lat e.2‖ ≤ R := (le_max_right _ _).trans h
    have mem : ∀ (c : Pos) (n : Fin 3 → ℤ), ‖c - mx_lat n‖ ≤ R → n ∈ F c := by
      intro c n hn
      rw [hF]
      refine Fintype.mem_piFinset.2 fun k => ?_
      have hk := (PiLp.norm_apply_le (c - mx_lat n) k).trans hn
      rw [PiLp.sub_apply, mx_lat_apply, Real.norm_eq_abs, abs_le] at hk
      refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith [hk.2]), Int.le_floor.2 (by linarith [hk.1])⟩
    exact Finset.mem_product.2 ⟨mem _ _ h1, mem _ _ h2⟩
  calc (S.card : ℝ) ≤ ((F p.1 ×ˢ F p.2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ((F p.1).card : ℝ) * ((F p.2).card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (5 * R) ^ 3 * (5 * R) ^ 3 :=
        mul_le_mul (hFc _) (hFc _) (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    _ = (5 * R) ^ 6 := by ring

/-- `∫ du/(ε + |z(u)|)` along a path one of whose components has speed at least `c`. -/
lemma rf_nu_line {p₁ p₂ ε c R : ℝ} (hp : p₁ ≤ p₂) (hε : 0 < ε) (hc : 0 < c) (z z' : ℝ → Pos) (e₀ : Pos)
    (he : ‖e₀‖ = 1) (s : Finset ℝ) (hz : ContinuousOn z (Icc p₁ p₂))
    (hd : ∀ u ∈ Ioo p₁ p₂, u ∉ s → HasDerivAt z (z' u) u)
    (hlow : ∀ u ∈ Ioo p₁ p₂, u ∉ s → c ≤ inner ℝ (z' u) e₀)
    (C' : ℝ) (hup : ∀ u ∈ Ioo p₁ p₂, u ∉ s → ‖z' u‖ ≤ C') (hR : ∀ u ∈ Icc p₁ p₂, ‖z u‖ ≤ R) :
    ∫ u in p₁..p₂, (ε + ‖z u‖)⁻¹ ≤ 2 * Real.log (1 + 2 * R / ε) / c := by
  set f : ℝ → ℝ := fun u => inner ℝ (z u) e₀ with hf
  set G : ℝ → ℝ := fun u => Real.arsinh (f u / ε) with hG
  set G' : ℝ → ℝ := fun u => (√(1 + (f u / ε) ^ 2))⁻¹ * (deriv f u / ε) with hG'
  have hfc : ContinuousOn f (Icc p₁ p₂) := hz.inner continuousOn_const
  have hGc : ContinuousOn G (Icc p₁ p₂) := Real.continuous_arsinh.comp_continuousOn (hfc.div_const ε)
  have hfd : ∀ u ∈ Ioo p₁ p₂ \ (s : Set ℝ), HasDerivAt f (inner ℝ (z' u) e₀) u := by
    intro u hu
    have h := (hd u hu.1 hu.2).inner ℝ (hasDerivAt_const u e₀)
    simpa using h
  have hGd : ∀ u ∈ Ioo p₁ p₂ \ (s : Set ℝ), HasDerivAt G (G' u) u := by
    intro u hu
    have h := (Real.hasDerivAt_arsinh (f u / ε)).comp u ((hfd u hu).div_const ε)
    change HasDerivAt G ((√(1 + (f u / ε) ^ 2))⁻¹ * (deriv f u / ε)) u
    rw [(hfd u hu).deriv]
    exact h
  have hae : ∀ᵐ u : ℝ, u ∈ Ioo p₁ p₂ → u ∉ s := by
    have : ∀ᵐ u : ℝ, u ∉ (s : Set ℝ) := s.countable_toSet.ae_notMem volume
    filter_upwards [this] with u hu _ using hu
  have haeI : ∀ᵐ u : ℝ ∂volume.restrict (Icc p₁ p₂), u ∈ Ioo p₁ p₂ ∧ u ∉ s := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with u hu hmem using ⟨hmem, hu hmem⟩
  have hG'int : IntervalIntegrable G' volume p₁ p₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hp]
    have hm : AEStronglyMeasurable G' (volume.restrict (Icc p₁ p₂)) := by
      have h1 : AEMeasurable f (volume.restrict (Icc p₁ p₂)) := hfc.aemeasurable measurableSet_Icc
      have h2 : AEMeasurable (fun u => (√(1 + (f u / ε) ^ 2))⁻¹) (volume.restrict (Icc p₁ p₂)) :=
        (((h1.div_const ε).pow_const 2).const_add 1).sqrt.inv
      exact (h2.mul ((measurable_deriv f).aemeasurable.div_const ε)).aestronglyMeasurable
    refine IntegrableOn.of_bound measure_Icc_lt_top hm (C' / ε) ?_
    filter_upwards [haeI] with u hu
    have hfu := hfd u ⟨hu.1, hu.2⟩
    have h1 : |deriv f u| ≤ C' := by
      rw [hfu.deriv]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, mul_one]; exact hup u hu.1 hu.2
    have h2 : (√(1 + (f u / ε) ^ 2))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      rw [Real.one_le_sqrt]
      have := sq_nonneg (f u / ε)
      linarith
    change ‖(√(1 + (f u / ε) ^ 2))⁻¹ * (deriv f u / ε)‖ ≤ C' / ε
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg hε.le]
    refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hε.le) h2).trans ?_
    exact div_le_div_of_nonneg_right h1 hε.le
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le G G' hp s.countable_toSet hGc hGd hG'int
  have hzc : ContinuousOn (fun u => (ε + ‖z u‖)⁻¹) (Icc p₁ p₂) :=
    (continuousOn_const.add hz.norm).inv₀ fun u _ => by
      have := norm_nonneg (z u)
      exact (by linarith : 0 < ε + ‖z u‖).ne'
  have hzi : IntervalIntegrable (fun u => (ε + ‖z u‖)⁻¹) volume p₁ p₂ := by
    refine ContinuousOn.intervalIntegrable ?_; rwa [uIcc_of_le hp]
  have hmono : (∫ u in p₁..p₂, c * (ε + ‖z u‖)⁻¹) ≤ ∫ u in p₁..p₂, G' u := by
    refine intervalIntegral.integral_mono_ae_restrict hp (hzi.const_mul c) hG'int ?_
    filter_upwards [haeI] with u hu
    have hfu := hfd u ⟨hu.1, hu.2⟩
    have h1 : c ≤ deriv f u := by rw [hfu.deriv]; exact hlow u hu.1 hu.2
    have hfz : |f u| ≤ ‖z u‖ := by
      refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [he, mul_one]
    have h2 : (ε + ‖z u‖)⁻¹ ≤ (√(1 + (f u / ε) ^ 2))⁻¹ / ε := by
      have hsq : √(1 + (f u / ε) ^ 2) * ε ≤ ε + ‖z u‖ := by
        have h3 : √(1 + (f u / ε) ^ 2) ≤ 1 + |f u| / ε := by
          have h0 : 0 ≤ |f u| / ε := div_nonneg (abs_nonneg _) hε.le
          rw [Real.sqrt_le_left (by linarith)]
          have e : (f u / ε) ^ 2 = (|f u| / ε) ^ 2 := by rw [div_pow, div_pow, sq_abs]
          rw [e]; nlinarith
        refine (mul_le_mul_of_nonneg_right h3 hε.le).trans ?_
        rw [add_mul, one_mul, div_mul_cancel₀ _ hε.ne']
        linarith
      have hpos : 0 < √(1 + (f u / ε) ^ 2) * ε :=
        mul_pos (Real.sqrt_pos.2 (by have := sq_nonneg (f u / ε); linarith)) hε
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ hpos hsq
    have h4 : 0 ≤ (√(1 + (f u / ε) ^ 2))⁻¹ / ε := div_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hε.le
    calc c * (ε + ‖z u‖)⁻¹ ≤ deriv f u * ((√(1 + (f u / ε) ^ 2))⁻¹ / ε) :=
          mul_le_mul h1 h2 (inv_nonneg.2 (add_nonneg hε.le (norm_nonneg _))) (hc.le.trans h1)
      _ = G' u := by simp only [hG']; ring
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  have hGb : ∀ u ∈ Icc p₁ p₂, |G u| ≤ Real.log (1 + 2 * R / ε) := by
    intro u hu
    have hfz : |f u| ≤ R := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, mul_one]; exact hR u hu
    have hR0 : 0 ≤ R := (abs_nonneg _).trans hfz
    have key : ∀ y : ℝ, |y| ≤ R / ε → Real.arsinh y ≤ Real.log (1 + 2 * R / ε) := by
      intro y hy
      have hR1 : 0 ≤ R / ε := div_nonneg hR0 hε.le
      refine (Real.arsinh_le_arsinh.2 ((le_abs_self y).trans hy)).trans ?_
      unfold Real.arsinh
      refine Real.log_le_log ?_ ?_
      · exact add_pos_of_nonneg_of_pos hR1 (Real.sqrt_pos.2 (by positivity))
      · have h3 : √(1 + (R / ε) ^ 2) ≤ 1 + R / ε := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        have e : 2 * R / ε = 2 * (R / ε) := by ring
        rw [e]; linarith
    have hy : |f u / ε| ≤ R / ε := by
      rw [abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right hfz hε.le
    refine abs_le.2 ⟨?_, key _ hy⟩
    have h := key (-(f u / ε)) (by rwa [abs_neg])
    rw [Real.arsinh_neg] at h
    change -Real.log (1 + 2 * R / ε) ≤ Real.arsinh (f u / ε)
    linarith
  have h1 := abs_le.1 (hGb p₁ (left_mem_Icc.2 hp))
  have h2 := abs_le.1 (hGb p₂ (right_mem_Icc.2 hp))
  rw [le_div_iff₀ hc, mul_comm]
  linarith [h1.1, h2.2]


end ChaosF.Proofs
