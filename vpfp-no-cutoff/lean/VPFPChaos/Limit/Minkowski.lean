module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Group G, part 0: Minkowski's integral inequality for `ℝ≥0∞`-valued functions (blueprint `G0`)

`minkowski_integral` states `(∫⁻ a, (∫⁻ b, F b a ∂ν)^p ∂μ)^(1/p) ≤ ∫⁻ b, (∫⁻ a, F b a^p ∂μ)^(1/p) ∂ν`
for `1 ≤ p`.

Deviation from the blueprint: the outer measure `μ` is assumed `SigmaFinite` (the blueprint says
`SFinite`). The proof exhausts `μ` by the finite-measure sets `spanningSets μ n`; all applications in
the blueprint use Lebesgue measure, which is σ-finite.

Proof: for `p > 1`, Hölder duality is applied to the truncations `min(I, c)` on a finite measure
(`minkowski_trunc`), where `I a = ∫⁻ F(·, a) dν`; the general case follows by monotone convergence
in `c` and in the exhaustion.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory
open scoped ENNReal

/-- Measurability of the section integral `a ↦ ∫⁻ F b a dν`. -/
theorem measurable_lintegral_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {F : β → α → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun a => ∫⁻ b, F b a ∂ν :=
  (hF.comp measurable_swap).lintegral_prod_right'

/-- `x ^ p = ⨆ m : ℕ, min x m ^ p` for `p > 0` in `ℝ≥0∞`. -/
theorem rpow_eq_iSup_min_nat {x : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    x ^ p = ⨆ m : ℕ, (min x (m : ℝ≥0∞)) ^ p := by
  apply le_antisymm
  · by_cases hx : x = ⊤
    · subst hx
      rw [ENNReal.top_rpow_of_pos hp]
      by_contra hlt
      push_neg at hlt
      set M := ⨆ m : ℕ, (min (⊤ : ℝ≥0∞) (m : ℝ≥0∞)) ^ p with hM
      have hMtop : M ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) hMtop)
      have h1 : (M ^ (1 / p)) ^ p = M := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      have h2 : (M ^ (1 / p)) ^ p < (m : ℝ≥0∞) ^ p :=
        ENNReal.rpow_lt_rpow hm hp
      have h3 : (min (⊤ : ℝ≥0∞) (m : ℝ≥0∞)) ^ p ≤ M :=
        le_iSup (fun m : ℕ => (min (⊤ : ℝ≥0∞) (m : ℝ≥0∞)) ^ p) m
      rw [min_eq_right le_top] at h3
      rw [h1] at h2
      exact absurd (lt_of_lt_of_le h2 h3) (lt_irrefl _)
    · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hx
      exact le_iSup_of_le m (le_of_eq (by rw [min_eq_left hm.le]))
  · exact iSup_le fun m => ENNReal.rpow_le_rpow (min_le_left _ _) hp.le

/-- The truncated Minkowski inequality on a finite measure `μ`. -/
theorem minkowski_trunc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [SFinite ν]
    {F : β → α → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {p : ℝ} (hp : 1 < p) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ∫⁻ a, (min (∫⁻ b, F b a ∂ν) c) ^ p ∂μ
      ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hsum : p⁻¹ + p.conjExponent⁻¹ = 1 := hpq.inv_add_inv_eq_one
  set q := p.conjExponent with hqdef
  have hp1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hqinv : 0 < q⁻¹ := by linarith
  have hq0 : 0 < q := inv_pos.mp hqinv
  have hqp : (p - 1) * q = p := by
    have h2 : q + p = p * q := by
      have hp' : p ≠ 0 := hp0.ne'
      have hq' : q ≠ 0 := hq0.ne'
      field_simp at hsum
      linarith
    linear_combination (-1 : ℝ) * h2
  set g : α → ℝ≥0∞ := fun a => min (∫⁻ b, F b a ∂ν) c with hg_def
  have hFa : ∀ a : α, Measurable (fun b : β => F b a) :=
    fun a => hF.comp (measurable_id.prodMk measurable_const)
  have hFm : ∀ b : β, Measurable (fun a : α => F b a) :=
    fun b => hF.comp (measurable_const.prodMk measurable_id)
  have hFs : Measurable (fun x : α × β => F x.2 x.1) := hF.comp measurable_swap
  have hI : Measurable (fun a : α => ∫⁻ b, F b a ∂ν) := measurable_lintegral_right ν hF
  have hgm : Measurable g := hI.min measurable_const
  show ∫⁻ a, g a ^ p ∂μ ≤ _
  -- pointwise: g^p ≤ I · g^{p-1}
  have hpt : ∀ a, g a ^ p ≤ (∫⁻ b, F b a ∂ν) * g a ^ (p - 1) := by
    intro a
    have h1 : g a ^ p = g a * g a ^ (p - 1) := by
      calc g a ^ p = g a ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
        _ = g a ^ (1 : ℝ) * g a ^ (p - 1) :=
            ENNReal.rpow_add_of_nonneg (1 : ℝ) (p - 1) zero_le_one (by linarith)
        _ = g a * g a ^ (p - 1) := by rw [ENNReal.rpow_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  set Jn := ∫⁻ a, g a ^ p ∂μ with hJn
  have hJfin : Jn ≠ ⊤ := by
    have hle : Jn ≤ ∫⁻ _a, c ^ p ∂μ :=
      lintegral_mono fun a => ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
    rw [lintegral_const] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hc)
      (measure_ne_top μ Set.univ)) hle
  have hJq : Jn ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq0.le) hJfin
  -- first step: Tonelli
  have hstep1 : Jn ≤ ∫⁻ b, ∫⁻ a, F b a * g a ^ (p - 1) ∂μ ∂ν := by
    calc Jn ≤ ∫⁻ a, (∫⁻ b, F b a ∂ν) * g a ^ (p - 1) ∂μ := lintegral_mono hpt
      _ = ∫⁻ a, ∫⁻ b, F b a * g a ^ (p - 1) ∂ν ∂μ :=
          lintegral_congr fun a => (lintegral_mul_const _ (hFa a)).symm
      _ = ∫⁻ b, ∫⁻ a, F b a * g a ^ (p - 1) ∂μ ∂ν :=
          lintegral_lintegral_swap (f := fun a b => F b a * g a ^ (p - 1))
            (hFs.mul ((hgm.pow_const _).comp measurable_fst)).aemeasurable
  -- Hölder in `a` for each `b`
  have hH : ∀ b : β, ∫⁻ a, F b a * g a ^ (p - 1) ∂μ
      ≤ (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) * Jn ^ (1 / q) := by
    intro b
    have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hFm b).aemeasurable
      ((hgm.pow_const (p - 1)).aemeasurable)
    have hpow : ∫⁻ a, (g a ^ (p - 1)) ^ q ∂μ = Jn :=
      lintegral_congr fun a => by rw [← ENNReal.rpow_mul, hqp]
    rw [hpow] at key
    exact key
  have hR : ∫⁻ b, ∫⁻ a, F b a * g a ^ (p - 1) ∂μ ∂ν
      ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) * Jn ^ (1 / q) := by
    calc ∫⁻ b, ∫⁻ a, F b a * g a ^ (p - 1) ∂μ ∂ν
        ≤ ∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) * Jn ^ (1 / q) ∂ν := lintegral_mono hH
      _ = (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) * Jn ^ (1 / q) :=
          lintegral_mul_const' _ _ hJq
  have hJ : Jn ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) * Jn ^ (1 / q) :=
    hstep1.trans hR
  -- splitting Jn = Jn^{1/p} Jn^{1/q}
  have hsplit : Jn = Jn ^ (1 / p) * Jn ^ (1 / q) := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (one_div_nonneg.mpr hp0.le)
      (one_div_nonneg.mpr hq0.le)]
    have h11 : 1 / p + 1 / q = 1 := by
      rw [one_div, one_div]
      exact hsum
    rw [h11, ENNReal.rpow_one]
  by_cases h0 : Jn ^ (1 / q) = 0
  · have hJ0 : Jn = 0 := by rw [hsplit, h0, mul_zero]
    rw [hJ0]
    exact zero_le
  · set R' := ∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν with hR'
    have h1 : Jn ^ (1 / p) * Jn ^ (1 / q) ≤ R' * Jn ^ (1 / q) := by
      rw [← hsplit]
      exact hJ
    have hA : Jn ^ (1 / p) ≤ R' := (ENNReal.mul_le_mul_iff_left h0 hJq).mp h1
    calc Jn = (Jn ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ R' ^ p := ENNReal.rpow_le_rpow hA hp0.le

/-- The truncated inequality on a `SigmaFinite` measure, by exhausting `μ` with `spanningSets`. -/
theorem minkowski_sigma_trunc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (ν : Measure β) [SFinite ν]
    {F : β → α → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {p : ℝ} (hp : 1 < p) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ∫⁻ a, (min (∫⁻ b, F b a ∂ν) c) ^ p ∂μ
      ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := by
  have hp0 : 0 < p := by linarith
  set f : α → ℝ≥0∞ := fun a => (min (∫⁻ b, F b a ∂ν) c) ^ p with hf_def
  show ∫⁻ a, f a ∂μ ≤ _
  have hfm : Measurable f :=
    ((measurable_lintegral_right ν hF).min measurable_const).pow_const p
  have hmono : Monotone (fun n : ℕ => (spanningSets μ n).indicator f) := by
    intro m n hmn a
    exact Set.indicator_le_indicator_of_subset (monotone_spanningSets μ hmn) (fun _ => zero_le) a
  have hpoint : ∀ a, f a = ⨆ n : ℕ, (spanningSets μ n).indicator f a := by
    intro a
    apply le_antisymm
    · have hmem : a ∈ ⋃ n : ℕ, spanningSets μ n := by
        rw [iUnion_spanningSets]
        exact Set.mem_univ a
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      exact le_iSup_of_le n (le_of_eq (Set.indicator_of_mem hn f).symm)
    · exact iSup_le fun n => Set.indicator_le_self' (fun _ _ => zero_le) a
  have hlin : ∫⁻ a, f a ∂μ = ⨆ n : ℕ, ∫⁻ a, (spanningSets μ n).indicator f a ∂μ := by
    calc ∫⁻ a, f a ∂μ = ∫⁻ a, ⨆ n : ℕ, (spanningSets μ n).indicator f a ∂μ :=
          lintegral_congr fun a => hpoint a
      _ = ⨆ n : ℕ, ∫⁻ a, (spanningSets μ n).indicator f a ∂μ :=
          lintegral_iSup (fun n => hfm.indicator (measurableSet_spanningSets μ n)) hmono
  have hbound : ∀ n : ℕ, ∫⁻ a, (spanningSets μ n).indicator f a ∂μ
      ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := by
    intro n
    rw [lintegral_indicator (measurableSet_spanningSets μ n)]
    haveI : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top μ n⟩
    refine le_trans (minkowski_trunc (μ.restrict (spanningSets μ n)) ν hF hp c hc) ?_
    apply ENNReal.rpow_le_rpow _ hp0.le
    apply lintegral_mono
    intro b
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hp0.le)
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  calc ∫⁻ a, f a ∂μ = ⨆ n : ℕ, ∫⁻ a, (spanningSets μ n).indicator f a ∂μ := hlin
    _ ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := iSup_le hbound

/-- **Minkowski's integral inequality (G0)** for `ℝ≥0∞`-valued functions, with `μ` σ-finite. -/
theorem minkowski_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SigmaFinite μ] [SFinite ν] {F : β → α → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, (∫⁻ b, F b a ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases hp.eq_or_lt with h1 | h1
  · subst h1
    simp only [ENNReal.rpow_one, div_one]
    exact le_of_eq (lintegral_lintegral_swap (f := fun a b => F b a)
      (hF.comp measurable_swap).aemeasurable)
  · have hp0 : 0 < p := by linarith
    have hmain : ∫⁻ a, (∫⁻ b, F b a ∂ν) ^ p ∂μ
        ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p := by
      have hmono : Monotone (fun m : ℕ => fun a : α =>
          (min (∫⁻ b, F b a ∂ν) (m : ℝ≥0∞)) ^ p) := by
        intro m n hmn a
        dsimp only
        exact ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hmn)) hp0.le
      calc ∫⁻ a, (∫⁻ b, F b a ∂ν) ^ p ∂μ
          = ∫⁻ a, ⨆ m : ℕ, (min (∫⁻ b, F b a ∂ν) (m : ℝ≥0∞)) ^ p ∂μ :=
            lintegral_congr fun a => rpow_eq_iSup_min_nat hp0
        _ = ⨆ m : ℕ, ∫⁻ a, (min (∫⁻ b, F b a ∂ν) (m : ℝ≥0∞)) ^ p ∂μ :=
            lintegral_iSup (fun m => ((measurable_lintegral_right ν hF).min measurable_const).pow_const p)
              hmono
        _ ≤ (∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p :=
            iSup_le fun m => minkowski_sigma_trunc μ ν hF h1 (m : ℝ≥0∞) (ENNReal.natCast_ne_top m)
    calc (∫⁻ a, (∫⁻ b, F b a ∂ν) ^ p ∂μ) ^ (1 / p)
        ≤ ((∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmain (one_div_nonneg.mpr hp0.le)
      _ = ∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end VPFPChaos
