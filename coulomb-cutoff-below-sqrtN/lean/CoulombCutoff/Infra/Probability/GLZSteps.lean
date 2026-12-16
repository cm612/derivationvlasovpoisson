module

public import CoulombCutoff.Infra.Probability.Norms
public import CoulombCutoff.Infra.Probability.MomentInequalities
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Probability.Independence.Basic

/-!
# Generic steps of the Giné--Latała--Zinn bound (node A.I6.4)

Steps of the proof of `eq:glz` of rev4 (R4.3.2) that hold for an arbitrary bounded kernel
(see `harness/notes/A.I6.4.md`):
* Step A (`glz_cond_rosenthal`): Rosenthal--Pinelis in the first sample, conditionally on an
  arbitrary second random element, integrated by Fubini--Minkowski;
* Step B (`glz_row_rosenthal`): the same with the roles of the variables exchanged;
* interpolation of the `L^q` quantities between the `L²` norm and the row/sup norms
  (`glz_interp_row`, `glz_interp_sup`) and Young's inequality (`glz_young_row`, `glz_young_sup`);
* the final arithmetic (`glz_assembly_arith`, `glz_normalize`).
The sum form of Rosenthal's inequality together with the interpolation replaces the maximal terms
of [GLZ, Thm 3.2] (their conversion inequality (2.6)); no `N^{1/q}` loss and no case split at
`q = log N` occur. All quantities are in `ℝ≥0∞`.
Main declarations: `glz_fiber_rosenthal`, `glz_cond_rosenthal`, `glz_row_rosenthal`,
`glz_assembly_arith`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u


/-- Measurability of `c ↦ H (f c) (g c)` for jointly measurable `H`. -/
theorem measurable_H_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {H : α → α → ℝ} (hm : Measurable (Function.uncurry H))
    {f g : γ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun c => H (f c) (g c)) :=
  hm.comp (hf.prodMk hg)

/-- Fibrewise `L^q` bounds integrate to a product bound (Fubini + Minkowski). -/
theorem eLpNorm_prod_le_of_fiber {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {ν₁ : Measure β} {ν₂ : Measure γ} [SFinite ν₁] [SFinite ν₂]
    (F : β × γ → ℝ) (hF : Measurable F) (q : ℝ) (hq : 1 ≤ q) (A B : γ → ℝ≥0∞)
    (hA : Measurable A) (hB : Measurable B)
    (h : ∀ y, eLpNorm (fun x => F (x, y)) (ENNReal.ofReal q) ν₁ ≤ A y + B y) :
    eLpNorm F (ENNReal.ofReal q) (ν₁.prod ν₂) ≤
      (∫⁻ y, A y ^ q ∂ν₂) ^ (1 / q) + (∫⁻ y, B y ^ q ∂ν₂) ^ (1 / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hnt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt, ENNReal.toReal_ofReal hq0.le,
    lintegral_prod_symm _ (by fun_prop)]
  swap
  · exact hF.aestronglyMeasurable
  refine le_trans ?_ (ENNReal.lintegral_Lp_add_le hA.aemeasurable hB.aemeasurable hq)
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine lintegral_mono fun y => ?_
  have := h y
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt, ENNReal.toReal_ofReal hq0.le] at this
  swap
  · exact (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have h2 := ENNReal.rpow_le_rpow this hq0.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at h2
  exact h2



/-- Constant pulls out of the `L^q` norm. -/
theorem lpn_const_mul {γ : Type*} [MeasurableSpace γ] {ν : Measure γ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : γ → ℝ≥0∞) (q : ℝ) (hq : 0 < q) :
    (∫⁻ y, (c * f y) ^ q ∂ν) ^ (1 / q) = c * (∫⁻ y, f y ^ q ∂ν) ^ (1 / q) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
    ENNReal.rpow_one]

/-- `L²` seminorm as a lintegral. -/
theorem eLpNorm_two_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp

/-- Rosenthal--Pinelis (sum form) for `∑_i φ(x_i)` with `x_i` i.i.d. `μ`. -/
theorem glz_fiber_rosenthal {C0 : ℝ}
    (hR : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (B : ℝ) (_ : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C0 *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)))
    {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ)
    (φ : α → ℝ) (hφ : Measurable φ) (hφc : ∫ z, φ z ∂μ = 0) (B : ℝ) (hφb : ∀ z, |φ z| ≤ B)
    (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun x : Fin N → α => ∑ i, φ (x i)) (ENNReal.ofReal q) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal C0 *
        (ENNReal.ofReal (Real.sqrt q) * (N * ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal q * (N * ∫⁻ z, ‖φ z‖ₑ ^ q ∂μ) ^ (1 / q)) := by
  have hint : ∀ (t : ℝ) (i : Fin N),
      ∫⁻ x : Fin N → α, ‖φ (x i)‖ₑ ^ t ∂(Measure.pi fun _ : Fin N => μ) =
        ∫⁻ z, ‖φ z‖ₑ ^ t ∂μ := by
    intro t i
    have := lintegral_map (μ := Measure.pi fun _ : Fin N => μ)
      (f := fun z => ‖φ z‖ₑ ^ t) (g := fun x : Fin N → α => x i)
      (by have := hφ.eNorm; fun_prop) (measurable_pi_apply i)
    rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq] at this
    exact this.symm
  have h := hR (Fin N → α) (Measure.pi fun _ => μ) N (fun i x => φ (x i))
    (fun i => hφ.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun _ => φ) (fun _ => hφ.aemeasurable))
    (fun i => by rw [integral_comp_eval hφ.aestronglyMeasurable]; exact hφc) B
    (fun i x => hφb (x i)) q hq
  simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- Rosenthal--Pinelis (sum form) for `∑_{i∈I} φ(x_i)`, `x_i` i.i.d. `μ`, `I ⊆ Fin N`. -/
theorem glz_fiber_rosenthal_sub {C0 : ℝ}
    (hR : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (B : ℝ) (_ : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C0 *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)))
    {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ)
    (I : Finset (Fin N))
    (φ : α → ℝ) (hφ : Measurable φ) (hφc : ∫ z, φ z ∂μ = 0) (B : ℝ) (hφb : ∀ z, |φ z| ≤ B)
    (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun x : Fin N → α => ∑ i ∈ I, φ (x i)) (ENNReal.ofReal q) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal C0 *
        (ENNReal.ofReal (Real.sqrt q) * (N * ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal q * (N * ∫⁻ z, ‖φ z‖ₑ ^ q ∂μ) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  classical
  set ξ : Fin N → (Fin N → α) → ℝ := fun i x => if i ∈ I then φ (x i) else 0 with hξ
  have hint : ∀ (t : ℝ), 0 < t → ∀ i : Fin N,
      ∫⁻ x : Fin N → α, ‖ξ i x‖ₑ ^ t ∂(Measure.pi fun _ : Fin N => μ) ≤
        ∫⁻ z, ‖φ z‖ₑ ^ t ∂μ := by
    intro t ht i
    by_cases hi : i ∈ I
    · have := lintegral_map (μ := Measure.pi fun _ : Fin N => μ)
        (f := fun z => ‖φ z‖ₑ ^ t) (g := fun x : Fin N → α => x i)
        (by have := hφ.eNorm; fun_prop) (measurable_pi_apply i)
      rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq] at this
      simp only [hξ, hi, ite_true]
      exact this.symm.le
    · simp [hξ, hi, ENNReal.zero_rpow_of_pos ht]
  have hind : iIndepFun ξ (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (X := fun i z => if i ∈ I then φ z else 0)
      (fun i => by by_cases hi : i ∈ I <;> simp [hi] <;> exact hφ.aemeasurable)
  have h := hR (Fin N → α) (Measure.pi fun _ => μ) N ξ
    (fun i => by
      by_cases hi : i ∈ I
      · simp only [hξ, hi, ite_true]; exact hφ.comp (measurable_pi_apply i)
      · simp [hξ, hi])
    hind
    (fun i => by
      by_cases hi : i ∈ I
      · simp only [hξ, hi, ite_true]; rw [integral_comp_eval hφ.aestronglyMeasurable]; exact hφc
      · simp [hξ, hi]) (max B 0)
    (fun i x => by
      by_cases hi : i ∈ I
      · simp only [hξ, hi, ite_true]; exact (hφb _).trans (le_max_left _ _)
      · simp [hξ, hi]) q hq
  have hsum : (fun x : Fin N → α => ∑ i, ξ i x) = fun x => ∑ i ∈ I, φ (x i) := by
    funext x; simp [hξ, Finset.sum_ite_mem]
  rw [hsum] at h
  refine h.trans ?_
  gcongr
  · calc (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun _ : Fin N => μ)) ≤
        ∑ _i : Fin N, ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ :=
          Finset.sum_le_sum fun i _ => hint 2 (by norm_num) i
      _ = _ := by simp
  · calc (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂(Measure.pi fun _ : Fin N => μ)) ≤
        ∑ _i : Fin N, ∫⁻ z, ‖φ z‖ₑ ^ q ∂μ :=
          Finset.sum_le_sum fun i _ => hint q hq0 i
      _ = _ := by simp

/-- Step A (conditional Rosenthal in the first sample): for `F` bounded, jointly measurable and
centred in its first variable for every value `w` of the second, and `I ⊆ Fin n`,
`‖∑_{i∈I} F(x_i, w)‖_{L^q(μ^{⊗n} ⊗ P)} ≤ C (√q √n ‖w ↦ ‖F(·,w)‖_{L²(μ)}‖_{L^q(P)}
  + q n^{1/q} ‖F‖_{L^q(μ ⊗ P)})`.
Proof: for each `w`, `glz_fiber_rosenthal` with `φ = 1_{i∈I} F(·, w)` (or `rosenthal_sum_moment`
directly with `ξ_i(x) = if i ∈ I then F(x_i,w) else 0`); then `eLpNorm_prod_le_of_fiber` and
`lpn_const_mul`, as in the proof of the former `glz_conditional_rosenthal`
(`harness/notes/A.I6.4-old-GLZ.lean.txt`). -/
theorem glz_cond_rosenthal :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (I : Finset (Fin n)) (F : α → Ω → ℝ) (_ : Measurable (Function.uncurry F))
      (B : ℝ) (_ : ∀ z w, |F z w| ≤ B) (_ : ∀ w, ∫ z, F z w ∂μ = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun p : (Fin n → α) × Ω => ∑ i ∈ I, F (p.1 i) p.2) (ENNReal.ofReal q)
          ((Measure.pi fun _ : Fin n => μ).prod P) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q * Real.sqrt n) *
              (∫⁻ w, eLpNorm (fun z => F z w) 2 μ ^ q ∂P) ^ (1 / q) +
            ENNReal.ofReal (q * (n : ℝ) ^ (1 / q)) *
              eLpNorm (fun p : α × Ω => F p.1 p.2) (ENNReal.ofReal q) (μ.prod P)) := by
  obtain ⟨C0, hC0, hR⟩ := rosenthal_sum_moment.{u}
  refine ⟨C0, hC0, ?_⟩
  intro α _ μ _ Ω _ P _ n I F hFm B hB hc q hq
  have hq0 : 0 < q := by linarith
  have hne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hnt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF1 : ∀ w : Ω, Measurable (fun z => F z w) := fun w =>
    hFm.comp (measurable_id.prodMk measurable_const)
  have hFswap : Measurable (fun p : Ω × α => F p.2 p.1) := hFm.comp measurable_swap
  have hSm : Measurable (fun p : (Fin n → α) × Ω => ∑ i ∈ I, F (p.1 i) p.2) :=
    Finset.measurable_sum _ fun i _ => by
      have hp : Measurable (fun p : (Fin n → α) × Ω => (p.1 i, p.2)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact hFm.comp hp
  set a : Ω → ℝ≥0∞ := fun w => eLpNorm (fun z => F z w) 2 μ with ha
  set b : Ω → ℝ≥0∞ := fun w => (∫⁻ z, ‖F z w‖ₑ ^ q ∂μ) ^ (1 / q) with hb
  have ha_eq : ∀ w, a w = (∫⁻ z, ‖F z w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun w =>
    eLpNorm_two_eq μ _ (hF1 w)
  have ham : Measurable a := by
    have : Measurable fun w : Ω => ∫⁻ z, ‖F z w‖ₑ ^ (2 : ℝ) ∂μ :=
      Measurable.lintegral_prod_right' (f := fun p : Ω × α => ‖F p.2 p.1‖ₑ ^ (2 : ℝ))
        (hFswap.eNorm.pow_const _)
    rw [show a = fun w => (∫⁻ z, ‖F z w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) from funext ha_eq]
    exact this.pow_const _
  have hbm : Measurable b := by
    have : Measurable fun w : Ω => ∫⁻ z, ‖F z w‖ₑ ^ q ∂μ :=
      Measurable.lintegral_prod_right' (f := fun p : Ω × α => ‖F p.2 p.1‖ₑ ^ q)
        (hFswap.eNorm.pow_const _)
    exact this.pow_const _
  have hsqrtN : ∀ c : ℝ≥0∞, ((n : ℝ≥0∞) * c) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt n) * c ^ (1 / 2 : ℝ) := by
    intro c
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have hqN : ∀ c : ℝ≥0∞, ((n : ℝ≥0∞) * c) ^ (1 / q) =
      ENNReal.ofReal ((n : ℝ) ^ (1 / q)) * c ^ (1 / q) := by
    intro c
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hfib : ∀ w, eLpNorm (fun x : Fin n → α => ∑ i ∈ I, F (x i) w) (ENNReal.ofReal q)
      (Measure.pi fun _ : Fin n => μ) ≤
      ENNReal.ofReal C0 * ENNReal.ofReal (Real.sqrt q * Real.sqrt n) * a w +
        ENNReal.ofReal C0 * ENNReal.ofReal (q * (n : ℝ) ^ (1 / q)) * b w := by
    intro w
    have h := glz_fiber_rosenthal_sub hR μ n I (fun z => F z w) (hF1 w) (hc w) B (fun z => hB z w) q hq
    refine h.trans (le_of_eq ?_)
    rw [hsqrtN, hqN, ← ha_eq w, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul hq0.le]
    simp only [hb]
    ring
  have hmain := eLpNorm_prod_le_of_fiber (ν₁ := Measure.pi fun _ : Fin n => μ) (ν₂ := P)
    (fun p : (Fin n → α) × Ω => ∑ i ∈ I, F (p.1 i) p.2) hSm q (by linarith)
    (fun w => ENNReal.ofReal C0 * ENNReal.ofReal (Real.sqrt q * Real.sqrt n) * a w)
    (fun w => ENNReal.ofReal C0 * ENNReal.ofReal (q * (n : ℝ) ^ (1 / q)) * b w)
    (ham.const_mul _) (hbm.const_mul _) hfib
  refine hmain.trans (le_of_eq ?_)
  rw [lpn_const_mul _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) _ _ hq0,
    lpn_const_mul _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) _ _ hq0]
  have hΨ : (∫⁻ w, b w ^ q ∂P) ^ (1 / q) =
      eLpNorm (fun p : α × Ω => F p.1 p.2) (ENNReal.ofReal q) (μ.prod P) := by
    have hm : Measurable (fun p : α × Ω => F p.1 p.2) := hFm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, lintegral_prod_symm _ (hm.eNorm.pow_const _).aemeasurable]
    congr 1
    refine lintegral_congr fun w => ?_
    simp only [hb]
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
  rw [hΨ]
  simp only [ha]
  ring

/-- Step B (Rosenthal in the second sample, for each fixed first variable): for `G` bounded,
jointly measurable, centred in its second variable, and `J ⊆ Fin n`,
`‖(z, y) ↦ ∑_{k∈J} G(z, y_k)‖_{L^q(μ ⊗ μ^{⊗n})} ≤ C (√q √n ‖z ↦ ‖G(z,·)‖_{L²}‖_{L^q(μ)}
  + q n^{1/q} ‖G‖_{L^q(μ⊗μ)})`.
Proof: `glz_cond_rosenthal` with `Ω = α`, `P = μ`, `F y z = G z y`, then `Prod.swap`
(`measurePreserving_swap`, `eLpNorm_comp_measurePreserving`). -/
theorem glz_row_rosenthal :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (n : ℕ) (J : Finset (Fin n)) (G : α → α → ℝ) (_ : Measurable (Function.uncurry G))
      (B : ℝ) (_ : ∀ z y, |G z y| ≤ B) (_ : ∀ z, ∫ y, G z y ∂μ = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun p : α × (Fin n → α) => ∑ k ∈ J, G p.1 (p.2 k)) (ENNReal.ofReal q)
          (μ.prod (Measure.pi fun _ : Fin n => μ)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q * Real.sqrt n) *
              (∫⁻ z, eLpNorm (fun y => G z y) 2 μ ^ q ∂μ) ^ (1 / q) +
            ENNReal.ofReal (q * (n : ℝ) ^ (1 / q)) *
              eLpNorm (fun p : α × α => G p.1 p.2) (ENNReal.ofReal q) (μ.prod μ)) := by
  obtain ⟨C, hC, hA⟩ := glz_cond_rosenthal.{u}
  refine ⟨C, hC, ?_⟩
  intro α _ μ _ n J G hGm B hB hc q hq
  have hsw : Measurable (fun p : α × α => G p.2 p.1) := hGm.comp measurable_swap
  have h := hA α μ α μ n J (fun y z => G z y) hsw B (fun y z => hB z y) hc q hq
  have e1 : eLpNorm (fun p : α × (Fin n → α) => ∑ k ∈ J, G p.1 (p.2 k)) (ENNReal.ofReal q)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) =
      eLpNorm (fun p : (Fin n → α) × α => ∑ k ∈ J, G p.2 (p.1 k)) (ENNReal.ofReal q)
        ((Measure.pi fun _ : Fin n => μ).prod μ) := by
    have hm : Measurable (fun p : (Fin n → α) × α => ∑ k ∈ J, G p.2 (p.1 k)) :=
      Finset.measurable_sum _ fun i _ => by
        have hp : Measurable (fun p : (Fin n → α) × α => (p.2, p.1 i)) :=
          measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
        exact hGm.comp hp
    exact eLpNorm_comp_measurePreserving (g := fun p : (Fin n → α) × α => ∑ k ∈ J, G p.2 (p.1 k))
      hm.aestronglyMeasurable (Measure.measurePreserving_swap (μ := μ)
        (ν := Measure.pi fun _ : Fin n => μ))
  have e2 : eLpNorm (fun p : α × α => G p.2 p.1) (ENNReal.ofReal q) (μ.prod μ) =
      eLpNorm (fun p : α × α => G p.1 p.2) (ENNReal.ofReal q) (μ.prod μ) :=
    eLpNorm_comp_measurePreserving (g := fun p : α × α => G p.1 p.2) hGm.aestronglyMeasurable
      (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  rw [e1]
  simpa only [e2] using h

/-- Interpolation of the row moment: `(∫ ‖G(z,·)‖₂^q dμ(z))^{1/q} ≤ ‖G‖_row^{1-2/q} ‖G‖₂^{2/q}`
(pointwise `‖G(z,·)‖₂^q ≤ ‖G‖_row^{q-2} ‖G(z,·)‖₂²`, then Tonelli `∫ ‖G(z,·)‖₂² = ‖G‖₂²`). -/
theorem glz_interp_row {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (G : α → α → ℝ) (hG : Measurable (Function.uncurry G)) {q : ℝ} (hq : 2 ≤ q) :
    (∫⁻ z, eLpNorm (fun y => G z y) 2 μ ^ q ∂μ) ^ (1 / q) ≤
      rowNorm μ G ^ (1 - 2 / q) * HNorm2 μ G ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have hGm1 : ∀ z, Measurable (fun y => G z y) := fun z =>
    hG.comp (measurable_const.prodMk measurable_id)
  have hpm : Measurable fun p : α × α => ‖G p.1 p.2‖ₑ ^ (2 : ℝ) := hG.eNorm.pow_const _
  set e : α → ℝ≥0∞ := fun z => eLpNorm (fun y => G z y) 2 μ with he
  have he2 : ∀ z, e z ^ (2 : ℝ) = ∫⁻ y, ‖G z y‖ₑ ^ (2 : ℝ) ∂μ := by
    intro z
    simp only [he]
    rw [eLpNorm_two_eq μ _ (hGm1 z), ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hh2 : HNorm2 μ G ^ (2 : ℝ) = ∫⁻ z, e z ^ (2 : ℝ) ∂μ := by
    unfold HNorm2
    rw [eLpNorm_two_eq _ (fun p : α × α => G p.1 p.2) hG, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [lintegral_prod (fun p : α × α => ‖G p.1 p.2‖ₑ ^ (2 : ℝ)) hpm.aemeasurable]
    simp_rw [he2]
  have hem : Measurable fun z => e z ^ (2 : ℝ) := by
    simp_rw [he2]; exact Measurable.lintegral_prod_right' (f := fun p : α × α => ‖G p.1 p.2‖ₑ ^ (2 : ℝ)) hpm
  have hle : ∀ z, e z ≤ rowNorm μ G := fun z => le_iSup (fun z => eLpNorm (fun z' => G z z') 2 μ) z
  have hpt : ∀ z, e z ^ q ≤ rowNorm μ G ^ (q - 2) * e z ^ (2 : ℝ) := by
    intro z
    have : e z ^ q = e z ^ (q - 2) * e z ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; congr 1; ring
    rw [this]
    gcongr
    exact hle z
  have h1 : ∫⁻ z, e z ^ q ∂μ ≤ rowNorm μ G ^ (q - 2) * HNorm2 μ G ^ (2 : ℝ) := by
    rw [hh2, ← lintegral_const_mul'' _ hem.aemeasurable]
    exact lintegral_mono hpt
  calc (∫⁻ z, e z ^ q ∂μ) ^ (1 / q) ≤ (rowNorm μ G ^ (q - 2) * HNorm2 μ G ^ (2 : ℝ)) ^ (1 / q) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · field_simp
        · field_simp

/-- Interpolation of the `L^q(μ⊗μ)` norm: `‖G‖_q ≤ ‖G‖_∞^{1-2/q} ‖G‖₂^{2/q}`
(pointwise `|G|^q ≤ ‖G‖_∞^{q-2} |G|²`). -/
theorem glz_interp_sup {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (G : α → α → ℝ) (hG : Measurable (Function.uncurry G)) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun p : α × α => G p.1 p.2) (ENNReal.ofReal q) (μ.prod μ) ≤
      supNorm G ^ (1 - 2 / q) * HNorm2 μ G ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have hne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hnt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGm : Measurable fun p : α × α => G p.1 p.2 := hG
  have hpm : Measurable fun p : α × α => ‖G p.1 p.2‖ₑ ^ (2 : ℝ) := hG.eNorm.pow_const _
  have hh2 : HNorm2 μ G ^ (2 : ℝ) = ∫⁻ p, ‖G p.1 p.2‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
    unfold HNorm2
    rw [eLpNorm_two_eq _ (fun p : α × α => G p.1 p.2) hG, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hle : ∀ p : α × α, ‖G p.1 p.2‖ₑ ≤ supNorm G := fun p =>
    le_iSup₂_of_le p.1 p.2 le_rfl
  have hpt : ∀ p : α × α, ‖G p.1 p.2‖ₑ ^ q ≤ supNorm G ^ (q - 2) * ‖G p.1 p.2‖ₑ ^ (2 : ℝ) := by
    intro p
    have : ‖G p.1 p.2‖ₑ ^ q = ‖G p.1 p.2‖ₑ ^ (q - 2) * ‖G p.1 p.2‖ₑ ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; congr 1; ring
    rw [this]
    gcongr
    exact hle p
  have h1 : ∫⁻ p, ‖G p.1 p.2‖ₑ ^ q ∂(μ.prod μ) ≤ supNorm G ^ (q - 2) * HNorm2 μ G ^ (2 : ℝ) := by
    rw [hh2, ← lintegral_const_mul'' _ hpm.aemeasurable]
    exact lintegral_mono hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt hGm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ p, ‖G p.1 p.2‖ₑ ^ q ∂(μ.prod μ)) ^ (1 / q) ≤ (supNorm G ^ (q - 2) * HNorm2 μ G ^ (2 : ℝ)) ^ (1 / q) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · field_simp
        · field_simp

/-- Weighted AM-GM in `ℝ≥0∞`: `a^{1-2/q} b^{2/q} ≤ a + b`. -/
theorem glz_young_aux {q : ℝ} (hq : 2 ≤ q) (a b : ℝ≥0∞) :
    a ^ (1 - 2 / q) * b ^ (2 / q) ≤ a + b := by
  have hq0 : 0 < q := by linarith
  have hθ : 2 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  have hθ0 : 0 ≤ 2 / q := by positivity
  have h1 : 0 ≤ 1 - 2 / q := by linarith
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  have h := ENNReal.geom_mean_le_arith_mean2_weighted (w₁ := (1 - 2 / q).toNNReal)
    (w₂ := (2 / q).toNNReal) a b (by
      rw [← NNReal.coe_inj]; simp [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ hθ0])
  rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ hθ0] at h
  refine h.trans ?_
  gcongr
  · calc ((1 - 2 / q).toNNReal : ℝ≥0∞) * a ≤ 1 * a := by
          gcongr; rw [ENNReal.coe_le_one_iff]; exact Real.toNNReal_le_one.2 (by linarith)
      _ = a := one_mul a
  · calc ((2 / q).toNNReal : ℝ≥0∞) * b ≤ 1 * b := by
          gcongr; rw [ENNReal.coe_le_one_iff]; exact Real.toNNReal_le_one.2 hθ
      _ = b := one_mul b

/-- `log q ≤ q / e`. -/
theorem glz_log_le_div_e {q : ℝ} (hq0 : 0 < q) : Real.log q ≤ q / Real.exp 1 := by
  have := Real.log_le_sub_one_of_pos (x := q / Real.exp 1) (by positivity)
  rw [Real.log_div hq0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  linarith

/-- `q^{c/q} ≤ exp (c/e)`. -/
theorem glz_qpow_exp_le {q : ℝ} (hq : 2 ≤ q) (c : ℝ) (hc : 0 ≤ c) :
    q ^ (c / q) ≤ Real.exp (c / Real.exp 1) := by
  have hq0 : 0 < q := by linarith
  rw [Real.rpow_def_of_pos hq0]
  refine Real.exp_le_exp.2 ?_
  have := glz_log_le_div_e hq0
  calc Real.log q * (c / q) ≤ q / Real.exp 1 * (c / q) := by gcongr
    _ = c / Real.exp 1 := by field_simp

/-- `q^{2/q} ≤ 3` for `q ≥ 2`. -/
theorem glz_qpow2_le {q : ℝ} (hq : 2 ≤ q) : q ^ (2 / q) ≤ 3 := by
  refine (glz_qpow_exp_le hq 2 (by norm_num)).trans ?_
  have he := Real.exp_one_gt_d9
  have : 2 / Real.exp 1 ≤ Real.log 3 := by
    have h3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
  calc Real.exp (2 / Real.exp 1) ≤ Real.exp (Real.log 3) := Real.exp_le_exp.2 this
    _ = 3 := Real.exp_log (by norm_num)

/-- `q^{3/q} ≤ 4` for `q ≥ 2`. -/
theorem glz_qpow3_le {q : ℝ} (hq : 2 ≤ q) : q ^ (3 / q) ≤ 4 := by
  refine (glz_qpow_exp_le hq 3 (by norm_num)).trans ?_
  have he := Real.exp_one_gt_d9
  have h2 := Real.log_two_gt_d9
  have : 3 / Real.exp 1 ≤ Real.log 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [div_le_iff₀ (Real.exp_pos 1), h4]; nlinarith
  calc Real.exp (3 / Real.exp 1) ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 this
    _ = 4 := Real.exp_log (by norm_num)

/-- Young step shared by `glz_young_row` and `glz_young_sup`. -/
theorem glz_young_core {q : ℝ} (hq : 2 ≤ q) {P K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : P ≤ K * (a ^ (1 - 2 / q) * b ^ (2 / q))) (R h : ℝ≥0∞) :
    ENNReal.ofReal P * (R ^ (1 - 2 / q) * h ^ (2 / q)) ≤
      ENNReal.ofReal K * (ENNReal.ofReal a * R + ENNReal.ofReal b * h) := by
  have hq0 : 0 < q := by linarith
  have hθ : 2 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  have h1 : 0 ≤ 1 - 2 / q := by linarith
  have h2 : 0 ≤ 2 / q := by positivity
  calc ENNReal.ofReal P * (R ^ (1 - 2 / q) * h ^ (2 / q))
      ≤ ENNReal.ofReal (K * (a ^ (1 - 2 / q) * b ^ (2 / q))) * (R ^ (1 - 2 / q) * h ^ (2 / q)) := by
        gcongr
    _ = ENNReal.ofReal K * ((ENNReal.ofReal a * R) ^ (1 - 2 / q) * (ENNReal.ofReal b * h) ^ (2 / q)) := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ h1, ENNReal.mul_rpow_of_nonneg _ _ h2,
          ENNReal.ofReal_rpow_of_nonneg ha h1, ENNReal.ofReal_rpow_of_nonneg hb h2]
        ring
    _ ≤ _ := by gcongr; exact glz_young_aux hq _ _

/-- Exponent bookkeeping for `glz_young_row`. -/
theorem glz_row_id {q : ℝ} (hq : 2 ≤ q) {N : ℝ} (hN : 0 < N) :
    q ^ (2 / q) * ((q ^ (3 / 2 : ℝ) * Real.sqrt N) ^ (1 - 2 / q) * (Real.sqrt q * N) ^ (2 / q)) =
      (q * N ^ (1 / q)) * (Real.sqrt q * Real.sqrt N) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_rpow hq0, Real.log_rpow hN, Real.log_rpow (by positivity : 0 < q ^ (3 / 2 : ℝ) * Real.sqrt N),
    Real.log_rpow (by positivity : 0 < Real.sqrt q * N), Real.log_sqrt hq0.le, Real.log_sqrt hN.le,
    Real.log_rpow hq0, Real.log_mul (by positivity : q ^ (3 / 2 : ℝ) ≠ 0) hsN.ne',
    Real.log_mul hs.ne' hN.ne']
  field_simp
  ring

/-- Exponent bookkeeping for `glz_young_sup`. -/
theorem glz_sup_id {q : ℝ} (hq : 2 ≤ q) {N : ℝ} (hN : 0 < N) :
    q ^ (3 / q) * ((q ^ 2) ^ (1 - 2 / q) * (Real.sqrt q * N) ^ (2 / q)) =
      (q * N ^ (1 / q)) * (q * N ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_rpow hq0, Real.log_rpow hN, Real.log_rpow (by positivity : 0 < q ^ 2),
    Real.log_rpow (by positivity : 0 < Real.sqrt q * N), Real.log_sqrt hq0.le, Real.log_pow,
    Real.log_mul hs.ne' hN.ne']
  field_simp
  ring

/-- Young for the row term: with `a = q^{3/2} √N R`, `b = √q N h`, the left side equals
`q^{2/q} a^{1-2/q} b^{2/q} ≤ q^{2/q} (a + b)` and `q^{2/q} ≤ e^{2/e} < 3`. -/
theorem glz_young_row {q : ℝ} (hq : 2 ≤ q) (N : ℕ) (R h : ℝ≥0∞) :
    ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) *
        (R ^ (1 - 2 / q) * h ^ (2 / q)) ≤
      3 * (ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R +
        ENNReal.ofReal (Real.sqrt q * N) * h) := by
  have hq0 : 0 < q := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 ≤ 1 - 2 / q := by
    have : 2 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  have := glz_young_core hq (P := (q * (N : ℝ) ^ (1 / q)) * (Real.sqrt q * Real.sqrt N)) (K := 3)
    (a := q ^ (3 / 2 : ℝ) * Real.sqrt N) (b := Real.sqrt q * N) (by norm_num) (by positivity)
    (by positivity) (by
      rw [← glz_row_id hq hN0]
      have := glz_qpow2_le hq
      have hp : 0 ≤ (q ^ (3 / 2 : ℝ) * Real.sqrt N) ^ (1 - 2 / q) * (Real.sqrt q * N) ^ (2 / q) := by
        positivity
      nlinarith) R h
  simpa using this

/-- Young for the sup term: with `a = q² A`, `b = √q N h`, the left side equals
`q^{3/q} a^{1-2/q} b^{2/q} ≤ q^{3/q} (a + b)` and `q^{3/q} ≤ e^{3/e} < 4`. -/
theorem glz_young_sup {q : ℝ} (hq : 2 ≤ q) (N : ℕ) (A h : ℝ≥0∞) :
    ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) *
        (A ^ (1 - 2 / q) * h ^ (2 / q)) ≤
      4 * (ENNReal.ofReal (q ^ 2) * A + ENNReal.ofReal (Real.sqrt q * N) * h) := by
  have hq0 : 0 < q := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : (0 : ℝ) ^ (1 / q) = 0 := Real.zero_rpow (by positivity)
    simp only [Nat.cast_zero, this, mul_zero, ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← ENNReal.ofReal_mul (by positivity)]
  have := glz_young_core hq (P := (q * (N : ℝ) ^ (1 / q)) * (q * (N : ℝ) ^ (1 / q))) (K := 4)
    (a := q ^ 2) (b := Real.sqrt q * N) (by norm_num) (by positivity)
    (by positivity) (by
      rw [← glz_sup_id hq hN0]
      have := glz_qpow3_le hq
      have hp : 0 ≤ (q ^ 2) ^ (1 - 2 / q) * (Real.sqrt q * N) ^ (2 / q) := by positivity
      nlinarith) A h
  simpa using this

/-- Final arithmetic for the unnormalised decoupled sum `T`: combines Step A (`hA`), Step B
(`hB`), the interpolations (`hC1`, `hC2`) and the column moment bound (`hD`), using
`glz_young_row` and `glz_young_sup`; the constant is `cA (cD + 7 cB)`. -/
theorem glz_assembly_arith {q : ℝ} (hq : 2 ≤ q) (N : ℕ) {cA cB cD : ℝ} (hcA : 0 ≤ cA)
    (hcB : 0 ≤ cB) (hcD : 0 ≤ cD) (T Z Φ Rq Hq h o R A : ℝ≥0∞)
    (hA : T ≤ ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * Z +
      ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * Φ))
    (hB : Φ ≤ ENNReal.ofReal cB * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * Rq +
      ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * Hq))
    (hC1 : Rq ≤ R ^ (1 - 2 / q) * h ^ (2 / q)) (hC2 : Hq ≤ A ^ (1 - 2 / q) * h ^ (2 / q))
    (hD : Z ≤ ENNReal.ofReal cD * (ENNReal.ofReal (Real.sqrt N) * h +
      ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o + ENNReal.ofReal q * R)) :
    T ≤ ENNReal.ofReal (cA * (cD + 7 * cB)) *
      (ENNReal.ofReal (Real.sqrt q * N) * h + ENNReal.ofReal (q * N) * o +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R + ENNReal.ofReal (q ^ 2) * A) := by
  have hq0 : 0 < q := by linarith
  have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hsq' : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have i1 : ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal (Real.sqrt N) =
      ENNReal.ofReal (Real.sqrt q * N) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [mul_assoc, hsq]
  have i2 : ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) =
      ENNReal.ofReal (q * N) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    calc Real.sqrt q * Real.sqrt N * (Real.sqrt q * Real.sqrt N)
        = (Real.sqrt q * Real.sqrt q) * (Real.sqrt N * Real.sqrt N) := by ring
      _ = q * N := by rw [hsq, hsq']
  have i3 : ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * ENNReal.ofReal q =
      ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have : q ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [this]; ring
  set s := ENNReal.ofReal (Real.sqrt q * Real.sqrt N) with hs
  set m := ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) with hm
  set X := R ^ (1 - 2 / q) * h ^ (2 / q) with hX
  set Y := A ^ (1 - 2 / q) * h ^ (2 / q) with hY
  have hΦ : Φ ≤ ENNReal.ofReal cB * (s * X + m * Y) :=
    hB.trans (by gcongr)
  have hmΦ : m * Φ ≤ ENNReal.ofReal cB * (3 * (ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R +
        ENNReal.ofReal (Real.sqrt q * N) * h) +
      4 * (ENNReal.ofReal (q ^ 2) * A + ENNReal.ofReal (Real.sqrt q * N) * h)) := by
    calc m * Φ ≤ m * (ENNReal.ofReal cB * (s * X + m * Y)) := by gcongr
      _ = ENNReal.ofReal cB * (m * s * X + m * m * Y) := by ring
      _ ≤ _ := by
        gcongr ENNReal.ofReal cB * (?_ + ?_)
        · exact glz_young_row hq N R h
        · exact glz_young_sup hq N A h
  have hsZ : s * Z ≤ ENNReal.ofReal cD * (ENNReal.ofReal (Real.sqrt q * N) * h +
      ENNReal.ofReal (q * N) * o + ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R) := by
    calc s * Z ≤ s * (ENNReal.ofReal cD * (ENNReal.ofReal (Real.sqrt N) * h +
          s * o + ENNReal.ofReal q * R)) := by gcongr
      _ = ENNReal.ofReal cD * ((s * ENNReal.ofReal (Real.sqrt N)) * h + (s * s) * o +
          (s * ENNReal.ofReal q) * R) := by ring
      _ = _ := by rw [i1, i2, i3]
  set x1 := ENNReal.ofReal (Real.sqrt q * N) * h
  set x2 := ENNReal.ofReal (q * N) * o
  set x3 := ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R
  set x4 := ENNReal.ofReal (q ^ 2) * A
  have hb7 : 3 * (x3 + x1) + 4 * (x4 + x1) ≤ 7 * (x1 + x2 + x3 + x4) := by
    have a1 : 3 * x3 ≤ 7 * x3 := by gcongr; norm_num
    have a2 : 4 * x4 ≤ 7 * x4 := by gcongr; norm_num
    calc 3 * (x3 + x1) + 4 * (x4 + x1) = 7 * x1 + 3 * x3 + 4 * x4 := by ring
      _ ≤ 7 * x1 + 7 * x3 + 7 * x4 := by gcongr
      _ ≤ 7 * (x1 + x2 + x3 + x4) := by
        rw [mul_add, mul_add, mul_add]
        calc 7 * x1 + 7 * x3 + 7 * x4 ≤ 7 * x1 + 7 * x2 + 7 * x3 + 7 * x4 := by
              rw [add_assoc (7 * x1 + 7 * x2), add_assoc, add_assoc]
              ring_nf; exact le_self_add
          _ = _ := by ring
  have hD7 : x1 + x2 + x3 ≤ x1 + x2 + x3 + x4 := le_self_add
  calc T ≤ ENNReal.ofReal cA * (s * Z + m * Φ) := hA
    _ ≤ ENNReal.ofReal cA * (ENNReal.ofReal cD * (x1 + x2 + x3) +
        ENNReal.ofReal cB * (3 * (x3 + x1) + 4 * (x4 + x1))) := by
        gcongr
    _ ≤ ENNReal.ofReal cA * (ENNReal.ofReal cD * (x1 + x2 + x3 + x4) +
        ENNReal.ofReal cB * (7 * (x1 + x2 + x3 + x4))) := by gcongr
    _ = _ := by
      have h7 : (7 : ℝ≥0∞) = ENNReal.ofReal 7 := by simp
      rw [ENNReal.ofReal_mul hcA, ENNReal.ofReal_add hcD (by positivity),
        ENNReal.ofReal_mul (by norm_num), ← h7]
      ring

/-- Normalisation by `N⁻¹` (`eLpNorm_const_smul`; `N⁻¹ √q N = √q`, `N⁻¹ q N = q`,
`N⁻¹ q^{3/2} √N = q^{3/2}/√N`, `N⁻¹ q² = q²/N`). -/
theorem glz_normalize {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) {q : ℝ}
    (hq : 2 ≤ q) {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (h o R A : ℝ≥0∞)
    (hf : eLpNorm f (ENNReal.ofReal q) ν ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (Real.sqrt q * N) * h + ENNReal.ofReal (q * N) * o +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R + ENNReal.ofReal (q ^ 2) * A)) :
    eLpNorm (fun x => (N : ℝ)⁻¹ * f x) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (Real.sqrt q) * h + ENNReal.ofReal q * o +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * R + ENNReal.ofReal (q ^ 2 / N) * A) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 < q := by linarith
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have e : (fun x => (N : ℝ)⁻¹ * f x) = (N : ℝ)⁻¹ • f := rfl
  rw [e, eLpNorm_const_smul]
  have hn : ‖(N : ℝ)⁻¹‖ₑ = ENNReal.ofReal (N : ℝ)⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by positivity)]
  rw [hn]
  refine (mul_le_mul_right hf _).trans (le_of_eq ?_)
  have e1 : ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (Real.sqrt q * N) = ENNReal.ofReal (Real.sqrt q) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have e2 : ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (q * N) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have e3 : ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) = ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    field_simp
    linear_combination hsq
  have e4 : ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (q ^ 2) = ENNReal.ofReal (q ^ 2 / N) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  rw [← e1, ← e2, ← e3, ← e4]
  ring

end CoulombCutoff
