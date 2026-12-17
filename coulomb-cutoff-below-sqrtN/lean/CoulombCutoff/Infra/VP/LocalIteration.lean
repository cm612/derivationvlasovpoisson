module

public import CoulombCutoff.Infra.VP.LocalClass
public import CoulombCutoff.Infra.VP.SolutionOn
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Local existence (A.I5.2): the iteration, its limit, regularity of the limit

Part of the decomposition of A.I5.2 (route in `harness/notes/A.I5.md`). Iteration on densities:
`f₀ = f_in`, `f_{n+1}(t) = f_in ∘ φⁿ_{0, clamp t}` with `φⁿ` the characteristics of `E[fⁿ]`. The
class `IsLEClass` is invariant for a time `δ = δ(ω, A, c)` (`exists_leConstants`: the Hölder
exponent and constant of the flow depend only on the log-Lipschitz constant of the field, i.e. on
`ω, A, c`; A.I4's Osgood argument `characteristic_holder_of_logLipschitz`). Convergence: the field
differences satisfy a Volterra inequality `aₙ₊₁(t) ≤ Λ' |∫₀ᵗ aₙ|` (`timedepFlow_sub_le`,
`selfField_sub_le_of_flow_sub`), so `aₙ ≤ K (Λ'|t|)ⁿ/n!` (`integral_pow_abs_div_factorial`), with
no smallness condition depending on `∇ log f_in`. The limit is a fixed point
(`exists_leFixedPoint`) and a classical solution (`IsLEClass.isClassicalVPSolutionOn`).

Main declarations: `exists_leConstants`, `selfField_sub_le_of_flow_sub`,
`integral_pow_abs_div_factorial`, `IsLEClass.of_tendstoUniformly`, `exists_leFixedPoint`,
`IsLEClass.isClassicalVPSolutionOn`, `IsLEClass.grad_log_bdd`, `vp_local_existence_uniform`.
Auxiliary: `clampLE_mem`, `clampLE_clampLE`, `continuous_clampLE`, `abs_clampLE_le`,
`abs_sub_le_mul_exp_of_abs_log_sub_le`, `le_mul_exp_of_abs_log_sub_le`, `norm_vlasovField_sub`.

Route details. The uniform limit of the maps `ψₙ τ = φⁿ_{0, clamp τ}` is written as the
telescoping series `ψ₀ + ∑ (ψₙ₊₁ - ψₙ)` (Weierstrass M-test `tendstoUniformly_tsum_nat`); the mass
of the limit is squeezed between `e^{∓B₁ε}` and `ε → 0⁺`. The bound on `∇ log f_t` uses that
`log f_t = log f_in ∘ φ_{0,τ}` is Lipschitz (Gronwall `timedep_dist_le` for `φ_{0,τ}`) and
`norm_fderiv_le_of_lipschitz`, not the chain rule.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- `clampLE δ t ∈ [-δ, δ]` for `δ ≥ 0`. -/
theorem clampLE_mem {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : clampLE δ t ∈ Icc (-δ) δ :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `clampLE δ` is idempotent. -/
theorem clampLE_clampLE (δ t : ℝ) : clampLE δ (clampLE δ t) = clampLE δ t := by
  unfold clampLE
  rcases le_total 0 δ with hδ | hδ
  · have h1 : -δ ≤ max (-δ) (min δ t) := le_max_left _ _
    have h2 : max (-δ) (min δ t) ≤ δ := max_le (by linarith) (min_le_left _ _)
    rw [min_eq_right h2, max_eq_right h1]
  · have h3 : min δ (max (-δ) (min δ t)) ≤ -δ := (min_le_left _ _).trans (by linarith)
    have h4 : min δ t ≤ -δ := (min_le_left _ _).trans (by linarith)
    rw [max_eq_left h3, max_eq_left h4]

/-- `clampLE δ` is continuous. -/
theorem continuous_clampLE (δ : ℝ) : Continuous (clampLE δ) := by
  unfold clampLE; fun_prop

/-- Invariance of the class under one iteration step (P7, M, ~150 lines), with `δ, α, Cφ`
depending only on `ω, A, c`. Hint: `R, L₀` from `IsLEClass.selfField_bounds`; `δ = 1 / R`;
`(α, Cφ)` from `characteristic_holder_of_logLipschitz R L₀ (2δ)` (take `max Cφ 1`), `a = -δ`,
`b = δ`. For `f' t z = f_in (φ 0 (clampLE δ t) z)`: tail since `|V(τ; 0, w) - w_v| ≤ R |τ| ≤ 1`
(velocity equation, `norm_image_sub_le_of_norm_deriv_le_segment'`) and `φ τ 0 (φ 0 τ z) = z`;
mass and integrability by Liouville (`MeasurePreserving.integral_comp`, `integrable_comp_emb`);
continuity from the joint continuity of `φ`; log-Hölder: `log f_in` is `B₁`-Lipschitz
(`Convex.norm_image_sub_le_of_norm_fderiv_le`) and `φ 0 τ` is `α`-Hölder with `Cφ`. -/
theorem exists_leConstants {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α Cφ : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ 1 ≤ Cφ ∧
      ∀ (fin : Phase → ℝ) (B₁ H₀ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsLocalDatum A c fin → (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁) →
      IsLEClass δ A c H₀ α f → IsVlasovCharacteristic ω f φ →
      (∀ s t r z, φ s t (φ t r z) = φ s r z) →
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) →
      (∀ s t, MeasurePreserving (φ s t) volume volume) →
      IsLEClass δ A c (B₁ * Cφ) α (fun t z => fin (φ 0 (clampLE δ t) z)) := by
  obtain ⟨R, L₀, hR, hL₀, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  set δ := 1 / R with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨α, C, hα0, hα1, hC0, hH⟩ := characteristic_holder_of_logLipschitz R L₀ (2 * δ)
  refine ⟨δ, α, max C 1, hδ0, hα0, hα1, le_max_right _ _,
    fun fin B₁ H₀ f φ hfin hB₁ hf hφ hgrp hφc hmp => ?_⟩
  obtain ⟨K₁, -, hK⟩ := hB α H₀ hα0 hα1
  have hER : ∀ τ x, ‖selfField ω f τ x‖ ≤ R := fun τ x => (hK δ f hf τ).1 x
  have hA : 0 < A := hf.tail_const_pos
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hτ := clampLE_mem hδ0.le
  refine ⟨fun t => ?_, ?_, fun t z => hfin.pos _, fun t z => ?_, fun t => ?_, fun t => ?_,
    fun t z z' hzz => ?_⟩
  · funext z; rw [clampLE_clampLE]
  · exact hfin.contDiff.continuous.comp (hφc.comp (continuous_const.prodMk
      (((continuous_clampLE δ).comp continuous_fst).prodMk continuous_snd)))
  · set τ := clampLE δ t with hτdef
    have hvel : ‖(φ 0 τ z).2 - z.2‖ ≤ 1 := by
      have hd : ∀ r ∈ (univ : Set ℝ), HasDerivWithinAt (fun r => (φ r τ z).2)
          (selfField ω f r (φ r τ z).1) univ r := fun r _ => by
        have h : HasDerivAt (fun r => (φ r τ z).2) (selfField ω f r (φ r τ z).1) r :=
          (hφ.deriv τ z r).snd
        exact h.hasDerivWithinAt
      have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd (fun r _ => hER r _) (mem_univ τ) (mem_univ 0)
      simp only [hφ.self] at this
      refine this.trans ?_
      rw [zero_sub, norm_neg, Real.norm_eq_abs]
      have : |τ| ≤ δ := abs_le.2 ⟨(hτ t).1, (hτ t).2⟩
      calc R * |τ| ≤ R * δ := mul_le_mul_of_nonneg_left this hR.le
        _ = 1 := by rw [hδ]; field_simp
    refine (hfin.le_exp _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le)
    have h1 := norm_sub_norm_le z.2 (φ 0 τ z).2
    rw [norm_sub_rev] at h1
    have : max 0 (‖z.2‖ - 1) ≤ ‖(φ 0 τ z).2‖ := max_le (norm_nonneg _) (by linarith)
    nlinarith
  · exact (hmp 0 (clampLE δ t)).integrable_comp_of_integrable hfin.integrable
  · have hm := (hmp 0 (clampLE δ t)).map_eq
    have := integral_map (μ := volume) (hmp 0 (clampLE δ t)).measurable.aemeasurable (f := fin)
      (by rw [hm]; exact hfin.contDiff.continuous.aestronglyMeasurable)
    rw [hm] at this
    rw [← this]; exact hfin.integral_eq_one
  · set τ := clampLE δ t with hτdef
    have hdiff : ∀ z, DifferentiableAt ℝ (fun z => Real.log (fin z)) z := fun z =>
      ((hfin.contDiff.differentiable one_ne_zero) z).log (hfin.pos z).ne'
    have hlip := (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) (fun z _ => hB₁ z) (mem_univ (φ 0 τ z')) (mem_univ (φ 0 τ z))
    have hhold := hH ω f φ hφ (fun s t z => by rw [hgrp, hφ.self]) (-δ) δ (by linarith)
      (fun τ _ x => hER τ x) (fun τ _ x y => (hK δ f hf τ).2.1 x y) 0
      ⟨by linarith, by linarith⟩ τ (hτ t) z z' hzz
    rw [← Real.norm_eq_abs]
    calc _ ≤ B₁ * ‖φ 0 τ z - φ 0 τ z'‖ := hlip
      _ ≤ B₁ * (C * ‖z - z'‖ ^ α) := mul_le_mul_of_nonneg_left hhold hB0
      _ ≤ B₁ * max C 1 * ‖z - z'‖ ^ α := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hB0)
          (Real.rpow_nonneg (norm_nonneg _) _)

/-- If `|log a - log b| ≤ s` for `a, b > 0`, then `|a - b| ≤ a s e^s`
(`|1 - e^d| ≤ e^{|d|} - 1 ≤ |d| e^{|d|}`). -/
theorem abs_sub_le_mul_exp_of_abs_log_sub_le {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ s) : |a - b| ≤ a * (s * Real.exp s) := by
  have hs : 0 ≤ s := (abs_nonneg _).trans h
  set d := Real.log b - Real.log a with hd
  have hbd : b = a * Real.exp d := by
    rw [hd, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]; field_simp
  have hd' : |d| ≤ s := by rw [hd, abs_sub_comm]; exact h
  have h1 := Real.add_one_le_exp d
  have h2 := Real.add_one_le_exp (-s)
  have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h4 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h5 : Real.exp d ≤ Real.exp s := Real.exp_le_exp.2 (le_of_abs_le hd')
  have h6 := neg_abs_le d
  have hes : 0 < Real.exp s := Real.exp_pos s
  have key : |1 - Real.exp d| ≤ s * Real.exp s := by
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  rw [hbd, show a - a * Real.exp d = a * (1 - Real.exp d) by ring, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left key ha.le

/-- The field of `f_in ∘ ψ` is Lipschitz in the map `ψ` (P9, M, ~100 lines): if
`‖ψ₁ τ z - ψ₂ τ z‖ ≤ η` for all `z` (`τ = clampLE δ t`), then `‖E₁ t - E₂ t‖_∞ ≤ Λ η`, with `Λ`
depending on `ω, A, c, B₁`. Hint: `|f_in a - f_in b| ≤ f_in a (e^{B₁ |a - b|} - 1)` (`log f_in`
is `B₁`-Lipschitz); for `η ≤ 1`: `‖Δρ‖_∞ ≤ B₁ e^{B₁} η Cκ A` (`density_bounds`),
`‖Δρ‖₁ ≤ B₁ e^{B₁} η` (unit mass of `f_in ∘ ψ₁`, `integral_prod`), then `norm_kernelConv_le_one`;
for `η > 1`: `‖ΔE‖ ≤ 2R ≤ 2R η` (`selfField_bounds`). -/
theorem selfField_sub_le_of_flow_sub {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c)
    (B₁ : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (fin : Phase → ℝ) (δ H₀ α : ℝ) (ψ₁ ψ₂ : ℝ → Phase → Phase)
      (t η : ℝ), IsLocalDatum A c fin → (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁) →
      0 < α → α < 1 →
      IsLEClass δ A c H₀ α (fun t z => fin (ψ₁ (clampLE δ t) z)) →
      IsLEClass δ A c H₀ α (fun t z => fin (ψ₂ (clampLE δ t) z)) →
      (∀ z, ‖ψ₁ (clampLE δ t) z - ψ₂ (clampLE δ t) z‖ ≤ η) → ∀ x,
      ‖selfField ω (fun t z => fin (ψ₁ (clampLE δ t) z)) t x -
        selfField ω (fun t z => fin (ψ₂ (clampLE δ t) z)) t x‖ ≤ Λ * η := by
  obtain ⟨Cκ, hCκ, hD⟩ := IsLEClass.density_bounds hc
  obtain ⟨R, L₀, hR, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  set M := Cκ * |A| with hM
  set C := |B₁| * Real.exp |B₁| with hC
  have hM0 : 0 ≤ M := by positivity
  have hC0 : 0 ≤ C := by positivity
  refine ⟨max (2 * R) (|ω| * (4 * Real.pi * M + 1) * C), le_max_of_le_left (by positivity),
    fun fin δ H₀ α ψ₁ ψ₂ t η hfin hB₁ hα0 hα1 h₁ h₂ hη x => ?_⟩
  set f₁ : ℝ → Phase → ℝ := fun t z => fin (ψ₁ (clampLE δ t) z) with hf₁
  set f₂ : ℝ → Phase → ℝ := fun t z => fin (ψ₂ (clampLE δ t) z) with hf₂
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  obtain ⟨K₁, -, hK⟩ := hB α H₀ hα0 hα1
  rcases le_or_gt η 1 with hη1 | hη1
  swap
  · -- large displacement: `‖ΔE‖ ≤ 2R ≤ 2R η`
    have e1 := (hK δ f₁ h₁ t).1 x
    have e2 := (hK δ f₂ h₂ t).1 x
    calc _ ≤ ‖selfField ω f₁ t x‖ + ‖selfField ω f₂ t x‖ := norm_sub_le _ _
      _ ≤ 2 * R * η := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0
  · have hA : 0 < A := h₁.tail_const_pos
    have hMA : Cκ * A = M := by rw [hM, abs_of_pos hA]
    have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
    have hCB : C = B₁ * Real.exp B₁ := by rw [hC, abs_of_nonneg hB0]
    have hdiff : ∀ z, DifferentiableAt ℝ (fun z => Real.log (fin z)) z := fun z =>
      ((hfin.contDiff.differentiable one_ne_zero) z).log (hfin.pos z).ne'
    have hlip : ∀ a b : Phase, |Real.log (fin a) - Real.log (fin b)| ≤ B₁ * ‖a - b‖ := by
      intro a b
      rw [← Real.norm_eq_abs]
      exact (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hdiff z) (fun z _ => hB₁ z) (mem_univ b) (mem_univ a)
    -- pointwise: `|f₁ - f₂| ≤ C η f₁`
    have hpt : ∀ z, |f₁ t z - f₂ t z| ≤ C * η * f₁ t z := by
      intro z
      have hs : |Real.log (fin (ψ₁ (clampLE δ t) z)) - Real.log (fin (ψ₂ (clampLE δ t) z))| ≤
          B₁ * η := (hlip _ _).trans (mul_le_mul_of_nonneg_left (hη z) hB0)
      have := abs_sub_le_mul_exp_of_abs_log_sub_le (hfin.pos _) (hfin.pos _) hs
      refine this.trans ?_
      have hexp : Real.exp (B₁ * η) ≤ Real.exp B₁ :=
        Real.exp_le_exp.2 (by nlinarith)
      have hpos := hfin.pos (ψ₁ (clampLE δ t) z)
      rw [hCB]
      have : B₁ * η * Real.exp (B₁ * η) ≤ B₁ * Real.exp B₁ * η := by
        have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hB0 hη0)
        linarith
      simp only [hf₁]
      nlinarith
    obtain ⟨hρ₁b, hρ₁i, hρ₁1, -⟩ := hD δ A H₀ α f₁ h₁ hα0 t
    obtain ⟨hρ₂b, hρ₂i, -, -⟩ := hD δ A H₀ α f₂ h₂ hα0 t
    rw [hMA] at hρ₁b hρ₂b
    set Δ : Pos → ℝ := fun y => spatialDensity f₁ t y - spatialDensity f₂ t y with hΔ
    have hΔpt : ∀ y, |Δ y| ≤ C * η * spatialDensity f₁ t y := by
      intro y
      have e : Δ y = ∫ v, (f₁ t (y, v) - f₂ t (y, v)) := by
        simp only [hΔ, spatialDensity]
        rw [integral_sub (h₁.integrable_slice hc t y) (h₂.integrable_slice hc t y)]
      rw [e, ← Real.norm_eq_abs, spatialDensity, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((h₁.integrable_slice hc t y).const_mul _)
        (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs]; exact hpt (y, v)
    have hΔsup : ∀ y, |Δ y| ≤ C * η * M := fun y =>
      (hΔpt y).trans (mul_le_mul_of_nonneg_left (hρ₁b y).2 (by positivity))
    have hΔi : Integrable Δ := hρ₁i.sub hρ₂i
    have hΔ1 : ∫ y, |Δ y| ≤ C * η := by
      calc ∫ y, |Δ y| ≤ ∫ y, C * η * spatialDensity f₁ t y :=
            integral_mono hΔi.abs (hρ₁i.const_mul _) hΔpt
        _ = C * η := by rw [integral_const_mul, hρ₁1, mul_one]
    have hρabs : ∀ (g : ℝ → Phase → ℝ), (∀ y, 0 ≤ spatialDensity g t y ∧
        spatialDensity g t y ≤ M) → ∀ y, |spatialDensity g t y| ≤ M := fun g hg y => by
      rw [abs_of_nonneg (hg y).1]; exact (hg y).2
    have hdiffE : selfField ω f₁ t x - selfField ω f₂ t x = kernelConv ω Δ x := by
      rw [selfField_eq_kernelConv, selfField_eq_kernelConv]
      unfold kernelConv
      rw [← integral_sub (integrable_kernelConv_integrand ω hρ₁i (hρabs f₁ hρ₁b) x)
        (integrable_kernelConv_integrand ω hρ₂i (hρabs f₂ hρ₂b) x)]
      congr 1; funext y; rw [hΔ, sub_smul]
    rw [hdiffE]
    have := norm_kernelConv_le_one ω hΔi hΔsup x
    calc _ ≤ |ω| * (4 * Real.pi * (C * η * M) + ∫ y, |Δ y|) := this
      _ ≤ |ω| * (4 * Real.pi * (C * η * M) + C * η) := by gcongr
      _ = |ω| * (4 * Real.pi * M + 1) * C * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hη0

/-- The Volterra majorants (P10, L, ~30 lines):
`|∫₀ᵗ K (L|r|)ⁿ/n! dr| = K Lⁿ |t|ⁿ⁺¹/(n+1)!`. Hint: split by the sign of `t`
(`intervalIntegral.integral_comp_neg`), `integral_pow`, `Nat.factorial_succ`. -/
theorem integral_pow_abs_div_factorial {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (n : ℕ) (t : ℝ) :
    |∫ r in (0 : ℝ)..t, K * (L * |r|) ^ n / n.factorial| =
      K * L ^ n * |t| ^ (n + 1) / (n + 1).factorial := by
  have e1 : (fun r : ℝ => K * (L * |r|) ^ n / n.factorial) =
      fun r => (K * L ^ n / n.factorial) * |r| ^ n := by
    funext r; rw [mul_pow]; ring
  have habs : |∫ r in (0 : ℝ)..t, |r| ^ n| = |t| ^ (n + 1) / (n + 1) := by
    rcases le_total 0 t with ht | ht
    · have : ∫ r in (0 : ℝ)..t, |r| ^ n = ∫ r in (0 : ℝ)..t, r ^ n := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le ht] at hr
        simp only [abs_of_nonneg hr.1]
      rw [this, integral_pow, abs_of_nonneg ht, zero_pow (Nat.succ_ne_zero n), sub_zero]
      exact abs_of_nonneg (by positivity)
    · have : ∫ r in (0 : ℝ)..t, |r| ^ n = ∫ r in (0 : ℝ)..t, (-r) ^ n := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_ge ht] at hr
        simp only [abs_of_nonpos hr.2]
      have ht' : 0 ≤ -t := by linarith
      rw [this, intervalIntegral.integral_comp_neg (fun r => r ^ n), integral_pow,
        abs_of_nonpos ht, neg_zero, zero_pow (Nat.succ_ne_zero n), zero_sub, neg_div, abs_neg]
      exact abs_of_nonneg (by positivity)
  rw [e1, intervalIntegral.integral_const_mul, abs_mul, habs,
    abs_of_nonneg (by positivity), Nat.factorial_succ]
  push_cast
  field_simp

/-- If `|log a - log b| ≤ s` for `a, b > 0`, then `a ≤ b e^s`. -/
theorem le_mul_exp_of_abs_log_sub_le {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ s) : a ≤ b * Real.exp s := by
  rw [← Real.exp_log ha, ← Real.exp_log hb, ← Real.exp_add, Real.exp_le_exp]
  linarith [le_of_abs_le h]

/-- The class is closed under uniform limits of the maps (P11a, M, ~120 lines). Hint: `Ψ` is
jointly continuous (uniform limit of continuous maps); positivity, tail and log-Hölder pass to
pointwise limits (`le_of_tendsto`); mass: with `εₙ = sup ‖ψₙ - Ψ‖ → 0` and `log f_in`
`B₁`-Lipschitz, `e^{-B₁εₙ} fₙ ≤ f ≤ e^{B₁εₙ} fₙ` pointwise, so `f` is integrable
(`Integrable.mono'`) and `e^{-B₁εₙ} ≤ ∫ f ≤ e^{B₁εₙ}`. -/
theorem IsLEClass.of_tendstoUniformly {A c δ H₀ α B₁ : ℝ} {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁)
    {ψ : ℕ → ℝ → Phase → Phase} {Ψ : ℝ → Phase → Phase}
    (hcl : ∀ n, IsLEClass δ A c H₀ α (fun t z => fin (ψ n (clampLE δ t) z)))
    (hψc : ∀ n, Continuous (fun p : ℝ × Phase => ψ n p.1 p.2))
    (hlim : TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2) (fun p => Ψ p.1 p.2) atTop) :
    IsLEClass δ A c H₀ α (fun t z => fin (Ψ (clampLE δ t) z)) := by
  have hfc : Continuous fin := hfin.contDiff.continuous
  have hlogc : Continuous fun z => Real.log (fin z) :=
    hfc.log fun z => (hfin.pos z).ne'
  have hΨc : Continuous fun p : ℝ × Phase => Ψ p.1 p.2 :=
    hlim.continuous (Frequently.of_forall hψc)
  have hpt : ∀ τ z, Tendsto (fun n => ψ n τ z) atTop (𝓝 (Ψ τ z)) := fun τ z =>
    hlim.tendsto_at (τ, z)
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB 0)
  have hdiff : ∀ z, DifferentiableAt ℝ (fun z => Real.log (fin z)) z := fun z =>
    ((hfin.contDiff.differentiable one_ne_zero) z).log (hfin.pos z).ne'
  have hlip : ∀ a b : Phase, |Real.log (fin a) - Real.log (fin b)| ≤ B₁ * ‖a - b‖ := by
    intro a b
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) (fun z _ => hB z) (mem_univ b) (mem_univ a)
  -- comparison with the iterates: `e^{-B₁ε} fₙ ≤ f ≤ e^{B₁ε} fₙ`
  have hcmp : ∀ τ, ∀ ε > 0, ∃ n, ∀ z, fin (Ψ τ z) ≤ fin (ψ n τ z) * Real.exp (B₁ * ε) ∧
      fin (ψ n τ z) ≤ fin (Ψ τ z) * Real.exp (B₁ * ε) := by
    intro τ ε hε
    obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.1 hlim) ε hε).exists
    refine ⟨n, fun z => ?_⟩
    have hd : ‖Ψ τ z - ψ n τ z‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (hn (τ, z)).le
    have h1 : |Real.log (fin (Ψ τ z)) - Real.log (fin (ψ n τ z))| ≤ B₁ * ε :=
      (hlip _ _).trans (mul_le_mul_of_nonneg_left hd hB0)
    refine ⟨le_mul_exp_of_abs_log_sub_le (hfin.pos _) (hfin.pos _) h1,
      le_mul_exp_of_abs_log_sub_le (hfin.pos _) (hfin.pos _) (by rwa [abs_sub_comm])⟩
  have hint : ∀ t, Integrable fun z => fin (Ψ (clampLE δ t) z) := by
    intro t
    obtain ⟨n, hn⟩ := hcmp (clampLE δ t) 1 one_pos
    refine Integrable.mono' (((hcl n).integrable t).mul_const (Real.exp (B₁ * 1))) ?_
      (Eventually.of_forall fun z => ?_)
    · exact (hfc.comp (hΨc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (hfin.pos _)]
      exact (hn z).1
  have hg : Tendsto (fun ε => Real.exp (B₁ * ε)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun ε : ℝ => Real.exp (B₁ * ε) := by fun_prop
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine ⟨fun t => ?_, ?_, fun t z => hfin.pos _, fun t z => ?_, hint, fun t => ?_,
    fun t z z' hzz => ?_⟩
  · funext z; simp only [clampLE_clampLE]
  · exact hfc.comp (hΨc.comp (((continuous_clampLE δ).comp continuous_fst).prodMk
      continuous_snd))
  · exact le_of_tendsto' ((hfc.tendsto _).comp (hpt _ z)) fun n => (hcl n).le_exp t z
  · set I := ∫ z, fin (Ψ (clampLE δ t) z) with hI
    have hbd : ∀ ε > 0, I ≤ Real.exp (B₁ * ε) ∧ 1 ≤ I * Real.exp (B₁ * ε) := by
      intro ε hε
      obtain ⟨n, hn⟩ := hcmp (clampLE δ t) ε hε
      have hn1 := (hcl n).integral_eq_one t
      have hni := (hcl n).integrable t
      constructor
      · calc I ≤ ∫ z, fin (ψ n (clampLE δ t) z) * Real.exp (B₁ * ε) :=
            integral_mono (hint t) (hni.mul_const _) fun z => (hn z).1
          _ = Real.exp (B₁ * ε) := by rw [integral_mul_const, hn1, one_mul]
      · calc 1 = ∫ z, fin (ψ n (clampLE δ t) z) := hn1.symm
          _ ≤ ∫ z, fin (Ψ (clampLE δ t) z) * Real.exp (B₁ * ε) :=
            integral_mono hni ((hint t).mul_const _) fun z => (hn z).2
          _ = I * Real.exp (B₁ * ε) := by rw [integral_mul_const]
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I ≤ Real.exp (B₁ * ε) ∧ 1 ≤ I * Real.exp (B₁ * ε) :=
      eventually_nhdsWithin_of_forall fun ε hε => hbd ε hε
    refine le_antisymm (ge_of_tendsto hg (hev.mono fun ε h => h.1)) ?_
    have hg' : Tendsto (fun ε => I * Real.exp (B₁ * ε)) (𝓝[>] 0) (𝓝 I) := by
      simpa using hg.const_mul I
    exact ge_of_tendsto hg' (hev.mono fun ε h => h.2)
  · have h1 := ((hlogc.tendsto _).comp (hpt (clampLE δ t) z)).sub
      ((hlogc.tendsto _).comp (hpt (clampLE δ t) z'))
    exact le_of_tendsto' h1.abs fun n => (hcl n).log_holder t z z' hzz

/-- `|clampLE δ t| ≤ δ` and `|clampLE δ t| ≤ |t|` for `δ ≥ 0`. -/
theorem abs_clampLE_le {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    |clampLE δ t| ≤ δ ∧ |clampLE δ t| ≤ |t| := by
  have h := clampLE_mem hδ t
  refine ⟨abs_le.2 h, ?_⟩
  unfold clampLE at h ⊢
  rcases le_total t (-δ) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_nonneg hδ,
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t δ with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hδ, abs_of_nonneg (by linarith)]
      exact h2

/-- The difference of two Vlasov fields is the difference of the force fields. -/
theorem norm_vlasovField_sub (G₁ G₂ : ℝ → Pos → Pos) (r : ℝ) (y : Phase) :
    ‖vlasovField G₁ r y - vlasovField G₂ r y‖ = ‖G₁ r y.1 - G₂ r y.1‖ := by
  simp [vlasovField, Prod.norm_def]

/-- The fixed point (P11, H, ~250 lines): a class member `f` with `f_t = f_in ∘ φ_{0, clamp t}`,
`φ` the characteristics of `E[f]`. Hint (harness/notes/A.I5.md, P11): `(δ, α, Cφ)` from
`exists_leConstants`, `H₀ = B₁ Cφ`; `f₀ = f_in` (`isLEClass_const`), `fₙ₊₁` from `fₙ` by
`IsLEClass.exists_flow` and `exists_leConstants` (choose a sequence of flows `φₙ`); with `K₁`
(`selfField_bounds`, Lipschitz constant `max 1 K₁` of the Vlasov field), `Λ`
(`selfField_sub_le_of_flow_sub`), `Λ' = Λ e^{max 1 K₁ · δ}`: by induction
`‖E[fₙ₊₁] t - E[fₙ] t‖_∞ ≤ 2R (Λ'|clampLE δ t|)ⁿ/n!` (`timedepFlow_sub_le`,
`integral_pow_abs_div_factorial`), so `ψₙ τ z = φₙ 0 (clampLE δ τ) z` is uniformly Cauchy
(`Real.summable_pow_div_factorial`), limit `Ψ`; `f = f_in ∘ Ψ` is in the class
(`of_tendstoUniformly`); its flow `φ` (`exists_flow`) satisfies
`‖φ 0 τ z - ψₙ τ z‖ ≤ e^{..} δ Λ sup ‖Ψ - ψₙ₋₁‖ → 0`, hence `φ 0 τ = Ψ τ`. -/
theorem exists_leFixedPoint {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ ∀ fin : Phase → ℝ, IsLocalDatum A c fin →
      ∃ (H₀ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase), IsLEClass δ A c H₀ α f ∧
        IsVlasovCharacteristic ω f φ ∧ ∀ t z, f t z = fin (φ 0 (clampLE δ t) z) := by
  obtain ⟨δ, α, Cφ, hδ, hα0, hα1, hCφ, hstep⟩ := exists_leConstants hω (A := A) hc
  refine ⟨δ, α, hδ, hα0, hα1, fun fin hfin => ?_⟩
  obtain ⟨B₁, hB₁⟩ := hfin.grad_log_bdd
  set H₀ := B₁ * Cφ with hH₀
  obtain ⟨R, L₀, hR, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  obtain ⟨Λ, hΛ0, hΛ⟩ := selfField_sub_le_of_flow_sub hω (A := A) hc B₁
  set K₀ : NNReal := ⟨K₁, hK₁0⟩ with hK₀def
  set K : NNReal := max 1 K₀ with hKdef
  have hLipF : ∀ g, IsLEClass δ A c H₀ α g → ∀ t,
      LipschitzWith K (vlasovField (selfField ω g) t) := by
    intro g hg
    refine lipschitzWith_vlasovField fun t => ?_
    exact lipschitzWith_of_nnNorm_fderiv_le (C := K₀)
      ((hK δ g hg t).2.2.1.differentiable one_ne_zero) fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hK δ g hg t).2.2.2.1 x
  set Λ' := Λ * Real.exp (K * δ) with hΛ'
  have hΛ'0 : 0 ≤ Λ' := by positivity
  -- flows of class members
  have hex : ∀ g : ℝ → Phase → ℝ, ∃ φ : ℝ → ℝ → Phase → Phase, IsLEClass δ A c H₀ α g →
      IsVlasovCharacteristic ω g φ ∧ (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
    intro g
    by_cases hg : IsLEClass δ A c H₀ α g
    · obtain ⟨φ, h⟩ := IsLEClass.exists_flow hω hc hα0 hα1 hg
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ z => z, fun h => absurd h hg⟩
  choose flowOf hflowOf using hex
  -- the iterates `F (n + 1) = f_in ∘ φⁿ_{0, clamp t}`
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → ℝ → Phase → ℝ, F 0 = (fun _ => fin) ∧
      ∀ n, F (n + 1) = fun t z => fin (flowOf (F n) 0 (clampLE δ t) z) :=
    ⟨fun n => Nat.rec (fun _ => fin) (fun _ g => fun t z => fin (flowOf g 0 (clampLE δ t) z)) n,
      rfl, fun n => rfl⟩
  have hFcl : ∀ n, IsLEClass δ A c H₀ α (F n) := by
    intro n
    induction n with
    | zero => rw [hF0]; exact hfin.isLEClass_const hB₁ hα0 hα1.le hCφ
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hflowOf (F n) ih
      rw [hFs]; exact hstep fin B₁ H₀ (F n) (flowOf (F n)) hfin hB₁ ih h1 h2 h3 h4
  set φ : ℕ → ℝ → ℝ → Phase → Phase := fun n => flowOf (F n) with hφdef
  have hφ : ∀ n, IsVlasovCharacteristic ω (F n) (φ n) ∧
      (∀ s t r z, φ n s t (φ n t r z) = φ n s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ n p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ n s t) volume volume := fun n => hflowOf (F n) (hFcl n)
  have hR0 : 0 ≤ R := hR.le
  -- flow difference from a Volterra bound on the field difference
  have hflow : ∀ n, (∀ t x, ‖selfField ω (F (n + 1)) t x - selfField ω (F n) t x‖ ≤
      2 * R * (Λ' * |t|) ^ n / n.factorial) → ∀ τ z, |τ| ≤ δ →
      ‖φ (n + 1) 0 τ z - φ n 0 τ z‖ ≤
        Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial) := by
    intro n hn τ z hτ
    have he : Continuous fun r : ℝ => 2 * R * (Λ' * |r|) ^ n / n.factorial := by fun_prop
    have := timedepFlow_sub_le (hLipF _ (hFcl (n + 1)))
      ((isVlasovCharacteristic_iff ω _ _).1 (hφ (n + 1)).1)
      ((isVlasovCharacteristic_iff ω _ _).1 (hφ n).1) he (s := 0) (t := τ)
      (fun r _ y => by rw [norm_vlasovField_sub]; exact hn r y.1) z
    refine this.trans ?_
    rw [intervalIntegral.integral_symm, abs_neg,
      integral_pow_abs_div_factorial (by positivity) hΛ'0 n τ]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    rw [zero_sub, abs_neg]
    exact mul_le_mul_of_nonneg_left hτ K.2
  -- the Volterra majorants of the field differences
  have hD : ∀ n t x, ‖selfField ω (F (n + 1)) t x - selfField ω (F n) t x‖ ≤
      2 * R * (Λ' * |t|) ^ n / n.factorial := by
    intro n
    induction n with
    | zero =>
      intro t x
      have e1 := (hK δ _ (hFcl 1) t).1 x
      have e2 := (hK δ _ (hFcl 0) t).1 x
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc _ ≤ ‖selfField ω (F (0 + 1)) t x‖ + ‖selfField ω (F 0) t x‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    | succ n ih =>
      intro t x
      have hfl := hflow n ih
      have hτ := abs_clampLE_le hδ.le t
      set τ := clampLE δ t with hτdef
      have h1 : IsLEClass δ A c H₀ α (fun t z => fin (φ (n + 1) 0 (clampLE δ t) z)) := by
        have := hFcl (n + 1 + 1); rwa [hFs] at this
      have h2 : IsLEClass δ A c H₀ α (fun t z => fin (φ n 0 (clampLE δ t) z)) := by
        have := hFcl (n + 1); rwa [hFs] at this
      have := hΛ fin δ H₀ α (fun τ z => φ (n + 1) 0 τ z) (fun τ z => φ n 0 τ z) t
        (Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial))
        hfin hB₁ hα0 hα1 h1 h2 (fun z => hfl τ z hτ.1) x
      have e1 : F (n + 1 + 1) = fun t z => fin (φ (n + 1) 0 (clampLE δ t) z) := hFs (n + 1)
      have e2 : F (n + 1) = fun t z => fin (φ n 0 (clampLE δ t) z) := hFs n
      rw [e1, e2]
      refine this.trans ?_
      have hp : |τ| ^ (n + 1) ≤ |t| ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hτ.2 _
      calc Λ * (Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial))
          = 2 * R * Λ' ^ (n + 1) * |τ| ^ (n + 1) / (n + 1).factorial := by
            rw [hΛ', pow_succ]; ring
        _ ≤ 2 * R * Λ' ^ (n + 1) * |t| ^ (n + 1) / (n + 1).factorial := by gcongr
        _ = 2 * R * (Λ' * |t|) ^ (n + 1) / (n + 1).factorial := by rw [mul_pow]; ring
  -- the maps `ψₙ τ = φⁿ_{0, clamp τ}` converge uniformly
  set ψ : ℕ → ℝ → Phase → Phase := fun n τ z => φ n 0 (clampLE δ τ) z with hψdef
  set u : ℕ → ℝ := fun n =>
    Real.exp (K * δ) * (2 * R * Λ' ^ n * δ ^ (n + 1) / (n + 1).factorial) with hu
  have hdu : ∀ n (p : ℝ × Phase), ‖ψ (n + 1) p.1 p.2 - ψ n p.1 p.2‖ ≤ u n := by
    intro n p
    have hτ := abs_clampLE_le hδ.le p.1
    refine (hflow n (hD n) _ p.2 hτ.1).trans ?_
    have hp : |clampLE δ p.1| ^ (n + 1) ≤ δ ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hτ.1 _
    simp only [hu]
    gcongr
  have hsum : Summable u := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (Λ' * δ)).mul_left (Real.exp (K * δ) * (2 * R * δ)))
    simp only [hu]
    have hf : (n.factorial : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc Real.exp (K * δ) * (2 * R * Λ' ^ n * δ ^ (n + 1) / (n + 1).factorial)
        = Real.exp (K * δ) * (2 * R * δ) * (Λ' ^ n * δ ^ n / (n + 1).factorial) := by
          rw [pow_succ]; ring
      _ ≤ Real.exp (K * δ) * (2 * R * δ) * (Λ' ^ n * δ ^ n / n.factorial) := by gcongr
      _ = Real.exp (K * δ) * (2 * R * δ) * ((Λ' * δ) ^ n / n.factorial) := by
          rw [mul_pow Λ' δ n]
  set Ψ : ℝ → Phase → Phase := fun τ z =>
    ψ 0 τ z + ∑' n, (ψ (n + 1) τ z - ψ n τ z) with hΨdef
  have hlim : TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2) (fun p => Ψ p.1 p.2)
      atTop := by
    have h := tendstoUniformly_tsum_nat hsum hdu
    rw [Metric.tendstoUniformly_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with N hN p
    have e : ψ N p.1 p.2 = ψ 0 p.1 p.2 +
        ∑ n ∈ Finset.range N, (ψ (n + 1) p.1 p.2 - ψ n p.1 p.2) := by
      rw [Finset.sum_range_sub (fun n => ψ n p.1 p.2) N]; abel
    rw [e, hΨdef]
    simp only
    rw [dist_add_left]
    exact hN p
  -- the limit `f = f_in ∘ Ψ` is in the class
  have hψF : ∀ n, (fun t z => fin (ψ n (clampLE δ t) z)) = F (n + 1) := by
    intro n
    rw [hFs n]
    funext t z
    simp only [hψdef, hφdef, clampLE_clampLE]
  have hcl : ∀ n, IsLEClass δ A c H₀ α (fun t z => fin (ψ n (clampLE δ t) z)) := fun n => by
    rw [hψF n]; exact hFcl (n + 1)
  have hψc : ∀ n, Continuous (fun p : ℝ × Phase => ψ n p.1 p.2) := fun n =>
    (hφ n).2.2.1.comp (continuous_const.prodMk
      (((continuous_clampLE δ).comp continuous_fst).prodMk continuous_snd))
  have hfcl := IsLEClass.of_tendstoUniformly hfin hB₁ hcl hψc hlim
  obtain ⟨φL, hφL, -, -, -⟩ := IsLEClass.exists_flow hω hc hα0 hα1 hfcl
  refine ⟨H₀, fun t z => fin (Ψ (clampLE δ t) z), φL, hfcl, hφL, fun t z => ?_⟩
  -- `Ψ τ = φ_{0, τ}` for the flow `φ` of the limit
  suffices h : Ψ (clampLE δ t) z = φL 0 (clampLE δ t) z by simp only; rw [h]
  set τ := clampLE δ t with hτdef
  have hττ : clampLE δ τ = τ := clampLE_clampLE δ t
  have hτ := (abs_clampLE_le hδ.le t).1
  set C := Real.exp (K * δ) * (δ * Λ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  set ε' := ε / (C + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hlim) ε' hε'0)
  -- field difference `E[f] - E[F (N + 1)]` (`selfField_sub_le_of_flow_sub`)
  have hE : ∀ r x, ‖selfField ω (fun t z => fin (Ψ (clampLE δ t) z)) r x -
      selfField ω (F (N + 1)) r x‖ ≤ Λ * ε' := by
    intro r x
    have := hΛ fin δ H₀ α Ψ (ψ N) r ε' hfin hB₁ hα0 hα1 hfcl (hcl N)
      (fun z => by rw [← dist_eq_norm]; exact (hN N le_rfl (clampLE δ r, z)).le) x
    rwa [hψF N] at this
  -- flow difference (`timedepFlow_sub_le` with a constant majorant)
  have hfl : ‖φL 0 τ z - φ (N + 1) 0 τ z‖ ≤ C * ε' := by
    have := timedepFlow_sub_le (hLipF _ hfcl) ((isVlasovCharacteristic_iff ω _ _).1 hφL)
      ((isVlasovCharacteristic_iff ω _ _).1 (hφ (N + 1)).1) (e := fun _ => Λ * ε')
      continuous_const (s := 0) (t := τ)
      (fun r _ y => by rw [norm_vlasovField_sub]; exact hE r y.1) z
    refine this.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, abs_neg, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ Λ * ε')]
    calc Real.exp (K * |τ|) * (|τ| * (Λ * ε')) ≤ Real.exp (K * δ) * (δ * (Λ * ε')) := by
          gcongr
      _ = C * ε' := by rw [hC]; ring
  have h2 : dist (Ψ τ z) (ψ (N + 1) τ z) < ε' := hN (N + 1) (Nat.le_succ N) (τ, z)
  have h3 : ψ (N + 1) τ z = φ (N + 1) 0 τ z := by simp only [hψdef, hττ]
  calc dist (Ψ τ z) (φL 0 τ z) ≤ dist (Ψ τ z) (ψ (N + 1) τ z) + dist (ψ (N + 1) τ z) (φL 0 τ z) :=
        dist_triangle _ _ _
    _ ≤ ε' + C * ε' := by
        refine add_le_add h2.le ?_
        rw [h3, dist_eq_norm, norm_sub_rev]; exact hfl
    _ = ε := by rw [hε']; field_simp; ring

/-- The fixed point is a classical solution on `(-δ, δ)` (P13, M, ~150 lines). Hint: `E` is
jointly continuous, `C¹` in `x`, `∇E` jointly continuous and bounded (`continuous_selfField`,
`selfField_bounds`, `continuous_fderiv_selfField`), hence so is `vlasovField E`
(`hasFDerivAt_vlasovField`, `norm_fderiv_vlasovField_le`); `hasFDerivAt_timedepFlow_initial`
gives `(t, z) ↦ φ 0 t z` jointly `C¹` with `∂ₜ = -∇φ_{0,t}(v, E_t x)`; on `(-δ, δ)`,
`f t z = f_in (φ 0 t z)` (`clampLE` is the identity), `C¹` by `ContDiff.comp` (congruence on the
open set); equation: chain rule, the two terms cancel; nonnegativity, integrability from the
class; `field_bounded` from `selfField_bounds`. -/
theorem IsLEClass.isClassicalVPSolutionOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsLEClass δ A c H₀ α f) (hφ : IsVlasovCharacteristic ω f φ)
    (hfix : ∀ t z, f t z = fin (φ 0 (clampLE δ t) z)) :
    IsClassicalVPSolutionOn ω (Ioo (-δ) δ) f := by
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  have hEc := hf.continuous_selfField (ω := ω) hc hα0
  have hEd : ∀ t, Differentiable ℝ (selfField ω f t) := fun t =>
    (hK δ f hf t).2.2.1.differentiable one_ne_zero
  have hDE := hf.continuous_fderiv_selfField hω hδ.le hc hα0 hα1
  -- the Vlasov field satisfies the hypotheses of the flow tools
  have hFc : Continuous (Function.uncurry (vlasovField (selfField ω f))) := by
    have h2 : Continuous fun p : ℝ × Phase => (p.1, p.2.1) := by fun_prop
    have h3 := hEc.comp h2
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk h3
  have hFd : ∀ t, Differentiable ℝ (vlasovField (selfField ω f) t) := fun t z =>
    (hasFDerivAt_vlasovField ((hEd t) z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField (selfField ω f) p.1) p.2 := by
    have e : (fun p : ℝ × Phase => fderiv ℝ (vlasovField (selfField ω f) p.1) p.2) =
        fun p => vlasovLinConst + vlasovLinPart (fderiv ℝ (selfField ω f p.1) p.2.1) :=
      funext fun p => by rw [fderiv_vlasovField_eq (hEd p.1)]
    rw [e]
    have h2 : Continuous fun p : ℝ × Phase => (p.1, p.2.1) := by fun_prop
    have h3 := vlasovLinPart.continuous.comp (hDE.comp h2)
    exact continuous_const.add h3
  set K : NNReal := ⟨1 + K₁, by positivity⟩ with hKdef
  have hKb : ∀ t z, ‖fderiv ℝ (vlasovField (selfField ω f) t) z‖ ≤ K := fun t z =>
    (norm_fderiv_vlasovField_le (hEd t) z).trans
      (by show _ ≤ 1 + K₁; linarith [(hK δ f hf t).2.2.2.1 z.1])
  have hφ' := (isVlasovCharacteristic_iff ω f φ).1 hφ
  obtain ⟨hG1, hGd⟩ := hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ' 0
  have hGc : ContDiff ℝ 1 (fun p : ℝ × Phase => fin (φ 0 p.1 p.2)) := hfin.contDiff.comp hG1
  have hclamp : ∀ t ∈ Ioo (-δ) δ, clampLE δ t = t := fun t ht => by
    unfold clampLE; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
  have hfG : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set Phase), f p.1 p.2 = fin (φ 0 p.1 p.2) :=
    fun p hp => by rw [hfix, hclamp p.1 hp.1]
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨isOpen_Ioo, ordConnected_Ioo, hGc.contDiffOn.congr hfG, fun t _ z => (hf.pos t z).le,
    fun t _ => hf.integrable t, hEc.continuousOn, fun t _ => hEd t, hDE.continuousOn,
    fun a _ b _ => ⟨R, fun t _ x => (hK δ f hf t).1 x⟩, fun t ht x v => ?_⟩
  have hev : (fun p : ℝ × Phase => f p.1 p.2) =ᶠ[𝓝 (t, (x, v))]
      fun p : ℝ × Phase => fin (φ 0 p.1 p.2) :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨ht, mem_univ _⟩) hfG
  rw [hev.fderiv_eq]
  have hD := ((hfin.contDiff.differentiable one_ne_zero) (φ 0 t (x, v))).hasFDerivAt.comp
    (t, (x, v)) (hGd t (x, v))
  rw [show (fun p : ℝ × Phase => fin (φ 0 p.1 p.2)) = fin ∘ (fun p : ℝ × Phase => φ 0 p.1 p.2)
    from rfl, hD.fderiv]
  have hF' : vlasovField (selfField ω f) t (x, v) = (v, selfField ω f t x) := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.smulRight_apply, ← hF']
  simp

/-- `∇ log f_t` is bounded for the fixed point (P14, L, ~40 lines): `log f_t = log f_in ∘ φ_{0,τ}`,
chain rule, `‖∇ log f_in‖ ≤ B₁` (`grad_log_bdd`) and `‖∇φ_{0,τ}‖ ≤ e^{max 1 K₁ · δ}`
(`flow_fderiv_continuous_bound` for `vlasovField E`). -/
theorem IsLEClass.grad_log_bdd {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ}
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsLEClass δ A c H₀ α f) (hφ : IsVlasovCharacteristic ω f φ)
    (hfix : ∀ t z, f t z = fin (φ 0 (clampLE δ t) z)) (t : ℝ) :
    ∃ B : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := hfin.grad_log_bdd
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  set K : NNReal := ⟨K₁, hK₁0⟩ with hKdef
  have hLip : ∀ t, LipschitzWith K (selfField ω f t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le ((hK δ f hf t).2.2.1.differentiable one_ne_zero)
      fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hK δ f hf t).2.2.2.1 x
  have hFL := lipschitzWith_vlasovField hLip
  have hφ' := (isVlasovCharacteristic_iff ω f φ).1 hφ
  set τ := clampLE δ t with hτ
  set L : ℝ := Real.exp (((max 1 K : NNReal) : ℝ) * |0 - τ|) with hL
  have hφL : ∀ z z', dist (φ 0 τ z) (φ 0 τ z') ≤ L * dist z z' := by
    intro z z'
    have := timedep_dist_le hFL (f := fun r => φ r τ z) (g := fun r => φ r τ z')
      (fun r => hφ'.deriv τ z r) (fun r => hφ'.deriv τ z' r) τ 0
    simp only [hφ'.self] at this
    rw [mul_comm] at this
    exact this
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hdiff : ∀ z, DifferentiableAt ℝ (fun z => Real.log (fin z)) z := fun z =>
    ((hfin.contDiff.differentiable one_ne_zero) z).log (hfin.pos z).ne'
  have hlip : ∀ a b : Phase, ‖Real.log (fin a) - Real.log (fin b)‖ ≤ B₁ * ‖a - b‖ := fun a b =>
    (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) (fun z _ => hB₁ z) (mem_univ b) (mem_univ a)
  have hL0 : 0 ≤ L := (Real.exp_pos _).le
  have e : (fun z => Real.log (f t z)) = fun z => Real.log (fin (φ 0 τ z)) := by
    funext z; rw [hfix]
  have hcomp : LipschitzWith ⟨B₁ * L, mul_nonneg hB0 hL0⟩ (fun z => Real.log (f t z)) := by
    rw [e]
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    show _ ≤ B₁ * L * dist z z'
    rw [dist_eq_norm]
    calc _ ≤ B₁ * ‖φ 0 τ z - φ 0 τ z'‖ := hlip _ _
      _ ≤ B₁ * (L * dist z z') := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hφL z z') hB0
      _ = B₁ * L * dist z z' := by ring
  exact ⟨B₁ * L, fun z => norm_fderiv_le_of_lipschitz ℝ hcomp⟩

/-- Local existence, uniform in the data class (A.I5.2 core): for local data with constants
`A, c` there is `δ = δ(ω, A, c) > 0` and a classical solution on `(-δ, δ)` with `f 0 = f_in`
and `∇ log f_t` bounded for each `t`. -/
theorem vp_local_existence_uniform {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (A c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ fin : Phase → ℝ, IsLocalDatum A c fin →
      ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolutionOn ω (Ioo (-δ) δ) f ∧ f 0 = fin ∧
        ∀ t ∈ Ioo (-δ) δ, ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B₁ := by
  by_cases hc : 0 < c
  · obtain ⟨δ, α, hδ, hα0, hα1, hfix⟩ := exists_leFixedPoint hω (A := A) hc
    refine ⟨δ, hδ, fun fin hfin => ?_⟩
    obtain ⟨H₀, f, φ, hf, hφ, hff⟩ := hfix fin hfin
    refine ⟨f, hf.isClassicalVPSolutionOn hω hδ hc hα0 hα1 hfin hφ hff, ?_,
      fun t _ => hf.grad_log_bdd hω hc hα0 hα1 hfin hφ hff t⟩
    funext z
    rw [hff, clampLE_zero hδ.le, hφ.self]
  · exact ⟨1, one_pos, fun fin hfin => absurd hfin.c_pos hc⟩

end CoulombCutoff
