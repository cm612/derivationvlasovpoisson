module

public import CoulombCutoff.Infra.Probability.Norms
public import Mathlib.MeasureTheory.Constructions.Pi
public import CoulombCutoff.Infra.Probability.MomentInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Probability.Independence.Basic

/-!
# Giné--Latała--Zinn moment inequality, decoupled form

Realises [GLZ, Theorem 3.3] as used for `eq:glz` of rev4 (R4.3.2; node A.I6.4), for the
*decoupled* sum `N⁻¹ ∑_{i,j ≤ N} H(z_i, z'_j)` with `(z_i)`, `(z'_j)` independent i.i.d. `μ`:
`‖·‖_q ≤ C (√q ‖H‖₂ + q ‖H‖_op + q^{3/2} N^{-1/2} ‖H‖_row + q² N^{-1} ‖H‖_∞)`, `q ≥ 2`,
with an absolute constant `C`, for symmetric `H` with `∫ H(z, z') dμ(z') = 0` for every `z`.
Differs from the paper: centring is required for every `z` (the paper: almost every); `H` is
symmetric and jointly measurable. The route (reproof by moments or a weaker inequality allowed by
the exponent margins, Q9) is decided in Phase 3; the statement is the paper's.

Route (see `harness/blockers/A.I6.4-attempt1.md`): conditional Rosenthal--Pinelis in the first
variable (`glz_conditional_rosenthal`, proved from `rosenthal_pinelis_moment`), a moment bound for
`y ↦ ‖H(·,y)‖_{L²}` (`glz_phi_moment`, open), a bound for the maximal term
(`glz_max_term`, open, with a defect `N^{1/q}` that is harmless for `q ≥ log N`), and an open
lemma for `q < log N` (`glz_decoupled_moment_small_q`).
Main declarations: `glz_conditional_rosenthal`, `glz_assembly_arith`, `glz_decoupled_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Measurability of `c ↦ H (f c) (g c)` for jointly measurable `H`. -/
theorem measurable_H_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {H : α → α → ℝ} (hm : Measurable (Function.uncurry H))
    {f g : γ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun c => H (f c) (g c)) :=
  hm.comp (hf.prodMk hg)

/-- Conditional step: Rosenthal--Pinelis for fixed `y`. -/
theorem glz_fiber_rosenthal {C0 : ℝ}
        (hR : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C0 *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * eLpNorm (fun ω => ⨆ i, ‖ξ i ω‖ₑ) (ENNReal.ofReal q) P))
    {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ)
    (φ : α → ℝ) (hφ : Measurable φ) (hφc : ∫ z, φ z ∂μ = 0) (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun x : Fin N → α => ∑ i, φ (x i)) (ENNReal.ofReal q) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal C0 *
        (ENNReal.ofReal (Real.sqrt q) * (N * ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal q * eLpNorm (fun x : Fin N → α => ⨆ i, ‖φ (x i)‖ₑ) (ENNReal.ofReal q)
            (Measure.pi fun _ => μ)) := by
  have h := hR (Fin N → α) (Measure.pi fun _ => μ) N (fun i x => φ (x i))
    (fun i => hφ.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun _ => φ) (fun _ => hφ.aemeasurable))
    (fun i => by rw [integral_comp_eval hφ.aestronglyMeasurable]; exact hφc) q hq
  convert h using 4
  have : ∀ i : Fin N, ∫⁻ x : Fin N → α, ‖φ (x i)‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ := by
    intro i
    have := lintegral_map (μ := Measure.pi fun _ : Fin N => μ)
      (f := fun z => ‖φ z‖ₑ ^ (2 : ℝ)) (g := fun x : Fin N → α => x i)
      (by have := hφ.eNorm; fun_prop) (measurable_pi_apply i)
    rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq] at this
    exact this.symm
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp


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



/-- Conditional Rosenthal step (item 2). -/
theorem glz_conditional_rosenthal :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤),
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j))
          (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) *
              (∫⁻ y : Fin N → α, (eLpNorm (fun z => (N : ℝ)⁻¹ * ∑ j, H z (y j)) 2 μ) ^ q
                ∂(Measure.pi (fun _ : Fin N => μ))) ^ (1 / q) +
            ENNReal.ofReal q *
              eLpNorm (fun p : (Fin N → α) × (Fin N → α) =>
                  ⨆ i, ‖(N : ℝ)⁻¹ * ∑ j, H (p.1 i) (p.2 j)‖ₑ) (ENNReal.ofReal q)
                ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ)))) := by
  obtain ⟨C0, hC0, hR⟩ := rosenthal_pinelis_moment.{u}
  refine ⟨C0, hC0, ?_⟩
  intro α _ μ _ N q hq H hm hs hc hb
  set P : Measure (Fin N → α) := Measure.pi (fun _ : Fin N => μ) with hP
  have hq0 : 0 < q := by linarith
  -- boundedness
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z z', |H z z'| ≤ B := by
    refine ⟨(supNorm H).toReal, fun z z' => ?_⟩
    have h1 : ‖H z z'‖ₑ ≤ supNorm H := le_iSup₂_of_le z z' le_rfl
    have := ENNReal.toReal_mono hb.ne h1
    simpa using this
  have hHm1 : ∀ y : α, Measurable (fun z => H z y) := fun y =>
    hm.comp (measurable_id.prodMk measurable_const (α := α) (β := α))
  have hHint : ∀ y : α, Integrable (fun z => H z y) μ := fun y =>
    Integrable.of_bound (hHm1 y).aestronglyMeasurable B (Filter.Eventually.of_forall fun z => by
      simpa using hB z y)
  have hpair : ∀ {γ : Type u} [MeasurableSpace γ] (f g : γ → α), Measurable f → Measurable g →
      Measurable (fun c => H (f c) (g c)) := fun f g hf hg => hm.comp (hf.prodMk hg)
  set φ : (Fin N → α) → α → ℝ := fun y z => (N : ℝ)⁻¹ * ∑ j, H z (y j) with hφ
  have hφm : ∀ y, Measurable (φ y) := fun y => by
    simp only [hφ]; exact (Finset.measurable_sum _ fun j _ => hHm1 (y j)).const_mul _
  have hφc : ∀ y, ∫ z, φ y z ∂μ = 0 := by
    intro y
    simp only [hφ]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => hHint (y j))]
    simp [fun j => (by rw [show (fun z => H z (y j)) = fun z => H (y j) z from funext fun z => hs _ _]
                       exact hc (y j) : ∫ z, H z (y j) ∂μ = 0)]
  -- measurability of the joint function
  have hΦm : Measurable (fun p : (Fin N → α) × α => φ p.1 p.2) := by
    simp only [hφ]
    refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _
    exact hm.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  have hΨm : Measurable (fun p : (Fin N → α) × (Fin N → α) => ⨆ i, ‖φ p.2 (p.1 i)‖ₑ) := by
    refine Measurable.iSup fun i => ?_
    have : Measurable (fun p : (Fin N → α) × (Fin N → α) => φ p.2 (p.1 i)) :=
      hΦm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    exact this.eNorm
  have hFm : Measurable (fun p : (Fin N → α) × (Fin N → α) =>
      (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j)) := by
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_) _
    exact hpair _ _ ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  have hne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hnt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨a, ha⟩ : ∃ a : (Fin N → α) → ℝ≥0∞, a = fun y => eLpNorm (φ y) 2 μ := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : (Fin N → α) → ℝ≥0∞, b = fun y =>
    eLpNorm (fun x : Fin N → α => ⨆ i, ‖φ y (x i)‖ₑ) (ENNReal.ofReal q) P := ⟨_, rfl⟩
  have ha_eq : ∀ y, a y = (∫⁻ z, ‖φ y z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun y => by
    rw [ha]; exact eLpNorm_two_eq μ _ (hφm y)
  have hb_eq : ∀ y, b y = (∫⁻ x, (⨆ i, ‖φ y (x i)‖ₑ) ^ q ∂P) ^ (1 / q) := by
    intro y
    have hmeas : Measurable (fun x : Fin N → α => ⨆ i, ‖φ y (x i)‖ₑ) :=
      Measurable.iSup fun i => ((hφm y).comp (measurable_pi_apply i)).eNorm
    rw [hb']; beta_reduce
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt hmeas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    rfl
  have ham : Measurable a := by
    have : Measurable fun y : Fin N → α => ∫⁻ z, ‖φ y z‖ₑ ^ (2 : ℝ) ∂μ :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin N → α) × α => ‖φ p.1 p.2‖ₑ ^ (2 : ℝ))
        (hΦm.eNorm.pow_const _)
    rw [show a = fun y => (∫⁻ z, ‖φ y z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) from funext ha_eq]
    exact this.pow_const _
  have hbm : Measurable b := by
    have : Measurable fun y : Fin N → α => ∫⁻ x, (⨆ i, ‖φ y (x i)‖ₑ) ^ q ∂P :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin N → α) × (Fin N → α) =>
        (⨆ i, ‖φ p.1 (p.2 i)‖ₑ) ^ q) ((hΨm.comp measurable_swap).pow_const q)
    rw [show b = fun y => (∫⁻ x, (⨆ i, ‖φ y (x i)‖ₑ) ^ q ∂P) ^ (1 / q) from funext hb_eq]
    exact this.pow_const _
  have hFeq : ∀ x y : Fin N → α, (N : ℝ)⁻¹ * ∑ i, ∑ j, H (x i) (y j) = ∑ i, φ y (x i) := by
    intro x y; simp [hφ, Finset.mul_sum]
  have hsqrtN : ∀ c : ℝ≥0∞, ((N : ℝ≥0∞) * c) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt N) * c ^ (1 / 2 : ℝ) := by
    intro c
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have hfib : ∀ y, eLpNorm (fun x : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (x i) (y j))
      (ENNReal.ofReal q) P ≤
      ENNReal.ofReal C0 * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * a y +
        ENNReal.ofReal C0 * ENNReal.ofReal q * b y := by
    intro y
    have h := glz_fiber_rosenthal hR μ N (φ y) (hφm y) (hφc y) q hq
    simp_rw [hFeq]
    refine h.trans ?_
    rw [hsqrtN, ← ha_eq y, hb']
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine le_of_eq ?_
    ring
  have hmain := eLpNorm_prod_le_of_fiber (ν₁ := P) (ν₂ := P)
    (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j)) hFm q
    (by linarith) (fun y => ENNReal.ofReal C0 * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * a y)
    (fun y => ENNReal.ofReal C0 * ENNReal.ofReal q * b y) (ham.const_mul _) (hbm.const_mul _) hfib
  refine hmain.trans (le_of_eq ?_)
  rw [lpn_const_mul _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) _ _ hq0, lpn_const_mul _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) _ _ hq0]
  have hΨ : (∫⁻ y, b y ^ q ∂P) ^ (1 / q) = eLpNorm (fun p : (Fin N → α) × (Fin N → α) =>
      ⨆ i, ‖(N : ℝ)⁻¹ * ∑ j, H (p.1 i) (p.2 j)‖ₑ) (ENNReal.ofReal q) (P.prod P) := by
    change _ = eLpNorm (fun p : (Fin N → α) × (Fin N → α) => ⨆ i, ‖φ p.2 (p.1 i)‖ₑ)
      (ENNReal.ofReal q) (P.prod P)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt hΨm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, lintegral_prod_symm _ (hΨm.eNorm.pow_const _).aemeasurable]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [hb_eq y, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    rfl
  rw [hΨ]
  simp only [ha]
  ring


open scoped ENNReal

/-- Pure `ℝ≥0∞` arithmetic combining the three bounds with `N^{1/q} ≤ e`. -/
theorem glz_assembly_arith (cA cC cB e q : ℝ) (N : ℕ) (hN : 1 ≤ N) (hq : 2 ≤ q) (hcA : 0 ≤ cA)
    (hcC : 0 ≤ cC) (hcB : 0 ≤ cB) (he : 1 ≤ e)
    (S X Y n1 n2 n3 n4 : ℝ≥0∞)
    (hA : S ≤ ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * X +
      ENNReal.ofReal q * Y))
    (hC : X ≤ ENNReal.ofReal cC * (ENNReal.ofReal (1 / Real.sqrt N) * n1 +
      ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * n2 + ENNReal.ofReal (q / N) * n3))
    (hB : Y ≤ ENNReal.ofReal e * ENNReal.ofReal cB *
      (ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * n3 + ENNReal.ofReal (q / N) * n4)) :
    S ≤ ENNReal.ofReal (cA * (cC + e * cB)) *
      (ENNReal.ofReal (Real.sqrt q) * n1 + ENNReal.ofReal q * n2 +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * n3 + ENNReal.ofReal (q ^ 2 / N) * n4) := by
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hq32 : q ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
  have hqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  refine hA.trans ?_
  have step : ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * X +
      ENNReal.ofReal q * Y) ≤ ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) *
      (ENNReal.ofReal cC * (ENNReal.ofReal (1 / Real.sqrt N) * n1 +
      ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * n2 + ENNReal.ofReal (q / N) * n3)) +
      ENNReal.ofReal q * (ENNReal.ofReal e * ENNReal.ofReal cB *
      (ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * n3 + ENNReal.ofReal (q / N) * n4))) := by
    gcongr
  refine step.trans ?_
  have key : ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) *
      (ENNReal.ofReal cC * (ENNReal.ofReal (1 / Real.sqrt N) * n1 +
      ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * n2 + ENNReal.ofReal (q / N) * n3)) +
      ENNReal.ofReal q * (ENNReal.ofReal e * ENNReal.ofReal cB *
      (ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * n3 + ENNReal.ofReal (q / N) * n4))) =
      ENNReal.ofReal (cA * cC * Real.sqrt q) * n1 + ENNReal.ofReal (cA * cC * q) * n2 +
      ENNReal.ofReal (cA * (cC + e * cB) * (q ^ (3 / 2 : ℝ) / Real.sqrt N)) * n3 +
      ENNReal.ofReal (cA * e * cB * (q ^ 2 / N)) * n4 := by
    have e1 : cA * (Real.sqrt q * Real.sqrt N) * cC * (1 / Real.sqrt N) = cA * cC * Real.sqrt q := by
      field_simp
    have e2 : cA * (Real.sqrt q * Real.sqrt N) * cC * (Real.sqrt q / Real.sqrt N) = cA * cC * q := by
      rw [show cA * (Real.sqrt q * Real.sqrt N) * cC * (Real.sqrt q / Real.sqrt N) =
        cA * cC * (Real.sqrt q * Real.sqrt q) by field_simp, hqq]
    have e3 : cA * (Real.sqrt q * Real.sqrt N) * cC * (q / N) +
        cA * q * e * cB * (Real.sqrt q / Real.sqrt N) =
        (cA * cC + cA * e * cB) * (q ^ (3 / 2 : ℝ) / Real.sqrt N) := by
      have key3 : ∀ t : ℝ, 0 < t → t * t = N →
          cA * (Real.sqrt q * t) * cC * (q / N) + cA * q * e * cB * (Real.sqrt q / t) =
          (cA * cC + cA * e * cB) * (q * Real.sqrt q / t) := by
        intro t ht htN
        rw [← htN]; field_simp
      rw [hq32]; exact key3 _ hs hsq
    have e4 : cA * q * e * cB * (q / N) = cA * e * cB * (q ^ 2 / N) := by ring
    simp only [mul_add, ← mul_assoc]
    simp (disch := positivity) only [← ENNReal.ofReal_mul]
    have p3 : 0 ≤ cA * (Real.sqrt q * Real.sqrt N) * cC * (q / N) := by positivity
    have p5 : 0 ≤ cA * q * e * cB * (Real.sqrt q / Real.sqrt N) := by
      have : 0 ≤ e := by linarith
      positivity
    have e3' : ENNReal.ofReal ((cA * cC + cA * e * cB) * (q ^ (3 / 2 : ℝ) / Real.sqrt N)) =
        ENNReal.ofReal (cA * (Real.sqrt q * Real.sqrt N) * cC * (q / N)) +
        ENNReal.ofReal (cA * q * e * cB * (Real.sqrt q / Real.sqrt N)) := by
      rw [← e3, ENNReal.ofReal_add p3 p5]
    rw [e1, e2, e4, e3']
    ring
  -- termwise comparison
  have he0 : 0 ≤ e := by linarith
  rw [key]
  have hK : ENNReal.ofReal (cA * (cC + e * cB)) *
      (ENNReal.ofReal (Real.sqrt q) * n1 + ENNReal.ofReal q * n2 +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * n3 + ENNReal.ofReal (q ^ 2 / N) * n4) =
      ENNReal.ofReal (cA * (cC + e * cB) * Real.sqrt q) * n1 +
      ENNReal.ofReal (cA * (cC + e * cB) * q) * n2 +
      ENNReal.ofReal (cA * (cC + e * cB) * (q ^ (3 / 2 : ℝ) / Real.sqrt N)) * n3 +
      ENNReal.ofReal (cA * (cC + e * cB) * (q ^ 2 / N)) * n4 := by
    simp (disch := positivity) only [ENNReal.ofReal_mul, mul_add, ← mul_assoc]
  rw [hK]
  have pcc : 0 ≤ cA * cC := mul_nonneg hcA hcC
  have pe : 0 ≤ cA * e * cB := by positivity
  have hle : ∀ x y : ℝ, x ≤ y → ∀ n : ℝ≥0∞, ENNReal.ofReal x * n ≤ ENNReal.ofReal y * n :=
    fun x y h n => mul_le_mul_left (ENNReal.ofReal_le_ofReal h) n
  have hb0 : 0 ≤ e * cB := mul_nonneg he0 hcB
  refine add_le_add (add_le_add (add_le_add (hle _ _ ?_ _) (hle _ _ ?_ _)) ?_) (hle _ _ ?_ _)
  · have := Real.sqrt_nonneg q; nlinarith [mul_nonneg hcA hb0]
  · nlinarith [mul_nonneg hcA hb0]
  · exact le_of_eq (by rfl)
  · have : 0 ≤ q ^ 2 / N := by positivity
    nlinarith [mul_nonneg hcA hcC]

/-- Moment bound for `y ↦ ‖N⁻¹ ∑_j H(·, y_j)‖_{L²(μ)}` (item 4, open; GLZ Prop. 3.2 / Thm 3.3 applied
to `g(y,y') = ∫ H(x,y) H(x,y') dμ(x)`, which is degenerate with `‖g‖_op = ‖H‖_op²`,
`‖g‖_∞ ≤ ‖H‖_row²`; diagonal by Rosenthal; two uses of Talagrand). -/
theorem glz_phi_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤),
      (∫⁻ y : Fin N → α, (eLpNorm (fun z => (N : ℝ)⁻¹ * ∑ j, H z (y j)) 2 μ) ^ q
          ∂(Measure.pi (fun _ : Fin N => μ))) ^ (1 / q) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (1 / Real.sqrt N) * HNorm2 μ H +
            ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * opNormL2 μ H +
            ENNReal.ofReal (q / N) * rowNorm μ H) := by
  sorry

/-- Maximal term (item 5, open): `‖max_i |N⁻¹ ∑_j H(x_i, y_j)|‖_q ≤ N^{1/q} C (√q N^{-1/2}
‖H‖_row + q N⁻¹ ‖H‖_∞)`. Hint: `max ≤ ℓ^q`-sum, Fubini over `x_i`, and `rosenthal_pinelis_moment`
in the `y`-variables for each fixed `x` (`‖max_j |H(x,y_j)|‖_q ≤ ‖H‖_∞`, `∫ H(x,·)² ≤ row²`). -/
theorem glz_max_term :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤),
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) =>
            ⨆ i, ‖(N : ℝ)⁻¹ * ∑ j, H (p.1 i) (p.2 j)‖ₑ) (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal ((N : ℝ) ^ (1 / q)) * ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q / N) * supNorm H) := by
  sorry

/-- The theorem for `q < log N` (open): needs the supremum form of Talagrand's inequality
(`talagrand_moment`) to avoid the `N^{1/q}` loss of `glz_max_term`, as in [GLZ, Prop. 3.2]. -/
theorem glz_decoupled_moment_small_q :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (_ : q < Real.log N) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤),
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j))
          (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  sorry

/-- Decoupled GLZ (R4.3.2, A.I6.4): an absolute constant `C` bounds the `L^q` norm of the
decoupled normalised U-statistic by the four-norm expression of `eq:glz`. -/
theorem glz_decoupled_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0),
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j))
          (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  obtain ⟨cA, hcA, hA⟩ := glz_conditional_rosenthal.{u}
  obtain ⟨cC, hcC, hC⟩ := glz_phi_moment.{u}
  obtain ⟨cB, hcB, hB⟩ := glz_max_term.{u}
  obtain ⟨cS, hcS, hS⟩ := glz_decoupled_moment_small_q.{u}
  have hK : 0 < cA * (cC + Real.exp 1 * cB) := by positivity
  refine ⟨max cS (cA * (cC + Real.exp 1 * cB)), lt_max_of_lt_left hcS, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hCpos : 0 < max cS (cA * (cC + Real.exp 1 * cB)) := lt_max_of_lt_left hcS
  by_cases hsup : supNorm H < ⊤
  swap
  · have htop : supNorm H = ⊤ := not_lt_top_iff.1 hsup
    have h1 : ENNReal.ofReal (q ^ 2 / N) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have h2 : ENNReal.ofReal (max cS (cA * (cC + Real.exp 1 * cB))) ≠ 0 := by
      exact (ENNReal.ofReal_pos.2 hCpos).ne'
    rw [htop, ENNReal.mul_top h1, add_top, ENNReal.mul_top h2]
    exact le_top
  by_cases hlog : q < Real.log N
  · refine (hS α μ N hN q hq hlog H hm hs hc hsup).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  · have hlog' : Real.log N ≤ q := not_lt.1 hlog
    have hAx := hA α μ N q hq H hm hs hc hsup
    have hCx := hC α μ N hN q hq H hm hs hc hsup
    have hBx := hB α μ N hN q hq H hm hs hc hsup
    have he : (N : ℝ) ^ (1 / q) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hN0]
      refine Real.exp_le_exp.2 ?_
      rw [mul_one_div]; exact (div_le_one hq0).2 hlog'
    have hBx' : eLpNorm (fun p : (Fin N → α) × (Fin N → α) =>
            ⨆ i, ‖(N : ℝ)⁻¹ * ∑ j, H (p.1 i) (p.2 j)‖ₑ) (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal cB *
          (ENNReal.ofReal (Real.sqrt q / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q / N) * supNorm H) := by
      refine hBx.trans ?_
      exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _) _
    have := glz_assembly_arith cA cC cB (Real.exp 1) q N hN hq hcA.le hcC.le hcB.le
      (Real.one_le_exp (by norm_num)) _ _ _ _ _ _ _ hAx hCx hBx'
    refine this.trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
end CoulombCutoff
