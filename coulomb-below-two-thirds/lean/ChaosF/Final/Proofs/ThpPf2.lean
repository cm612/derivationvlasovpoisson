module

public import ChaosF.Final.Proofs.ThpPf1
public import CoulombCutoff.Infra.VP.Apriori.Energy
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
/-- Pointwise domination `pfFn ≤ pfH1 + pfH2` (M). -/
theorem pfFn_le {c : ℝ} (hc : 0 < c) {P p : ℝ} (hP : 1 ≤ P) (hp : 0 < p) (V w : Pos) :
    pfFn c P p V w ≤ pfH1 c P p w + pfH2 V w := by
  have h1 := pfH1_nonneg hp c P w
  have h2 := pfH2_nonneg V w
  unfold pfFn
  split_ifs with hcond
  swap
  · linarith
  obtain ⟨ha, hb⟩ := hcond
  set a := ‖w‖ with hadef
  set b := ‖w - V‖ with hbdef
  have ha0 : 0 < a := hp.trans_le ha
  have hb0 : 0 < b := hp.trans_le hb
  have hτ0 := pfTau_nonneg c P w
  have hτ1 := pfTau_le_one hc P w
  have er2 : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by rw [Real.rpow_neg ha0.le, Real.rpow_two]
  have er1 : b ^ (-(1 : ℝ)) = b⁻¹ := by rw [Real.rpow_neg hb0.le, Real.rpow_one]
  have er3 : a ^ (-(3 : ℝ)) = (a ^ 3)⁻¹ := by
    rw [Real.rpow_neg ha0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [er2, er1]
  by_cases hcase : a ≤ 2 * b
  · -- region `|w - V| ≥ |w|/2`
    have hle : pfTau c P w * (a ^ 2)⁻¹ * b⁻¹ ≤ 2 * (pfTau c P w * (a ^ 3)⁻¹) := by
      have : b⁻¹ ≤ 2 * a⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ hb0]
        field_simp
        linarith
      calc pfTau c P w * (a ^ 2)⁻¹ * b⁻¹ ≤ pfTau c P w * (a ^ 2)⁻¹ * (2 * a⁻¹) := by gcongr
        _ = 2 * (pfTau c P w * (a ^ 3)⁻¹) := by field_simp
    refine hle.trans ?_
    unfold pfH1
    by_cases ha2 : a ≤ 2 * P
    · have hin : a ∈ Icc p (2 * P) := ⟨ha, ha2⟩
      rw [Set.indicator_of_mem hin, er3]
      have : 0 ≤ Real.exp (-((c / 2) * a)) := (Real.exp_pos _).le
      have h3 : 0 ≤ (a ^ 3)⁻¹ := by positivity
      nlinarith
    · push Not at ha2
      have hin : a ∉ Icc p (2 * P) := fun h => absurd h.2 (not_le.2 ha2)
      rw [Set.indicator_of_notMem hin]
      have h3 : (a ^ 3)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        exact one_le_pow₀ (by linarith)
      have h4 := pfTau_le_exp hc (P := P) (w := w) ha2.le
      calc 2 * (pfTau c P w * (a ^ 3)⁻¹) ≤ 2 * (Real.exp (-((c / 2) * a)) * 1) := by
            gcongr
        _ ≤ _ := by simp only [mul_one, zero_add]; linarith [pfH2_nonneg V w]
  · -- region `|w - V| < |w|/2`
    push Not at hcase
    have hV : V ≠ 0 := by
      rintro rfl
      simp only [sub_zero] at hbdef
      have : b = a := hbdef.symm ▸ hadef ▸ rfl
      linarith
    have hv : 0 < ‖V‖ := norm_pos_iff.2 hV
    have hv1 : ‖V‖ ≤ a + b := by
      have := norm_sub_le w (w - V)
      simpa [hadef, hbdef, norm_sub_rev] using this
    have hv2 : a ≤ ‖V‖ + b := by
      have := norm_sub_le V (V - w)
      have h' : ‖w‖ ≤ ‖V‖ + ‖w - V‖ := by
        have := norm_add_le V (w - V); simpa using this
      linarith
    have hbV : b < ‖V‖ := by linarith
    have haV : 2 * ‖V‖ / 3 < a := by linarith
    have hmem : w ∈ ball V ‖V‖ := by
      rw [mem_ball, dist_eq_norm]; exact hbV
    have h2eq : pfH2 V w = (9 / 4) * (‖V‖ ^ 2)⁻¹ * b⁻¹ := by
      unfold pfH2
      rw [Set.indicator_of_mem hmem]
      simp only [← hbdef, er1]
    rw [h2eq] at *
    have : (a ^ 2)⁻¹ ≤ (9 / 4) * (‖V‖ ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    calc pfTau c P w * (a ^ 2)⁻¹ * b⁻¹ ≤ 1 * ((9 / 4) * (‖V‖ ^ 2)⁻¹) * b⁻¹ := by
          gcongr
      _ ≤ _ := by linarith


/-- The near-set integrand, majorising `1_{pfSet₂} g |X - y|^{-2}`. -/
noncomputable def pfK₂ (c A P p r : ℝ) (X V : Pos) (ζ : Phase) : ℝ :=
  (pfSet₂ p r X V).indicator (fun ζ : Phase => A * pfTau c P ζ.2 * ‖X - ζ.1‖ ^ (-(2 : ℝ))) ζ

theorem pfK₂_nonneg {c A P p r : ℝ} (hA : 0 ≤ A) (X V : Pos) (ζ : Phase) : 0 ≤ pfK₂ c A P p r X V ζ :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hA (pfTau_nonneg _ _ _))
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Slice of `pfK₂` in `y` for fixed `w` (M): integrable with integral `4π A r · pfFn`. -/
theorem pfK₂_slice {c A P p r : ℝ} (hp : 0 < p) (hr : 0 < r) (X V w : Pos) :
    Integrable (fun y : Pos => pfK₂ c A P p r X V (y, w)) ∧
    ∫ y : Pos, pfK₂ c A P p r X V (y, w) = 4 * Real.pi * A * r * pfFn c P p V w := by
  by_cases hcond : p ≤ ‖w‖ ∧ p ≤ ‖w - V‖
  · obtain ⟨ha, hb⟩ := hcond
    have ha0 : 0 < ‖w‖ := hp.trans_le ha
    have hb0 : 0 < ‖w - V‖ := hp.trans_le hb
    set R : ℝ := r / (‖w‖ ^ 2 * ‖w - V‖) with hR
    have hR0 : 0 < R := by positivity
    have hfun : (fun y : Pos => pfK₂ c A P p r X V (y, w)) =
        fun y => (A * pfTau c P w) *
          (closedBall X R).indicator (fun y : Pos => ‖X - y‖ ^ (-(2 : ℝ))) y := by
      funext y
      unfold pfK₂ pfSet₂
      by_cases hy : ‖y - X‖ ≤ R
      · have hmem : (y, w) ∈ {ζ : Phase | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧
            ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)} := ⟨ha, hb, hy⟩
        have hmem2 : y ∈ closedBall X R := by rw [mem_closedBall, dist_eq_norm]; exact hy
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      · have hmem : (y, w) ∉ {ζ : Phase | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧
            ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)} := fun h => hy h.2.2
        have hmem2 : y ∉ closedBall X R := by rw [mem_closedBall, dist_eq_norm]; exact hy
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2, mul_zero]
    obtain ⟨hi, hint⟩ := integral_closedBall_inv_sq X hR0
    rw [hfun]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, hint]
    have e : pfFn c P p V w = pfTau c P w * ‖w‖ ^ (-(2 : ℝ)) * ‖w - V‖ ^ (-(1 : ℝ)) := by
      unfold pfFn; simp [ha, hb]
    rw [e, hR, Real.rpow_neg ha0.le, Real.rpow_neg hb0.le, Real.rpow_two, Real.rpow_one]
    field_simp
  · have hfun : (fun y : Pos => pfK₂ c A P p r X V (y, w)) = fun _ => 0 := by
      funext y
      unfold pfK₂ pfSet₂
      have : (y, w) ∉ {ζ : Phase | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧
            ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)} := fun h => hcond ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem this]
    rw [hfun]
    refine ⟨integrable_zero _ _ _, ?_⟩
    have e : pfFn c P p V w = 0 := by
      unfold pfFn; simp [hcond]
    rw [e]
    simp


theorem pfFn_nonneg (c P p : ℝ) (V w : Pos) : 0 ≤ pfFn c P p V w := by
  unfold pfFn
  split_ifs
  · exact mul_nonneg (mul_nonneg (pfTau_nonneg _ _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

theorem measurable_pfTau (c P : ℝ) : Measurable (pfTau c P) := by
  unfold pfTau; fun_prop

theorem measurable_pfFn (c P p : ℝ) (V : Pos) : Measurable (pfFn c P p V) := by
  unfold pfFn
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub measurable_const)))
  · exact ((measurable_pfTau c P).mul (measurable_norm.pow_const _)).mul
      ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _)

theorem measurable_pfK₂ (c A P p r : ℝ) (X V : Pos) : Measurable (pfK₂ c A P p r X V) := by
  unfold pfK₂
  refine Measurable.indicator ?_ (measurableSet_pfSet₂ p r X V)
  exact (measurable_const.mul ((measurable_pfTau c P).comp measurable_snd)).mul
    ((measurable_norm.comp (measurable_const.sub measurable_fst)).pow_const _)

/-- Near set (M-H): `∫_{pfSet₂} g |X - y|^{-2} ≤ C₂ A r (1 + log(2P/p))` for
`g ≤ A e^{-c(|w| - P)_+}`. Hint: integrate `y` first: `∫_{|y-X| ≤ R} |y-X|^{-2} = 4πR`, so the
integral is `≤ 4π A r ∫_{|w|,|w-V| ≥ p} τ(w) |w|^{-2} |w-V|^{-1} dw`. Where `|w-V| ≥ |w|/2`:
`≤ 2∫_{|w| ≥ p} τ |w|^{-3} ≤ 8π log(2P/p) + 16π/c³` (`integral_fun_norm_addHaar`). Where
`|w-V| < |w|/2`: `|w| ≥ (2/3)|V|`, `|w - V| < |V|`, `≤ (9/4)|V|^{-2} ∫_{|u|<|V|} |u|^{-1} = 9π/2`
(`integral_rpow_norm_ball`, `s = 1`). -/
theorem setIntegral_pfSet₂_le {c : ℝ} (hc : 0 < c) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (A P p r : ℝ) (g : Phase → ℝ), 0 ≤ A → 1 ≤ P → 0 < p → p ≤ 2 * P →
      0 < r → (∀ ζ, 0 ≤ g ζ) → (∀ ζ, g ζ ≤ A * Real.exp (-(c * max 0 (‖ζ.2‖ - P)))) →
      ∀ X V : Pos, ∫ ζ in pfSet₂ p r X V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤
        C₂ * A * r * (1 + Real.log (2 * P / p)) := by
  set Ic : ℝ := ∫ w : Pos, Real.exp (-((c / 2) * ‖w‖)) with hIc
  have hIc0 : 0 ≤ Ic := integral_nonneg fun w => (Real.exp_pos _).le
  have hexp : Integrable (fun w : Pos => Real.exp (-((c / 2) * ‖w‖))) :=
    integrable_exp_neg_const_mul_norm (half_pos hc)
  refine ⟨4 * Real.pi * (8 * Real.pi + 2 * Ic + 9 * Real.pi / 2), by positivity, ?_⟩
  intro A P p r g hA hP hp hpP hr hg0 hgA X V
  have hann := integral_annulus hp hpP
  have hH1 : Integrable (pfH1 c P p) := (hann.1.add hexp).const_mul 2
  have hH2 : Integrable (pfH2 V) := by
    by_cases hV : V = 0
    · have : pfH2 V = fun _ => 0 := by
        funext w
        unfold pfH2
        simp [hV]
      rw [this]; exact integrable_zero _ _ _
    · have hv : 0 < ‖V‖ := norm_pos_iff.2 hV
      exact (integral_ball_inv V hv).1.const_mul _
  have hH2int : ∫ w, pfH2 V w ≤ 9 * Real.pi / 2 := by
    by_cases hV : V = 0
    · have : pfH2 V = fun _ => 0 := by
        funext w
        unfold pfH2
        simp [hV]
      rw [this]; simp; positivity
    · have hv : 0 < ‖V‖ := norm_pos_iff.2 hV
      unfold pfH2
      rw [integral_const_mul, (integral_ball_inv V hv).2]
      refine le_of_eq ?_
      field_simp
      norm_num
  have hH1int : ∫ w, pfH1 c P p w = 2 * (4 * Real.pi * Real.log (2 * P / p) + Ic) := by
    unfold pfH1
    rw [integral_const_mul, integral_add hann.1 hexp, hann.2]
  have hk₂m := measurable_pfK₂ c A P p r X V
  have hk₂i : Integrable (pfK₂ c A P p r X V) := by
    show Integrable (pfK₂ c A P p r X V) ((volume : Measure Pos).prod (volume : Measure Pos))
    rw [integrable_prod_iff' hk₂m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun w => (pfK₂_slice hp hr X V w).1, ?_⟩
    have : (fun w : Pos => ∫ y : Pos, ‖pfK₂ c A P p r X V (y, w)‖) =
        fun w => 4 * Real.pi * A * r * pfFn c P p V w := by
      funext w
      rw [← (pfK₂_slice (c := c) (A := A) (P := P) hp hr X V w).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (pfK₂_nonneg hA X V _)]
    rw [this]
    refine Integrable.mono' ((hH1.add hH2).const_mul (4 * Real.pi * A * r)) 
      ((measurable_pfFn c P p V).const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pfFn_nonneg _ _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (pfFn_le hc hP hp V w) (by positivity)
  -- compare with `pfK₂`
  have hstep1 : ∫ ζ in pfSet₂ p r X V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤
      ∫ ζ, pfK₂ c A P p r X V ζ := by
    rw [← integral_indicator (measurableSet_pfSet₂ p r X V)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ => ?_) hk₂i
      (Filter.Eventually.of_forall fun ζ => ?_)
    · exact Set.indicator_nonneg (fun ζ _ => mul_nonneg (hg0 _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    · unfold pfK₂
      by_cases hζ : ζ ∈ pfSet₂ p r X V
      · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
        exact mul_le_mul_of_nonneg_right (hgA ζ) (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ]
  refine hstep1.trans ?_
  have hstep2 : ∫ ζ, pfK₂ c A P p r X V ζ = ∫ w : Pos, 4 * Real.pi * A * r * pfFn c P p V w := by
    have : ∫ ζ : Phase, pfK₂ c A P p r X V ζ = ∫ w : Pos, ∫ y : Pos, pfK₂ c A P p r X V (y, w) :=
      MeasureTheory.integral_prod_symm _ hk₂i
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    exact (pfK₂_slice hp hr X V w).2
  rw [hstep2, integral_const_mul]
  have hfnle : ∫ w, pfFn c P p V w ≤ ∫ w, (pfH1 c P p w + pfH2 V w) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => pfFn_nonneg _ _ _ _ _)
      (hH1.add hH2) (Filter.Eventually.of_forall fun w => pfFn_le hc hP hp V w)
  rw [integral_add hH1 hH2, hH1int] at hfnle
  have hlog : 0 ≤ Real.log (2 * P / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hAr : 0 ≤ 4 * Real.pi * A * r := by positivity
  calc 4 * Real.pi * A * r * ∫ w, pfFn c P p V w
      ≤ 4 * Real.pi * A * r * (2 * (4 * Real.pi * Real.log (2 * P / p) + Ic) + 9 * Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (hfnle.trans (by linarith)) hAr
    _ ≤ _ := by
        have : 0 ≤ A * r := by positivity
        nlinarith [mul_nonneg this (mul_nonneg hIc0 hlog), mul_nonneg this (mul_nonneg Real.pi_pos.le hlog),
          mul_nonneg this Real.pi_pos.le, mul_nonneg this hIc0, Real.pi_pos]


open intervalIntegral in
/-- The model integral `∫_c^d max(δ, |τ|)^{-2} dτ ≤ 4/δ` (M): `2/δ` from `[-δ, δ]` and `1/δ`
from each tail. -/
theorem integral_max_inv_sq_le {δ : ℝ} (hδ : 0 < δ) {c d : ℝ} (hcd : c ≤ d) :
    ∫ τ in c..d, (max δ |τ|) ^ (-2 : ℤ) ≤ 4 / δ := by
  set k : ℝ → ℝ := fun τ => (max δ |τ|) ^ (-2 : ℤ) with hk
  have hpos : ∀ τ : ℝ, 0 < max δ |τ| := fun τ => lt_max_of_lt_left hδ
  have hkc : Continuous k :=
    (continuous_const.max continuous_abs).zpow₀ _ (fun τ => Or.inl (hpos τ).ne')
  have hk0 : ∀ τ, 0 ≤ k τ := fun τ => zpow_nonneg (hpos τ).le _
  set R : ℝ := max (max |c| |d|) δ with hR
  have hRδ : δ ≤ R := le_max_right _ _
  have hcR : -R ≤ c := by
    have : |c| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    linarith [neg_abs_le c]
  have hdR : d ≤ R := by
    have : |d| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    linarith [le_abs_self d]
  have h1 : ∫ τ in c..d, k τ ≤ ∫ τ in (-R)..R, k τ :=
    intervalIntegral.integral_mono_interval hcR hcd hdR
      (Filter.Eventually.of_forall hk0) (hkc.intervalIntegrable _ _)
  refine h1.trans ?_
  have hsplit : ∫ τ in (-R)..R, k τ = (∫ τ in (-R)..(-δ), k τ) + (∫ τ in (-δ)..δ, k τ) +
      ∫ τ in δ..R, k τ := by
    rw [integral_add_adjacent_intervals (hkc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hkc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _)]
  have hmid : ∫ τ in (-δ)..δ, k τ = 2 / δ := by
    have : ∀ τ ∈ uIcc (-δ) δ, k τ = (δ ^ 2)⁻¹ := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      have : max δ |τ| = δ := max_eq_left (abs_le.2 hτ)
      simp [hk, this, zpow_neg]
    rw [integral_congr this]
    simp
    field_simp
    ring
  have hright : ∫ τ in δ..R, k τ = δ⁻¹ - R⁻¹ := by
    have : ∀ τ ∈ uIcc δ R, k τ = τ ^ (-2 : ℤ) := by
      intro τ hτ
      rw [uIcc_of_le hRδ] at hτ
      have : max δ |τ| = τ := by
        rw [abs_of_pos (by linarith [hτ.1])]; exact max_eq_right hτ.1
      simp [hk, this]
    rw [integral_congr this, integral_zpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hRδ]; exact fun h => by linarith [h.1]⟩)]
    norm_num
    ring
  have hleft : ∫ τ in (-R)..(-δ), k τ = δ⁻¹ - R⁻¹ := by
    have : ∀ τ ∈ uIcc (-R) (-δ), k τ = τ ^ (-2 : ℤ) := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      have : max δ |τ| = -τ := by
        rw [abs_of_neg (by linarith [hτ.2])]; exact max_eq_right (by linarith [hτ.2])
      simp [hk, this]
    rw [integral_congr this, integral_zpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le (by linarith)]; exact fun h => by linarith [h.2]⟩)]
    norm_num
    ring
  rw [hsplit, hmid, hright, hleft]
  have : 0 ≤ R⁻¹ := by positivity
  have e : 4 / δ = δ⁻¹ + 2 / δ + δ⁻¹ := by field_simp; ring
  rw [e]; linarith


end CoulombCutoff.Thp
