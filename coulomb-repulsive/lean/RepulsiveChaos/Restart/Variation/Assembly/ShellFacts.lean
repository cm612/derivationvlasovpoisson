module

public import RepulsiveChaos.Restart.Shell.Taylor.GradBound
public import RepulsiveChaos.Restart.Variation.Assembly.Measurable
public import RepulsiveChaos.Restart.Variation.ImpulseMeas
public import RepulsiveChaos.Step.Geometry

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open scoped ENNReal

/-- Monotone integral over `Icc lo hi` of two measurable functions bounded by `M` and nonnegative. -/
lemma setIntegral_Icc_mono_bounded {F₁ F₂ : ℝ → ℝ} {M lo hi : ℝ} (hm1 : Measurable F₁)
    (hm2 : Measurable F₂) (h1 : ∀ u, 0 ≤ F₁ u ∧ F₁ u ≤ M) (h2 : ∀ u, 0 ≤ F₂ u ∧ F₂ u ≤ M)
    (hle : ∀ u, F₁ u ≤ F₂ u) :
    ∫ u in Icc lo hi, F₁ u ≤ ∫ u in Icc lo hi, F₂ u := by
  have hfin : volume (Icc lo hi) ≠ ⊤ := measure_Icc_lt_top.ne
  have hi1 : IntegrableOn F₁ (Icc lo hi) :=
    Measure.integrableOn_of_bounded hfin hm1.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (h1 u).1]; exact (h1 u).2)
  have hi2 : IntegrableOn F₂ (Icc lo hi) :=
    Measure.integrableOn_of_bounded hfin hm2.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (h2 u).1]; exact (h2 u).2)
  exact setIntegral_mono_on hi1 hi2 measurableSet_Icc (fun u _ => hle u)

lemma visitG_bounds (φ : ℝ → ℝ → Phase → Phase) (a b t ball r ell : ℝ) (hr : 0 < r) (hell : 0 ≤ ell)
    (z z' : Phase) (u : ℝ) :
    0 ≤ visitG φ a b t ball r ell z u z' ∧ visitG φ a b t ball r ell z u z' ≤ ell + 1 := by
  unfold visitG
  split_ifs
  · exact ⟨add_nonneg hell (le_min zero_le_one (add_nonneg hr.le (norm_nonneg _))),
      by linarith [min_le_left 1 (r + ‖(φ (max a (min b (t + u))) t z).2
        - (φ (max a (min b (t + u))) t z').2‖)]⟩
  · exact ⟨le_rfl, by linarith⟩

lemma visitG_mono (φ : ℝ → ℝ → Phase → Phase) (a b t ball ball' r ell : ℝ) (hball : ball ≤ ball')
    (hr : 0 < r) (hell : 0 ≤ ell) (z z' : Phase) (u : ℝ) :
    visitG φ a b t ball r ell z u z' ≤ visitG φ a b t ball' r ell z u z' := by
  unfold visitG
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (mul_le_mul_of_nonneg_right hball hr.le)) h2
  · exact add_nonneg hell (le_min zero_le_one (add_nonneg hr.le (norm_nonneg _)))
  · exact le_rfl

/-- The clamped annulus integrand on `[0, c]` (lag window). -/
noncomputable def annK (φ : ℝ → ℝ → Phase → Phase) (c t r ball ell w : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  if |‖(φ (max 0 (min c (t + u))) t z).1 - (φ (max 0 (min c (t + u))) t z').1‖ - r| ≤ ball * r * w ∧
      ‖(φ (max 0 (min c (t + u))) t z).1 - (φ (max 0 (min c (t + u))) t z').1‖ ≤ ball * r then
    ell + min 1 (r + ‖(φ (max 0 (min c (t + u))) t z).2 - (φ (max 0 (min c (t + u))) t z').2‖)
  else 0

lemma annK_bounds (φ : ℝ → ℝ → Phase → Phase) (c t r ball ell w : ℝ) (hr : 0 < r) (hell : 0 ≤ ell)
    (z z' : Phase) (u : ℝ) : 0 ≤ annK φ c t r ball ell w z z' u ∧ annK φ c t r ball ell w z z' u ≤ ell + 1 := by
  unfold annK
  split_ifs
  · exact ⟨add_nonneg hell (le_min zero_le_one (add_nonneg hr.le (norm_nonneg _))),
      by linarith [min_le_left 1 (r + ‖(φ (max 0 (min c (t + u))) t z).2
        - (φ (max 0 (min c (t + u))) t z').2‖)]⟩
  · exact ⟨le_rfl, by linarith⟩

lemma annK_mono (φ : ℝ → ℝ → Phase → Phase) (c t r ball ball' ell w : ℝ) (hball : ball ≤ ball')
    (hr : 0 < r) (hw : 0 ≤ w) (hell : 0 ≤ ell) (z z' : Phase) (u : ℝ) :
    annK φ c t r ball ell w z z' u ≤ annK φ c t r ball' ell w z z' u := by
  unfold annK
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball hr.le) hw),
      h1.2.trans (mul_le_mul_of_nonneg_right hball hr.le)⟩ h2
  · exact add_nonneg hell (le_min zero_le_one (add_nonneg hr.le (norm_nonneg _)))
  · exact le_rfl

lemma annK_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {c t : ℝ}
    (ha : (0:ℝ) ∈ paddedWindow T pad) (hb : c ∈ paddedWindow T pad) (hab : 0 ≤ c)
    (ht : t ∈ paddedWindow T pad) (ball r ell w : ℝ) (z z' : Phase) :
    Measurable (fun u : ℝ => annK φ c t r ball ell w z z' u) := by
  have hp : Measurable (fun u : ℝ => ((z, z', w), u)) := measurable_const.prodMk measurable_id
  have h := (annulus_integrand_measurable hφ ha hb hab ht ball r ell).comp hp
  exact h

lemma shellAnnulus_eq_annK {T pad : ℝ} (φ : ℝ → ℝ → Phase → Phase) (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (ball t w : ℝ) (z z' : Phase) (htT : t ≤ T) (ht0 : 0 ≤ t)
    (hS0 : 0 ≤ lagStart δ N late) (hLp : lagEnd δ N late ≤ pad / 2) :
    shellAnnulus δ N late sh ball φ t z z' w = if sh.crossesCore then sh.r⁻¹ *
      ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        annK φ (T + pad / 2) t sh.r ball (shellEll δ N late sh.r) w z z' u else 0 := by
  by_cases hc : sh.crossesCore
  · unfold shellAnnulus
    rw [if_pos hc, if_pos hc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    have h1 : t + u ≤ T + pad / 2 := by linarith [hu.2, htT, hLp]
    have h0 : 0 ≤ t + u := by linarith [hu.1, hS0, ht0]
    have hcl : max 0 (min (T + pad / 2) (t + u)) = t + u := by
      rw [min_eq_right h1, max_eq_right h0]
    unfold annK
    rw [hcl]
    simp only [relRefPos, relRefVel]
    congr 1
  · unfold shellAnnulus
    rw [if_neg hc, if_neg hc]

/-- (VB2) Monotonicity in `ball` of the visit weight and of the Taylor cost, for `0 < ball ≤ ball'`. -/
theorem shell_ball_mono (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball ball' : ℝ) (h0 : 0 < ball) (hle : ball ≤ ball') :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase,
        shellVisit δ N late sh.r ball φ t z z' ≤ shellVisit δ N late sh.r ball' φ t z z' ∧
        ∀ w : ℝ, 0 ≤ w → shellTaylorCost δ N late sh ball φ t z z' w ≤
          shellTaylorCost δ N late sh ball' φ t z z' w := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  obtain ⟨Ne, hNe⟩ := shell_ell_range δ σ Csh hδ hδ'
  refine ⟨max N₀ Ne, fun N f φ t late sh hN hS z z' => ?_⟩
  have hN1 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : Ne ≤ N := (le_max_right _ _).trans hN
  have hf := hS.data
  have hT0 : 0 < T := hf.T_pos
  have hr0 : 0 < sh.r := hS.valid.1
  have hNpos1 : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hNpos : (0:ℝ) < N := by linarith
  obtain ⟨hellLo, -, -⟩ := hNe N hN2 late sh hS.valid
  have hell0 : 0 ≤ shellEll δ N late sh.r :=
    (by positivity : (0:ℝ) ≤ (N:ℝ)^(-6:ℝ)).trans hellLo
  have hτ : avgTau δ N ≤ pad / 2 := hN₀ N hN1
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos1 (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by
    unfold lagEnd
    split_ifs
    · exact hτ
    · exact hRτ.trans hτ
  have ht0 : 0 ≤ t := hS.time.1
  have htT : t ≤ T := hS.time.2
  have ht : t ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have ha : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hb : T + pad / 2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad / 2 := by linarith
  have hU : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hr0.le) (sq_nonneg _)
  have hpz : Measurable (fun u : ℝ => ((z, z'), u)) := measurable_const.prodMk measurable_id
  have hmV : ∀ b : ℝ, Measurable (fun u : ℝ =>
      visitG φ 0 (T + pad / 2) t b sh.r (shellEll δ N late sh.r) z u z') := by
    intro b
    have h := (visit_integrand_measurable hS.flow.1 ha hb hab ht b sh.r (shellEll δ N late sh.r)).comp hpz
    exact h
  have hmA : ∀ b w : ℝ, Measurable (fun u : ℝ =>
      annK φ (T + pad / 2) t sh.r b (shellEll δ N late sh.r) w z z' u) := fun b w =>
    annK_meas hS.flow.1 ha hb hab ht b sh.r (shellEll δ N late sh.r) w z z'
  have hVis : shellVisit δ N late sh.r ball φ t z z' ≤ shellVisit δ N late sh.r ball' φ t z z' := by
    rw [shellVisit_eq_lag δ N late sh.r ball φ t z z' ht0 htT hS0 hLp,
      shellVisit_eq_lag δ N late sh.r ball' φ t z z' ht0 htT hS0 hLp]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr0.le))
    exact setIntegral_Icc_mono_bounded (M := shellEll δ N late sh.r + 1) (hmV ball) (hmV ball')
      (fun u => visitG_bounds φ 0 (T + pad / 2) t ball sh.r (shellEll δ N late sh.r) hr0 hell0 z z' u)
      (fun u => visitG_bounds φ 0 (T + pad / 2) t ball' sh.r (shellEll δ N late sh.r) hr0 hell0 z z' u)
      (fun u => visitG_mono φ 0 (T + pad / 2) t ball ball' sh.r (shellEll δ N late sh.r) hle hr0 hell0 z z' u)
  have hAnn : ∀ w : ℝ, 0 ≤ w → shellAnnulus δ N late sh ball φ t z z' w ≤
      shellAnnulus δ N late sh ball' φ t z z' w := by
    intro w hw
    rw [shellAnnulus_eq_annK φ δ N late sh ball t w z z' htT ht0 hS0 hLp,
      shellAnnulus_eq_annK φ δ N late sh ball' t w z z' htT ht0 hS0 hLp]
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr0.le)
      exact setIntegral_Icc_mono_bounded (M := shellEll δ N late sh.r + 1) (hmA ball w) (hmA ball' w)
        (fun u => annK_bounds φ (T + pad / 2) t sh.r ball (shellEll δ N late sh.r) w hr0 hell0 z z' u)
        (fun u => annK_bounds φ (T + pad / 2) t sh.r ball' (shellEll δ N late sh.r) w hr0 hell0 z z' u)
        (fun u => annK_mono φ (T + pad / 2) t sh.r ball ball' (shellEll δ N late sh.r) w hle hr0 hw hell0
          z z' u)
    · exact le_rfl
  refine ⟨hVis, fun w hw => ?_⟩
  unfold shellTaylorCost
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hU hw)
  exact add_le_add (mul_le_mul_of_nonneg_left hVis (le_min hw zero_le_one))
    (hAnn (min w 1) (le_min hw zero_le_one))

/-- (VB1) The operator norm of the shell gradient is bounded by the visit weight:
`‖g z z'‖ ≤ B (U/ell) I z z'` for `ball ≥ 8`, from `shell_gradient_bound` (ST9) by
`ContinuousLinearMap.opNorm_le_bound`. -/
theorem gradient_visit_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase, ‖shellGradient δ N late sh f φ t z z'‖ ≤
        B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  obtain ⟨B, hB, N₁, hG⟩ := shell_gradient_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Bv, hBv, N₂, hV⟩ := shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ'
    hCsh ball (by linarith)
  obtain ⟨Ne, hNe⟩ := shell_ell_range δ σ Csh hδ hδ'
  refine ⟨B, hB, max N₁ (max N₂ Ne), ?_⟩
  intro N f φ t late sh hN hS z z'
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2' : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe' : Ne ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hG' := hG N f φ t late sh hN1 hS
  have hI := (hV N f φ t late sh hN2' hS z z').1
  obtain ⟨hellLo, -, -⟩ := hNe N hNe' late sh hS.valid
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by have := hS.two_le; omega : 0 < N)
  have hell : 0 < shellEll δ N late sh.r :=
    (Real.rpow_pos_of_pos hNpos _).trans_le hellLo
  have hU : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hS.valid.1.le) (sq_nonneg _)
  have hM : 0 ≤ B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' :=
    mul_nonneg (mul_nonneg hB.le (div_nonneg hU hell.le)) hI
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun e => ?_)
  rw [Real.norm_eq_abs]
  calc |shellGradient δ N late sh f φ t z z' e|
      ≤ B*shellU δ N sh.r*(‖e‖/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' :=
        hG' z z' e
    _ = B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' * ‖e‖ := by
        ring

/-- (VB9) `stepLength tuning N ≤ spacingD N` for a valid tuning (`c₀, c₁ ≤ 1`). -/
theorem stepLength_le_spacingD (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) :
    stepLength tuning N ≤ spacingD N := by
  have hD : 0 ≤ spacingD N := (spacingD_pos (by omega : 0 < N)).le
  have h1 : tuning.c₀ * spacingD N ≤ spacingD N := mul_le_of_le_one_left hD ht.2.1
  have h2 : tuning.c₁ * (tuning.c₀ * spacingD N) ≤ tuning.c₀ * spacingD N :=
    mul_le_of_le_one_left (mul_nonneg ht.1.le hD) ht.2.2.2.1
  unfold stepLength stepSide
  linarith

/-- (VB10) The clipped impulse is at most `ell + 2 bound` in norm. -/
theorem clip_norm_le_cap (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ ell+2*bound :=
  clip_norm_le_ell ell bound hell hb A

end RepulsiveChaos.VariationAssembly
