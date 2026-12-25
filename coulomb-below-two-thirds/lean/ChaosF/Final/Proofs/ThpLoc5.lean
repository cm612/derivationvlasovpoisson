module

public import ChaosF.Final.Proofs.ThpLoc4
public import ChaosF.Final.Proofs.ThpLoc3
public import CoulombCutoff.Infra.VP.LocalIteration

/-! # Job T2d, part 2: the iteration step for tail data (Part A `exists_leConstants`,
`IsLocalDatum.isLEClass_const`, `selfField_sub_le_of_flow_sub`) with the tail Hölder bounds.

* `thpT_norm_snd_sub_le`, `thpT_holder_weight`: the mean value theorem on a ball, with the weight
  `e^{-c|v|}` at the base point (replaces `log f_in` Lipschitz).
* `IsLocalDatum'.isLEClass_const'`: the first iterate is in `IsLEClass'`.
* `thpT_disp_le`: velocity displacement of a characteristic is at most `R |s - t|`.
* `exists_leConstants'`: invariance of `IsLEClass'` under one step (Part A `exists_leConstants`).
* `thpT_field_sub_all`: the field difference bound of Part A `selfField_sub_le_of_flow_sub`,
  from `thp_field_sub` (change of variables with the inverse maps) for all `η`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- Velocity part of a difference is bounded by the difference. -/
theorem thpT_norm_snd_sub_le (a w : Phase) : ‖a.2 - w.2‖ ≤ ‖a - w‖ := by
  rw [← Prod.snd_sub]; exact norm_snd_le _

/-- Mean value bound with the tail weight at the base point `a`:
`|f b - f a| ≤ B e^{c|a-b|} e^{-c|a_v|} |a-b|` when `‖Df(w)‖ ≤ B e^{-c|w_v|}`. -/
theorem thpT_holder_weight {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) {fin : Phase → ℝ}
    (hd : ∀ z, DifferentiableAt ℝ fin z)
    (hgrad : ∀ z, ‖fderiv ℝ fin z‖ ≤ B * Real.exp (-(c * ‖z.2‖))) (a b : Phase) :
    ‖fin b - fin a‖ ≤ B * Real.exp (c * ‖a - b‖) * Real.exp (-(c * ‖a.2‖)) * ‖a - b‖ := by
  set d := ‖a - b‖ with hdd
  have hsub : ∀ w ∈ Metric.closedBall a d,
      ‖fderiv ℝ fin w‖ ≤ B * Real.exp (c * d) * Real.exp (-(c * ‖a.2‖)) := by
    intro w hw
    have hwa : ‖a - w‖ ≤ d := by
      have := Metric.mem_closedBall.1 hw
      rw [dist_eq_norm] at this
      rw [hdd, norm_sub_rev]; exact this
    have h1 := thpT_norm_snd_sub_le a w
    have h3 := norm_sub_norm_le a.2 w.2
    have h4 : -(c * ‖w.2‖) ≤ -(c * ‖a.2‖) + c * d := by nlinarith
    calc ‖fderiv ℝ fin w‖ ≤ B * Real.exp (-(c * ‖w.2‖)) := hgrad w
      _ ≤ B * Real.exp (-(c * ‖a.2‖) + c * d) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hB
      _ = B * Real.exp (c * d) * Real.exp (-(c * ‖a.2‖)) := by rw [Real.exp_add]; ring
  have hmem : b ∈ Metric.closedBall a d := by
    rw [Metric.mem_closedBall, dist_eq_norm, hdd, norm_sub_rev]
  have hkey := (convex_closedBall a d).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hd w) hsub (Metric.mem_closedBall_self (norm_nonneg _)) hmem
  rw [norm_sub_rev b a] at hkey
  exact hkey

/-- The first iterate `f_in` is in the tail class (Part A `IsLocalDatum.isLEClass_const`): the
Hölder bound comes from the mean value theorem with the weight `e^{-c|v|}`. -/
theorem IsLocalDatum'.isLEClass_const' {A c δ α B₁ H₀ : ℝ} {fin : Phase → ℝ}
    (hfin : IsLocalDatum' A c fin) (hB : ∀ z, ‖fderiv ℝ fin z‖ ≤ B₁ * Real.exp (-(c * ‖z.2‖)))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hH : B₁ * Real.exp c ≤ H₀) :
    IsLEClass' δ A c H₀ α (fun _ => fin) := by
  have hc := hfin.c_pos
  have hA : 0 < A := by
    have h1 := hfin.pos 0
    have h2 := hfin.le_exp 0
    have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
    by_contra h
    push Not at h
    nlinarith
  have hB0 : 0 ≤ B₁ := by
    have h := (norm_nonneg _).trans (hB 0)
    have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
    by_contra h4
    push Not at h4
    nlinarith
  have hH0 : 0 ≤ H₀ := (mul_nonneg hB0 (Real.exp_pos c).le).trans hH
  have hdiff : ∀ z, DifferentiableAt ℝ fin z := fun z => (hfin.contDiff.differentiable one_ne_zero) z
  refine ⟨fun t => rfl, hfin.contDiff.continuous.comp continuous_snd, fun _ z => hfin.pos z,
    fun _ z => ?_, fun _ => hfin.integrable, fun _ => hfin.integral_eq_one, hH0, fun _ z z' hzz => ?_⟩
  · refine (hfin.le_exp z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le)
    have : max 0 (‖z.2‖ - 1) ≤ ‖z.2‖ := max_le (norm_nonneg _) (by linarith)
    nlinarith [hfin.c_pos]
  · rw [← Real.norm_eq_abs]
    have h := thpT_holder_weight hc hB0 hdiff hB z z'
    rw [norm_sub_rev] at h
    have hr : ‖z - z'‖ ≤ ‖z - z'‖ ^ α := Real.self_le_rpow_of_le_one (norm_nonneg _) hzz hα1
    have hr0 : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hP : ‖z - z'‖ ≤ 1 := hzz
    have e1 : Real.exp (c * ‖z - z'‖) ≤ Real.exp c :=
      Real.exp_le_exp.2 (by nlinarith)
    have hE : 0 ≤ Real.exp (-(c * ‖z.2‖)) := (Real.exp_pos _).le
    calc _ ≤ B₁ * Real.exp (c * ‖z - z'‖) * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ := h
      _ ≤ B₁ * Real.exp c * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ := by gcongr
      _ ≤ B₁ * Real.exp c * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ α := by gcongr
      _ ≤ H₀ * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ α := by gcongr

/-- Velocity displacement of a characteristic of a bounded field: `|v(s, t, z) - v_z| ≤ R |s - t|`. -/
theorem thpT_disp_le {ω R : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (hER : ∀ r x, ‖selfField ω f r x‖ ≤ R) (s t : ℝ)
    (z : Phase) : ‖(φ s t z).2 - z.2‖ ≤ R * |s - t| := by
  have hd : ∀ r ∈ (univ : Set ℝ), HasDerivWithinAt (fun r => (φ r t z).2)
      (selfField ω f r (φ r t z).1) univ r := fun r _ => by
    have h : HasDerivAt (fun r => (φ r t z).2) (selfField ω f r (φ r t z).1) r :=
      (hφ.deriv t z r).snd
    exact h.hasDerivWithinAt
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun r _ => hER r _) (mem_univ t) (mem_univ s)
  simp only [hφ.self] at this
  rw [Real.norm_eq_abs] at this
  exact this

/-- Velocity displacement of a characteristic over times `|τ| ≤ δ`, with `R δ ≤ 1`. -/
theorem thpT_vel_le {ω R δ : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (hER : ∀ r x, ‖selfField ω f r x‖ ≤ R) (hR0 : 0 ≤ R)
    (hRδ : R * δ ≤ 1) (τ : ℝ) (hτ : |τ| ≤ δ) (z : Phase) : ‖(φ 0 τ z).2 - z.2‖ ≤ 1 :=
  (thpT_disp_le hφ hER 0 τ z).trans <| by
    rw [zero_sub, abs_neg]
    exact (mul_le_mul_of_nonneg_left hτ hR0).trans hRδ

/-- Invariance of the tail class under one iteration step (Part A `exists_leConstants`): `δ, α, Cφ`
depend only on `ω, A, c`; the output Hölder constant is `B₁ e^{c(Cφ+1)} Cφ`. The Hölder bound of
`fin ∘ φ_{0,τ}` at distance `≤ 1` uses the mean value theorem on the ball of radius
`d = |φ z - φ z'| ≤ Cφ |z - z'|^α` (`thpT_holder_weight`) and the weight comparison
`e^{-c|(φ z)_v|} ≤ e^c e^{-c|z_v|}` (`thpT_disp_le`). -/
theorem exists_leConstants' {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α Cφ : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ 1 ≤ Cφ ∧
      (∃ R : ℝ, 0 < R ∧ R * δ ≤ 1 ∧
        ∀ (H₀ : ℝ) (f : ℝ → Phase → ℝ), IsLEClass' δ A c H₀ α f → ∀ t x,
          ‖selfField ω f t x‖ ≤ R) ∧
      ∀ (fin : Phase → ℝ) (B₁ H₀ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsLocalDatum' A c fin → (∀ z, ‖fderiv ℝ fin z‖ ≤ B₁ * Real.exp (-(c * ‖z.2‖))) →
      IsLEClass' δ A c H₀ α f → IsVlasovCharacteristic ω f φ →
      (∀ s t r z, φ s t (φ t r z) = φ s r z) →
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) →
      (∀ s t, MeasurePreserving (φ s t) volume volume) →
      IsLEClass' δ A c (B₁ * Real.exp (c * (Cφ + 1)) * Cφ) α
        (fun t z => fin (φ 0 (clampLE δ t) z)) := by
  obtain ⟨R, L₀, hR, hL₀, hB⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  set δ := 1 / R with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨α, C, hα0, hα1, hC0, hH⟩ := characteristic_holder_of_logLipschitz R L₀ (2 * δ)
  have hRb : ∀ (H₀' : ℝ) (f : ℝ → Phase → ℝ), IsLEClass' δ A c H₀' α f → ∀ t x,
      ‖selfField ω f t x‖ ≤ R := fun H₀' f hf' t x => by
    obtain ⟨K', -, hK'⟩ := hB α H₀' hα0 hα1
    exact (hK' δ f hf' t).1 x
  refine ⟨δ, α, max C 1, hδ0, hα0, hα1, le_max_right _ _,
    ⟨R, hR, le_of_eq (by rw [hδ]; exact mul_one_div_cancel hR.ne'), hRb⟩,
    fun fin B₁ H₀ f φ hfin hB₁ hf hφ hgrp hφc hmp => ?_⟩
  obtain ⟨K₁, -, hK⟩ := hB α H₀ hα0 hα1
  have hER : ∀ τ x, ‖selfField ω f τ x‖ ≤ R := fun τ x => (hK δ f hf τ).1 x
  have hA : 0 < A := hf.tail_const_pos'
  have hB0 : 0 ≤ B₁ := by
    have h := (norm_nonneg _).trans (hB₁ 0)
    have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
    by_contra h4
    push Not at h4
    nlinarith
  have hτ := clampLE_mem hδ0.le
  have hvelall : ∀ s w, ‖(φ 0 (clampLE δ s) w).2 - w.2‖ ≤ 1 := by
    intro s w
    refine (thpT_disp_le hφ hER 0 (clampLE δ s) w).trans ?_
    have h1 : |clampLE δ s| ≤ δ := abs_le.2 ⟨(hτ s).1, (hτ s).2⟩
    calc R * |0 - clampLE δ s| = R * |clampLE δ s| := by rw [zero_sub, abs_neg]
      _ ≤ R * δ := mul_le_mul_of_nonneg_left h1 hR.le
      _ = 1 := by rw [hδ]; field_simp
  refine ⟨fun t => ?_, ?_, fun t z => hfin.pos _, fun t z => ?_, fun t => ?_, fun t => ?_,
    ?_, fun t z z' hzz => ?_⟩
  · funext z; rw [clampLE_clampLE]
  · exact hfin.contDiff.continuous.comp (hφc.comp (continuous_const.prodMk
      (((continuous_clampLE δ).comp continuous_fst).prodMk continuous_snd)))
  · refine (hfin.le_exp _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le)
    have hv := hvelall t z
    have h1 := norm_sub_norm_le z.2 (φ 0 (clampLE δ t) z).2
    rw [norm_sub_rev] at h1
    have h2 : ‖z.2‖ - ‖(φ 0 (clampLE δ t) z).2‖ ≤ 1 := h1.trans hv
    have : max 0 (‖z.2‖ - 1) ≤ ‖(φ 0 (clampLE δ t) z).2‖ := max_le (norm_nonneg _) (by linarith)
    nlinarith
  · exact (hmp 0 (clampLE δ t)).integrable_comp_of_integrable hfin.integrable
  · have hm := (hmp 0 (clampLE δ t)).map_eq
    have := integral_map (μ := volume) (hmp 0 (clampLE δ t)).measurable.aemeasurable (f := fin)
      (by rw [hm]; exact hfin.contDiff.continuous.aestronglyMeasurable)
    rw [hm] at this
    rw [← this]; exact hfin.integral_eq_one
  · exact mul_nonneg (mul_nonneg hB0 (Real.exp_pos _).le) (le_trans zero_le_one (le_max_right _ _))
  · show |fin (φ 0 (clampLE δ t) z) - fin (φ 0 (clampLE δ t) z')| ≤ _
    have hdiff : ∀ w, DifferentiableAt ℝ fin w := fun w =>
      (hfin.contDiff.differentiable one_ne_zero) w
    have hhold := hH ω f φ hφ (fun s t z => by rw [hgrp, hφ.self]) (-δ) δ (by linarith)
      (fun τ _ x => hER τ x) (fun τ _ x y => (hK δ f hf τ).2.1 x y) 0
      ⟨by linarith, by linarith⟩ (clampLE δ t) (hτ t) z z' hzz
    have hd := thpT_holder_weight hc hB0 hdiff hB₁ (φ 0 (clampLE δ t) z) (φ 0 (clampLE δ t) z')
    have hQ0 : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hQ1 : ‖z - z'‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hzz hα0.le
    have hDle : ‖φ 0 (clampLE δ t) z - φ 0 (clampLE δ t) z'‖ ≤ max C 1 * ‖z - z'‖ ^ α :=
      hhold.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0)
    have hw : Real.exp (-(c * ‖(φ 0 (clampLE δ t) z).2‖)) ≤
        Real.exp c * Real.exp (-(c * ‖z.2‖)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hv := hvelall t z
      have h1 := norm_sub_norm_le z.2 (φ 0 (clampLE δ t) z).2
      rw [norm_sub_rev] at h1
      have h2 : ‖z.2‖ - ‖(φ 0 (clampLE δ t) z).2‖ ≤ 1 := h1.trans hv
      nlinarith
    have hmax0 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    have hD1 : Real.exp (c * (max C 1 * ‖z - z'‖ ^ α)) ≤ Real.exp (c * max C 1) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hmax0 hQ1) hc.le)
    rw [← Real.norm_eq_abs, norm_sub_rev]
    calc _ ≤ B₁ * Real.exp (c * ‖φ 0 (clampLE δ t) z - φ 0 (clampLE δ t) z'‖) *
          Real.exp (-(c * ‖(φ 0 (clampLE δ t) z).2‖)) * ‖φ 0 (clampLE δ t) z - φ 0 (clampLE δ t) z'‖ := hd
      _ ≤ B₁ * Real.exp (c * (max C 1 * ‖z - z'‖ ^ α)) * (Real.exp c * Real.exp (-(c * ‖z.2‖))) *
          (max C 1 * ‖z - z'‖ ^ α) := by gcongr
      _ ≤ B₁ * Real.exp (c * max C 1) * (Real.exp c * Real.exp (-(c * ‖z.2‖))) *
          (max C 1 * ‖z - z'‖ ^ α) := by gcongr
      _ = B₁ * Real.exp (c * (max C 1 + 1)) * max C 1 * Real.exp (-(c * ‖z.2‖)) *
          ‖z - z'‖ ^ α := by
        rw [show c * (max C 1 + 1) = c * max C 1 + c by ring, Real.exp_add]; ring

/-- Field difference bound (Part A `selfField_sub_le_of_flow_sub`, for all `η ≥ 0`): the
self-consistent fields of `fin ∘ ψᵢ(clamp t)` differ by `Λ η`, from `thp_field_sub` for
`η ≤ 1`, and from the bound `‖E‖ ≤ R` of the class for `η > 1`. The maps `ψᵢ τ, χᵢ τ` are inverse
measure-preserving maps for each time `τ`. -/
theorem thpT_field_sub_all {ω c A B : ℝ} (hω : ω = 1 ∨ ω = -1) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (fin : Phase → ℝ) (δ H₀ α : ℝ) (ψ₁ ψ₂ χ₁ χ₂ : ℝ → Phase → Phase)
      (t η : ℝ), 0 ≤ δ → IsLocalDatum' A c fin →
      (∀ z, ‖fderiv ℝ fin z‖ ≤ B * Real.exp (-(c * ‖z.2‖))) → 0 < α → α < 1 →
      IsLEClass' δ A c H₀ α (fun t z => fin (ψ₁ (clampLE δ t) z)) →
      IsLEClass' δ A c H₀ α (fun t z => fin (ψ₂ (clampLE δ t) z)) →
      (∀ τ, MeasurePreserving (ψ₁ τ) volume volume ∧ MeasurePreserving (ψ₂ τ) volume volume ∧
        MeasurePreserving (χ₁ τ) volume volume ∧ MeasurePreserving (χ₂ τ) volume volume) →
      (∀ τ, (∀ y, ψ₁ τ (χ₁ τ y) = y) ∧ (∀ z, χ₁ τ (ψ₁ τ z) = z) ∧
        (∀ y, ψ₂ τ (χ₂ τ y) = y) ∧ (∀ z, χ₂ τ (ψ₂ τ z) = z)) →
      (∀ τ, |τ| ≤ δ → ∀ z, ‖(ψ₁ τ z).2 - z.2‖ ≤ 1 ∧ ‖(ψ₂ τ z).2 - z.2‖ ≤ 1) →
      0 ≤ η → (∀ z, ‖ψ₁ (clampLE δ t) z - ψ₂ (clampLE δ t) z‖ ≤ η) →
      (∀ y, ‖χ₁ (clampLE δ t) y - χ₂ (clampLE δ t) y‖ ≤ η) → ∀ x : Pos,
      ‖selfField ω (fun t z => fin (ψ₁ (clampLE δ t) z)) t x -
        selfField ω (fun t z => fin (ψ₂ (clampLE δ t) z)) t x‖ ≤ Λ * η := by
  obtain ⟨Λ₀, hΛ₀0, hΛ₀⟩ := thp_field_sub (ω := ω) (c := c) (A := A) (B := B) hc hB
  obtain ⟨R, L₀, hR, -, hBS⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  refine ⟨max (2 * R) Λ₀, le_max_of_le_left (by linarith), fun fin δ H₀ α ψ₁ ψ₂ χ₁ χ₂ t η
    hδ0 hfin hB₁ hα0 hα1 h₁ h₂ hmp inv hdisp hη0 hη hχη x => ?_⟩
  rcases le_or_gt η 1 with hη1 | hη1
  · have key := hΛ₀ fin (ψ₁ (clampLE δ t)) (ψ₂ (clampLE δ t)) (χ₁ (clampLE δ t))
      (χ₂ (clampLE δ t)) η (fun z => (hfin.pos z).le) (fun z => hfin.le_exp z)
      (fun z => hfin.contDiff.differentiable one_ne_zero z) hB₁ hfin.integrable
      hfin.integral_eq_one (hmp _).1 (hmp _).2.1 (hmp _).2.2.1 (hmp _).2.2.2
      (inv _).1 (inv _).2.1 (inv _).2.2.1 (inv _).2.2.2
      (fun z => (hdisp _ (abs_clampLE_le hδ0 t).1 z).1)
      (fun z => (hdisp _ (abs_clampLE_le hδ0 t).1 z).2) hη0 hη1 hη hχη x
    have e1 : selfField ω (fun t z => fin (ψ₁ (clampLE δ t) z)) t x =
        kernelConv ω (fun y => ∫ v, fin (ψ₁ (clampLE δ t) (y, v))) x := by
      rw [selfField_eq_kernelConv]; rfl
    have e2 : selfField ω (fun t z => fin (ψ₂ (clampLE δ t) z)) t x =
        kernelConv ω (fun y => ∫ v, fin (ψ₂ (clampLE δ t) (y, v))) x := by
      rw [selfField_eq_kernelConv]; rfl
    rw [e1, e2]
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0)
  · obtain ⟨K₁, -, hK⟩ := hBS α H₀ hα0 hα1
    have e1 := (hK δ _ h₁ t).1 x
    have e2 := (hK δ _ h₂ t).1 x
    calc _ ≤ ‖selfField ω (fun t z => fin (ψ₁ (clampLE δ t) z)) t x‖ +
          ‖selfField ω (fun t z => fin (ψ₂ (clampLE δ t) z)) t x‖ := norm_sub_le _ _
      _ ≤ 2 * R * η := by nlinarith
      _ ≤ max (2 * R) Λ₀ * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0

end CoulombCutoff.Thp
