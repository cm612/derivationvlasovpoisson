module

public import RieszChaos.ProofsB.Cut.DiscardWeightedRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem cut_discard_weighted_radial {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hf₀ : ∀ z, 0 ≤ f s z)
    {g : Phase → ℝ} (hg : Measurable g)
    {W U V : Pos → ℝ≥0∞} (hW : Measurable W) (hU : Measurable U) (hV : Measurable V)
    (hWg : ∀ z, ENNReal.ofReal (f s z * g z) ≤ W (velocity z))
    {M : ℝ} (hM : 0 ≤ M) (hg₀ : ∀ z, 0 ≤ g z)
    {P : Phase → Phase → ℝ}
    (hP : ∀ z w, ENNReal.ofReal |P z w| ≤
      ENNReal.ofReal (M * g z * g w) *
        (U (position z-position w) * V (velocity z-velocity w))) (z : Phase) :
    (∫⁻ w, ENNReal.ofReal |P z w| ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (M * g z) * ((∫⁻ y : Pos, U y) * ∫⁻ v : Pos, W v * V (velocity z-v)) := by
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (M * g z) * (ENNReal.ofReal (g w) *
        (U (position z-position w) * V (velocity z-velocity w))) ∂vlasovMeasure f s := by
      apply lintegral_mono
      intro w
      change ENNReal.ofReal |P z w| ≤ ENNReal.ofReal (M * g z) * (ENNReal.ofReal (g w) * _)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hM (hg₀ z))]
      exact hP z w
    _ = ENNReal.ofReal (M * g z) * ∫⁻ w, ENNReal.ofReal (g w) *
        (U (position z-position w) * V (velocity z-velocity w)) ∂vlasovMeasure f s :=
      lintegral_const_mul _ (hg.ennreal_ofReal.mul
        ((hU.comp (measurable_const.sub measurable_fst)).mul (hV.comp (measurable_const.sub measurable_snd))))
    _ ≤ _ := mul_le_mul' le_rfl (cut_source_weighted_row hf hf₀ hg hW hU hV hWg z)

theorem cut_discard_speed_window {W : Pos → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ v, W v ≤ ENNReal.ofReal C) {w : ℝ} (hw : 0 ≤ w) (v : Pos) :
    let V := (Metric.ball (0 : Pos) (2*w)).indicator (fun _ => (1 : ℝ≥0∞))
    (∫⁻ y : Pos, W y * V (v-y)) ≤ ENNReal.ofReal ((C * (32*Real.pi/3)) * w^3) := by
  intro V
  have hV : Measurable V := measurable_const.indicator Metric.isOpen_ball.measurableSet
  calc
    _ ≤ ∫⁻ y : Pos, ENNReal.ofReal C * V (v-y) :=
      lintegral_mono fun y => mul_le_mul' (hW y) le_rfl
    _ = ENNReal.ofReal C * ∫⁻ y : Pos, V y := by
      have hm : Measurable (fun y : Pos => V (v-y)) :=
        hV.comp (measurable_const.sub measurable_id)
      calc
        _ = ENNReal.ofReal C * ∫⁻ y : Pos, V (v-y) := lintegral_const_mul _ hm
        _ = _ := congrArg (ENNReal.ofReal C * ·)
          (((volume : Measure Pos).measurePreserving_sub_left v).lintegral_comp hV)
    _ = _ := by
      rw [cut_discard_speed_volume hw, ← ENNReal.ofReal_mul hC]
      congr 1
      ring

theorem cut_discard_short_weighted_row (D : CutTrial) (N : ℕ) (s : ℝ)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 D.T)
    {g : Phase → ℝ} (hg : Measurable g) {W : Pos → ℝ≥0∞} (hW : Measurable W)
    {R : ℝ} (hR : 0 < R) (hR₁ : 2*R ≤ 1)
    (hF₀ : ∀ z, 0 ≤ D.F N s z) (hd : ∀ z, ENNReal.ofReal (D.F N s z * g z) ≤ W (velocity z))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hg₀ : ∀ z, 0 ≤ g z)
    (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C)
    (hMa : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ M * g z * g w) (z : Phase) :
    let d := (D.row.d : ℝ)
    let P := fun x y : Phase =>
      D.χ (‖position x-position y‖/R) * symbolKernel D.α (D.a N) s x y
    (∫⁻ w, ENNReal.ofReal |P z w| ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal ((M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C * R^(1+d)) * g z) := by
  intro d P
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hp (z w : Phase) : ENNReal.ofReal |P z w| ≤ ENNReal.ofReal (M * g z * g w) *
      (cut_tree_radial R d (position z-position w) * (fun _ : Pos => (1:ℝ≥0∞)) (velocity z-velocity w)) := by
    simpa only [mul_one] using cut_discard_cutoff_radial D N s z w hR hR₁ (hMa z w)
  refine (cut_discard_weighted_radial (D.meas N hN s (profileTimeInterval_subset hs)) hF₀ hg hW
    (cut_discard_radial_meas R d) measurable_const hd hM hg₀ hp z).trans ?_
  simp only [mul_one]
  rw [cut_tree_radial_integral hR hd₀]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWint)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hM (hg₀ z))]
  congr 1
  ring

theorem cut_discard_slow_weighted_row (D : CutTrial) (N : ℕ) (s : ℝ)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 D.T)
    {g : Phase → ℝ} (hg : Measurable g) {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hR : 2*signRstar D.row N ≤ 1) (hRw : signRstar D.row N ≤ signW D.row N)
    (hF₀ : ∀ z, 0 ≤ D.F N s z) (hd : ∀ z, ENNReal.ofReal (D.F N s z * g z) ≤ W (velocity z))
    {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (hg₀ : ∀ z, 0 ≤ g z)
    (hWb : ∀ v, W v ≤ ENNReal.ofReal C)
    (hLip : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ S * g z * g w *
      (‖position z-position w‖ + ‖velocity z-velocity w‖)) (z : Phase) :
    let d := (D.row.d : ℝ)
    (∫⁻ v, ENNReal.ofReal |cut_discard_slow D N s z v| ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal ((4*S * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C * (32*Real.pi/3) *
        signRstar D.row N ^ (1+d) * signW D.row N ^ 4) * g z) := by
  intro d
  let w := signW D.row N
  let R := signRstar D.row N
  let V := (Metric.ball (0 : Pos) (2*w)).indicator (fun _ => (1 : ℝ≥0∞))
  have hw : 0 ≤ w := (lengthScale_pos _ hN).le
  have hRp : 0 < R := signRstar_pos D.row hN
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hV : Measurable V := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hM : 0 ≤ 4*S*w := by positivity
  have hp (z y : Phase) : ENNReal.ofReal |cut_discard_slow D N s z y| ≤
      ENNReal.ofReal ((4*S*w) * g z * g y) *
        (cut_tree_radial R d (position z-position y) * V (velocity z-velocity y)) := by
    have hh := cut_discard_slow_radial D N s z y hN hR hRw
      (mul_nonneg (mul_nonneg hS (hg₀ z)) (hg₀ y)) (hLip z y)
    have he : (4*S*w) * g z * g y = 4 * (S*g z*g y) * w := by ring
    rw [he, mul_comm (cut_tree_radial R d _), ← mul_assoc]
    exact hh
  refine (cut_discard_weighted_radial (D.meas N hN s (profileTimeInterval_subset hs)) hF₀ hg hW
    (cut_discard_radial_meas R d) hV hd hM hg₀ hp z).trans ?_
  rw [cut_tree_radial_integral hRp hd₀]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (cut_discard_speed_window hC hWb hw _))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hM (hg₀ z))]
  congr 1
  change _ = 4*S * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C * (32*Real.pi/3) * R^(1+d) * w^4 * g z
  ring

end RieszChaos.ProofsB
