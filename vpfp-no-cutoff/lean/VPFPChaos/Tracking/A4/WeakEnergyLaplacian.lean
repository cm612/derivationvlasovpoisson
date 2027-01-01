module
public import VPFPChaos.Tracking.A4.WeakEnergyIBP
/-!
# A4 support: second-order weighted integration by parts in velocity

This file proves the one-dimensional second-derivative integration-by-parts identity
along a standard velocity direction and assembles the velocity-Laplacian term of the
backward energy identity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Norm bound from an integrable majorant, for continuous integrands. -/
lemma trkA4_integrable_of_continuous_norm_le {g h : Phase → ℝ}
    (hh : Integrable h volume) (hg : Continuous g) (hle : ∀ z, ‖g z‖ ≤ h z) :
    Integrable g volume :=
  trkA4_integrable_of_norm_le hh hg.measurable hle

/-- Line derivative along a fixed direction of the directional derivative of a `C²`
function. -/
lemma trkA4_hasLineDerivAt_fderiv_apply (f : Phase → ℝ) (hf : ContDiff ℝ 2 f)
    (z v w : Phase) :
    HasLineDerivAt ℝ (fun y => fderiv ℝ f y v) (fderiv ℝ (fderiv ℝ f) z w v) z w := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have hdir : DifferentiableAt ℝ (fun y : Phase => fderiv ℝ f y v) z :=
    hD.clm_apply (differentiableAt_const v)
  have hline := hdir.hasFDerivAt.hasLineDerivAt w
  have hfd := trkA4_fderiv_apply_dir f hf z v w
  simpa [hfd] using hline

/-- The squared line derivative of `f` along a fixed direction. -/
lemma trkA4_hasLineDerivAt_sq {f : Phase → ℝ} {f' : ℝ} {z v : Phase}
    (h : HasLineDerivAt ℝ f f' z v) :
    HasLineDerivAt ℝ (fun z => f z ^ 2) (2 * f z * f') z v := by
  have h2 := trkA4_hasLineDerivAt_mul (F := f) (G := f)
    (F' := fun _ => f') (G' := fun _ => f') h h
  convert h2 using 1
  · funext z'
    simp [pow_two]
  · ring

/-- If `d` has norm at most one, a directional first derivative is bounded by the
operator norm of the Fréchet derivative. -/
lemma trkA4_abs_fderiv_dir_le (g : Phase → ℝ) (z d : Phase) (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ g z d| ≤ ‖fderiv ℝ g z‖ := by
  calc |fderiv ℝ g z d| ≤ ‖fderiv ℝ g z‖ * ‖d‖ := (fderiv ℝ g z).le_opNorm d
    _ ≤ ‖fderiv ℝ g z‖ * 1 := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖fderiv ℝ g z‖ := mul_one _

/-- If `d` has norm at most one, a second directional derivative is bounded by the
operator norm of the second Fréchet derivative. -/
lemma trkA4_abs_fderiv_fderiv_dir_le (g : Phase → ℝ) (z d : Phase) (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ g) z d d| ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ := by
  have h1 : |fderiv ℝ (fderiv ℝ g) z d d| ≤
      ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖d‖ * ‖d‖ := by
    have h2 : |fderiv ℝ (fderiv ℝ g) z d d| ≤
        ‖fderiv ℝ (fderiv ℝ g) z d‖ * ‖d‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ g) z d).le_opNorm d
    have h3 : ‖fderiv ℝ (fderiv ℝ g) z d‖ ≤
        ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖d‖ :=
      (fderiv ℝ (fderiv ℝ g) z).le_opNorm d
    calc |fderiv ℝ (fderiv ℝ g) z d d|
        ≤ ‖fderiv ℝ (fderiv ℝ g) z d‖ * ‖d‖ := h2
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) z‖ * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
      _ = ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖d‖ * ‖d‖ := rfl
  calc |fderiv ℝ (fderiv ℝ g) z d d|
      ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖d‖ * ‖d‖ := h1
    _ ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * 1 * 1 := by gcongr
    _ = ‖fderiv ℝ (fderiv ℝ g) z‖ := by ring

/-- A nonnegative product is at most itself times any factor at least one. -/
lemma trkA4_le_mul_one_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) :
    a * b ≤ a * b * c := by
  calc a * b = a * b * 1 := by ring
    _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)

/-- Second-order integration by parts along a standard velocity direction:
`∫ f ∂_j² f W = -∫ (∂_j f)² W + (1/2) ∫ f² ∂_j² W`. -/
lemma trkA4_ibp_second_order_dir
    {m lam : ℝ} {f : Phase → ℝ} (hf : ContDiff ℝ 2 f)
    (hInt : trkA4_WeightedIBPIntegrable m lam f) (j : Fin 3) :
    Integrable (fun z : Phase =>
        f z * fderiv ℝ (fderiv ℝ f) z (trkA4_dirV j) (trkA4_dirV j) *
          trkA4_w m lam z) volume ∧
    Integrable (fun z : Phase =>
        (fderiv ℝ f z (trkA4_dirV j)) ^ 2 * trkA4_w m lam z) volume ∧
    Integrable (fun z : Phase =>
        f z ^ 2 * fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z
          (trkA4_dirV j) (trkA4_dirV j)) volume ∧
    ∫ z, f z * fderiv ℝ (fderiv ℝ f) z (trkA4_dirV j) (trkA4_dirV j) *
          trkA4_w m lam z
      = -(∫ z, (fderiv ℝ f z (trkA4_dirV j)) ^ 2 * trkA4_w m lam z) +
        (1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z (trkA4_dirV j) (trkA4_dirV j) := by
  classical
  have hW := trkA4_w_contDiff m lam
  have hf_c : Continuous f := hf.continuous
  have hDf_c : Continuous (fun z : Phase => fderiv ℝ f z) := trkA4_continuous_fderiv hf
  have hD2f_c : Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ f) z) :=
    trkA4_continuous_fderiv_fderiv hf
  have hDW_c : Continuous (fun z : Phase => fderiv ℝ (trkA4_w m lam) z) :=
    trkA4_continuous_fderiv hW
  have hD2W_c : Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z) :=
    trkA4_continuous_fderiv_fderiv hW
  have hW_c : Continuous (fun z : Phase => trkA4_w m lam z) := hW.continuous
  let d : Phase := trkA4_dirV j
  have hd_norm : ‖d‖ ≤ 1 := trkA4_norm_dirV_le j
  have hf_dir_c : Continuous (fun z : Phase => fderiv ℝ f z d) :=
    hDf_c.clm_apply continuous_const
  have hf2_dir_c : Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ f) z d d) :=
    (hD2f_c.clm_apply continuous_const).clm_apply continuous_const
  have hW_dir_c : Continuous (fun z : Phase => fderiv ℝ (trkA4_w m lam) z d) :=
    hDW_c.clm_apply continuous_const
  have hW2_dir_c : Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d) :=
    (hD2W_c.clm_apply continuous_const).clm_apply continuous_const
  have hf_line : ∀ z, HasLineDerivAt ℝ f (fderiv ℝ f z d) z d := fun z =>
    ((hf.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt d)
  have hW_line : ∀ z, HasLineDerivAt ℝ (trkA4_w m lam)
      (fderiv ℝ (trkA4_w m lam) z d) z d := fun z =>
    ((hW.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt d)
  have hDirF : ∀ z : Phase, |fderiv ℝ f z d| ≤ ‖fderiv ℝ f z‖ :=
    fun z => trkA4_abs_fderiv_dir_le f z d hd_norm
  have hDirW : ∀ z : Phase,
      |fderiv ℝ (trkA4_w m lam) z d| ≤ ‖fderiv ℝ (trkA4_w m lam) z‖ :=
    fun z => trkA4_abs_fderiv_dir_le (trkA4_w m lam) z d hd_norm
  have hDirF2 : ∀ z : Phase,
      |fderiv ℝ (fderiv ℝ f) z d d| ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ :=
    fun z => trkA4_abs_fderiv_fderiv_dir_le f z d hd_norm
  have hDirW2 : ∀ z : Phase,
      |fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d| ≤
        ‖fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z‖ :=
    fun z => trkA4_abs_fderiv_fderiv_dir_le (trkA4_w m lam) z d hd_norm
  have hcoord_pos : ∀ z : Phase, 1 ≤ 1 + ‖z.2‖ :=
    fun z => by linarith [norm_nonneg z.2]
  -- the three target integrabilities
  have hT1 : Integrable (fun z : Phase =>
      f z * fderiv ℝ (fderiv ℝ f) z d d * trkA4_w m lam z) := by
    refine trkA4_integrable_of_continuous_norm_le hInt.int_f_d2f
      ((hf_c.mul hf2_dir_c).mul hW_c) ?_
    intro z
    have hWn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    have h1 : |f z| * |fderiv ℝ (fderiv ℝ f) z d d| * trkA4_w m lam z ≤
        |f z| * ‖fderiv ℝ (fderiv ℝ f) z‖ * trkA4_w m lam z := by
      gcongr
      exact hDirF2 z
    have h2 : |f z| * ‖fderiv ℝ (fderiv ℝ f) z‖ * trkA4_w m lam z ≤
        |f z| * ‖fderiv ℝ (fderiv ℝ f) z‖ * trkA4_w m lam z * (1 + ‖z.2‖) := by
      have hbase : 0 ≤ |f z| * ‖fderiv ℝ (fderiv ℝ f) z‖ * trkA4_w m lam z := by
        have := norm_nonneg (fderiv ℝ (fderiv ℝ f) z)
        positivity
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hWn]
    exact h1.trans h2
  have hT2 : Integrable (fun z : Phase =>
      (fderiv ℝ f z d) ^ 2 * trkA4_w m lam z) := by
    refine trkA4_integrable_of_continuous_norm_le hInt.int_df2_W
      ((hf_dir_c.pow 2).mul hW_c) ?_
    intro z
    have hWn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    have hsq : (fderiv ℝ f z d) ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 := by
      have h0 : 0 ≤ |fderiv ℝ f z d| := abs_nonneg _
      have := hDirF z
      nlinarith [sq_abs (fderiv ℝ f z d)]
    have h1 : (fderiv ℝ f z d) ^ 2 * trkA4_w m lam z ≤
        ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z :=
      mul_le_mul_of_nonneg_right hsq hWn
    have h2 : ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z ≤
        ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖) := by
      have hbase : 0 ≤ ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z := by positivity
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hWn]
    exact h1.trans h2
  have hT3 : Integrable (fun z : Phase =>
      f z ^ 2 * fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d) := by
    refine trkA4_integrable_of_continuous_norm_le hInt.int_f2_d2W
      ((hf_c.pow 2).mul hW2_dir_c) ?_
    intro z
    have hsq : 0 ≤ f z ^ 2 := sq_nonneg _
    have h1 : f z ^ 2 * |fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d| ≤
        f z ^ 2 * ‖fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z‖ := by
      gcongr
      exact hDirW2 z
    have h2 : f z ^ 2 * ‖fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z‖ ≤
        f z ^ 2 * ‖fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z‖ * (1 + ‖z.2‖) := by
      have hbase : 0 ≤ f z ^ 2 * ‖fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z‖ := by
        have := norm_nonneg (fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z)
        positivity
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq]
    exact h1.trans h2
  -- first integration by parts: F1 = f W, G1 = ∂_d f
  let F1 : Phase → ℝ := fun z => f z * trkA4_w m lam z
  let F1' : Phase → ℝ := fun z =>
    fderiv ℝ f z d * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z d
  let G1 : Phase → ℝ := fun z => fderiv ℝ f z d
  let G1' : Phase → ℝ := fun z => fderiv ℝ (fderiv ℝ f) z d d
  have hF1_line : ∀ z, HasLineDerivAt ℝ F1 (F1' z) z d := by
    intro z
    have h := trkA4_hasLineDerivAt_mul (F := f) (G := fun z => trkA4_w m lam z)
      (F' := fun z => fderiv ℝ f z d) (G' := fun z => fderiv ℝ (trkA4_w m lam) z d)
      (hf_line z) (hW_line z)
    simpa [F1, F1'] using h
  have hG1_line : ∀ z, HasLineDerivAt ℝ G1 (G1' z) z d := by
    intro z
    simpa [G1, G1', d] using trkA4_hasLineDerivAt_fderiv_apply f hf z d d
  have hF1G1' : Integrable (fun z => F1 z * G1' z) := by
    refine hT1.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [F1, G1']
    ring
  have hF1G1 : Integrable (fun z => F1 z * G1 z) := by
    refine trkA4_integrable_of_continuous_norm_le hInt.int_f_df
      ((hf_c.mul hW_c).mul hf_dir_c) ?_
    intro z
    have hWn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    change ‖f z * trkA4_w m lam z * fderiv ℝ f z d‖ ≤
      |f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z * (1 + ‖z.2‖)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hWn]
    have h1 : |f z| * trkA4_w m lam z * |fderiv ℝ f z d| ≤
        |f z| * trkA4_w m lam z * ‖fderiv ℝ f z‖ := by
      gcongr
      exact hDirF z
    have h2 : |f z| * trkA4_w m lam z * ‖fderiv ℝ f z‖ =
        |f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z := by ring
    have h3 : |f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z ≤
        |f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z * (1 + ‖z.2‖) := by
      have hbase : 0 ≤ |f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z := by
        have := norm_nonneg (fderiv ℝ f z)
        positivity
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
    exact (h1.trans_eq h2).trans h3
  have hF1'G1 : Integrable (fun z => F1' z * G1 z) := by
    have hE := hInt.int_df2_W
    have hFdW := hInt.int_f_df_dW
    have hsum : Integrable (fun z : Phase =>
        (‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖)) +
          (|f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖))) :=
      hE.add hFdW
    refine trkA4_integrable_of_continuous_norm_le hsum ?_ ?_
    · exact ((hf_dir_c.mul hW_c).add (hf_c.mul hW_dir_c)).mul hf_dir_c
    · intro z
      have hWn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
      have h1 : |fderiv ℝ f z d * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z d| ≤
          |fderiv ℝ f z d| * trkA4_w m lam z +
            |f z| * |fderiv ℝ (trkA4_w m lam) z d| := by
        calc |fderiv ℝ f z d * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z d|
            ≤ |fderiv ℝ f z d * trkA4_w m lam z| +
                |f z * fderiv ℝ (trkA4_w m lam) z d| := abs_add_le _ _
          _ = |fderiv ℝ f z d| * trkA4_w m lam z +
                |f z| * |fderiv ℝ (trkA4_w m lam) z d| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hWn]
      have h2 : |fderiv ℝ f z d * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z d| *
            |fderiv ℝ f z d| ≤
          (‖fderiv ℝ f z‖ * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ (trkA4_w m lam) z‖) * ‖fderiv ℝ f z‖ := by
        have hstep : |fderiv ℝ f z d * trkA4_w m lam z +
              f z * fderiv ℝ (trkA4_w m lam) z d| ≤
            ‖fderiv ℝ f z‖ * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ (trkA4_w m lam) z‖ := by
          refine h1.trans ?_
          gcongr
          · exact hDirF z
          · exact hDirW z
        calc _ ≤ (‖fderiv ℝ f z‖ * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ (trkA4_w m lam) z‖) * |fderiv ℝ f z d| :=
              mul_le_mul_of_nonneg_right hstep (abs_nonneg _)
          _ ≤ (‖fderiv ℝ f z‖ * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ (trkA4_w m lam) z‖) * ‖fderiv ℝ f z‖ := by
              gcongr
              exact hDirF z
      have h3 : (‖fderiv ℝ f z‖ * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ (trkA4_w m lam) z‖) * ‖fderiv ℝ f z‖ =
          ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z +
            |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ := by ring
      have h4 : ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z ≤
          ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖) := by
        have hbase : 0 ≤ ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z := by
          have := norm_nonneg (fderiv ℝ f z); positivity
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
      have h5 : |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ ≤
          |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖) := by
        have hbase : 0 ≤ |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ := by
          have := norm_nonneg (fderiv ℝ f z)
          have := norm_nonneg (fderiv ℝ (trkA4_w m lam) z)
          positivity
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
      rw [Real.norm_eq_abs, abs_mul]
      calc |fderiv ℝ f z d * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z d| *
            |fderiv ℝ f z d|
          ≤ (‖fderiv ℝ f z‖ * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ (trkA4_w m lam) z‖) * ‖fderiv ℝ f z‖ := h2
        _ = ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z +
              |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ := h3
        _ ≤ ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖) +
              |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖) :=
            add_le_add h4 h5
  have hibp1 := trkA4_line_ibp_mul (F := F1) (F' := F1') (G := G1) (G' := G1')
    (v := d) hF1'G1 hF1G1' hF1G1 (fun z _ => hF1_line z) (fun z _ => hG1_line z)
  -- second integration by parts: F2 = ∂_d W, G2 = f²
  let F2 : Phase → ℝ := fun z => fderiv ℝ (trkA4_w m lam) z d
  let F2' : Phase → ℝ := fun z => fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d
  let G2 : Phase → ℝ := fun z => f z ^ 2
  let G2' : Phase → ℝ := fun z => 2 * f z * fderiv ℝ f z d
  have hF2_line : ∀ z, HasLineDerivAt ℝ F2 (F2' z) z d := by
    intro z
    simpa [F2, F2', d] using trkA4_hasLineDerivAt_fderiv_apply (trkA4_w m lam) hW z d d
  have hG2_line : ∀ z, HasLineDerivAt ℝ G2 (G2' z) z d := by
    intro z
    simpa [G2, G2'] using trkA4_hasLineDerivAt_sq (hf_line z)
  have hF2G2 : Integrable (fun z => F2 z * G2 z) := by
    refine trkA4_integrable_of_continuous_norm_le hInt.int_f2_dW
      (hW_dir_c.mul (hf_c.pow 2)) ?_
    intro z
    have hsq : 0 ≤ f z ^ 2 := sq_nonneg _
    change ‖fderiv ℝ (trkA4_w m lam) z d * f z ^ 2‖ ≤
      f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq]
    have h1 : |fderiv ℝ (trkA4_w m lam) z d| * f z ^ 2 ≤
        ‖fderiv ℝ (trkA4_w m lam) z‖ * f z ^ 2 := by
      gcongr
      exact hDirW z
    have h2 : ‖fderiv ℝ (trkA4_w m lam) z‖ * f z ^ 2 =
        f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ := by ring
    have h3 : f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ ≤
        f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖) := by
      have hbase : 0 ≤ f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ := by
        have := norm_nonneg (fderiv ℝ (trkA4_w m lam) z); positivity
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
    exact (h1.trans_eq h2).trans h3
  have hF2G2' : Integrable (fun z => F2 z * G2' z) := by
    have hFdW := hInt.int_f_df_dW
    refine trkA4_integrable_of_continuous_norm_le (hFdW.const_mul 2)
      (hW_dir_c.mul ((continuous_const.mul hf_c).mul hf_dir_c)) ?_
    intro z
    have hG2'_abs : |G2' z| ≤ 2 * |f z| * ‖fderiv ℝ f z‖ := by
      calc |G2' z| = 2 * |f z| * |fderiv ℝ f z d| := by
            change |2 * f z * fderiv ℝ f z d| = 2 * |f z| * |fderiv ℝ f z d|
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |f z| * ‖fderiv ℝ f z‖ := by
            gcongr
            exact hDirF z
    have hnorm : ‖F2 z * G2' z‖ = |F2 z| * |G2' z| := by
      rw [Real.norm_eq_abs, abs_mul]
    rw [hnorm]
    calc |F2 z| * |G2' z|
        ≤ ‖fderiv ℝ (trkA4_w m lam) z‖ * (2 * |f z| * ‖fderiv ℝ f z‖) := by
          gcongr
          exact hDirW z
      _ = 2 * (|f z| * ‖fderiv ℝ f z‖ *
            ‖fderiv ℝ (trkA4_w m lam) z‖) := by ring
      _ ≤ 2 * (|f z| * ‖fderiv ℝ f z‖ *
            ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)) := by
          have hbase : 0 ≤ |f z| * ‖fderiv ℝ f z‖ *
              ‖fderiv ℝ (trkA4_w m lam) z‖ := by
            have := norm_nonneg (fderiv ℝ f z)
            have := norm_nonneg (fderiv ℝ (trkA4_w m lam) z)
            positivity
          have hmul := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
          nlinarith
  have hF2'G2 : Integrable (fun z => F2' z * G2 z) := by
    refine hT3.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [F2', G2]
    ring
  have hibp2 := trkA4_line_ibp_mul (F := F2) (F' := F2') (G := G2) (G' := G2')
    (v := d) hF2'G2 hF2G2' hF2G2 (fun z _ => hF2_line z) (fun z _ => hG2_line z)
  have hCrossInt : Integrable (fun z : Phase =>
      f z * fderiv ℝ f z d * fderiv ℝ (trkA4_w m lam) z d) := by
    refine trkA4_integrable_of_continuous_norm_le hInt.int_f_df_dW
      ((hf_c.mul hf_dir_c).mul hW_dir_c) ?_
    intro z
    have h1 : |f z| * |fderiv ℝ f z d| * |fderiv ℝ (trkA4_w m lam) z d| ≤
        |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ := by
      gcongr
      · exact hDirF z
      · exact hDirW z
    have h2 : |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ ≤
        |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖) := by
      have hbase : 0 ≤ |f z| * ‖fderiv ℝ f z‖ *
          ‖fderiv ℝ (trkA4_w m lam) z‖ := by
        have := norm_nonneg (fderiv ℝ f z)
        have := norm_nonneg (fderiv ℝ (trkA4_w m lam) z)
        positivity
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_left (hcoord_pos z) hbase
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact h1.trans h2
  have hLeft2 : (∫ z, F2 z * G2' z) =
      2 * ∫ z, f z * fderiv ℝ f z d * fderiv ℝ (trkA4_w m lam) z d := by
    have hEq : (fun z : Phase => F2 z * G2' z) =
        fun z => 2 * (f z * fderiv ℝ f z d * fderiv ℝ (trkA4_w m lam) z d) := by
      funext z
      simp [F2, G2']
      ring
    rw [hEq, integral_const_mul]
  have hRight2 : (∫ z, F2' z * G2 z) =
      ∫ z, f z ^ 2 * fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d := by
    apply integral_congr_ae
    filter_upwards with z
    simp [F2', G2]
    ring
  have hIcross_eq : (∫ z, f z * fderiv ℝ f z d * fderiv ℝ (trkA4_w m lam) z d)
      = -(1 / 2 : ℝ) * ∫ z, f z ^ 2 *
          fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d := by
    rw [hLeft2, hRight2] at hibp2
    linarith
  have hLeft1 : (∫ z, F1 z * G1' z) =
      ∫ z, f z * fderiv ℝ (fderiv ℝ f) z d d * trkA4_w m lam z := by
    apply integral_congr_ae
    filter_upwards with z
    simp [F1, G1']
    ring
  have hF1'G1_eq : (∫ z, F1' z * G1 z) =
      (∫ z, (fderiv ℝ f z d) ^ 2 * trkA4_w m lam z) +
        ∫ z, f z * fderiv ℝ f z d * fderiv ℝ (trkA4_w m lam) z d := by
    have hEq : (fun z : Phase => F1' z * G1 z) =
        fun z => (fderiv ℝ f z d) ^ 2 * trkA4_w m lam z +
          f z * fderiv ℝ f z d * fderiv ℝ (trkA4_w m lam) z d := by
      funext z
      simp [F1', G1]
      ring
    rw [hEq]
    exact integral_add hT2 hCrossInt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [d] using hT1
  · simpa [d] using hT2
  · simpa [d] using hT3
  · rw [hLeft1, hF1'G1_eq, hIcross_eq] at hibp1
    have hgoal : (∫ z, f z * fderiv ℝ (fderiv ℝ f) z d d * trkA4_w m lam z) =
        (-∫ z, (fderiv ℝ f z d) ^ 2 * trkA4_w m lam z) +
          (1 / 2 : ℝ) * ∫ z, f z ^ 2 *
            fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z d d := by
      rw [hibp1]
      ring
    simpa [d] using hgoal

end VPFPChaos.Tracking.A4
