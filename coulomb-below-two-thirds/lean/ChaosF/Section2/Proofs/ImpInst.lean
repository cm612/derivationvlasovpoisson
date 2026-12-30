module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpAbs
public import ChaosF.Section2.Proofs.ImpCen

/-! # Part F, Section 2: columns of the centred impulse kernel (file ImpInst)

Helper prefix `ii_`.  For an antisymmetric kernel `W(z,z') = -W(z',z)` (which is the case for `ic_W` when the set `S` is
symmetric) the centred kernel `Y(z,z') = W(z,z') - ∫ W(z,w) dμ(w)` has the same row bounds as `W`, and its column
bounds (in the first variable) are obtained from the row bounds of `W` at the second variable, using
`‖W(z,z')‖ = ‖W(z',z)‖` for the `L¹` part and `(∫ g)² ≤ ∫ g²` for the mean term. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The mean of a kernel in its second variable. -/
noncomputable def ii_mean (μ : Measure Phase) (W : Phase → Phase → Pos) (z : Phase) : Pos :=
  ∫ w, W z w ∂μ

/-- The centred kernel `W(z,z') - ∫ W(z,w) dμ(w)`. -/
noncomputable def ii_Y (μ : Measure Phase) (W : Phase → Phase → Pos) (z z' : Phase) : Pos :=
  W z z' - ii_mean μ W z

lemma ii_mean_meas {μ : Measure Phase} [SFinite μ] {W : Phase → Phase → Pos}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) :
    Measurable (ii_mean μ W) :=
  (hWm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma ii_Y_meas {μ : Measure Phase} [SFinite μ] {W : Phase → Phase → Pos}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) :
    Measurable (fun p : Phase × Phase => ii_Y μ W p.1 p.2) :=
  hWm.sub ((ii_mean_meas hWm).comp measurable_fst)

/-- The mean is bounded by the `L¹` row bound. -/
lemma ii_mean_norm_le {μ : Measure Phase} {W : Phase → Phase → Pos} {M₀ : ℝ} (z : Phase)
    (hM : ∫ z', ‖W z z'‖ ∂μ ≤ M₀) : ‖ii_mean μ W z‖ ≤ M₀ :=
  (norm_integral_le_integral_norm _).trans hM

/-- The mean is bounded by the sup bound of the kernel. -/
lemma ii_mean_le_B {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (z : Phase) : ‖ii_mean μ W z‖ ≤ B := by
  unfold ii_mean
  refine (norm_integral_le_integral_norm _).trans ?_
  have := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun w => norm_nonneg (W z w))
    (integrable_const B) (ae_of_all _ fun w => hWB z w)
  simpa using this

/-- The mean squared is bounded by the `L²` row bound (Cauchy–Schwarz, `ic_sq_mean`). -/
lemma ii_mean_sq_le {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B V₀ : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) (z : Phase)
    (hV : ∫ z', ‖W z z'‖ ^ 2 ∂μ ≤ V₀) : ‖ii_mean μ W z‖ ^ 2 ≤ V₀ := by
  have hg : Measurable (fun w => ‖W z w‖) :=
    (hWm.comp (measurable_const.prodMk measurable_id)).norm
  have hMem : MemLp (fun w => ‖W z w‖) 2 μ :=
    MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hWB z w)
  have h1 : ‖ii_mean μ W z‖ ≤ ∫ w, ‖W z w‖ ∂μ := norm_integral_le_integral_norm _
  have h2 := ic_sq_mean μ (fun w => ‖W z w‖) hMem
  have h3 : 0 ≤ ∫ w, ‖W z w‖ ∂μ := integral_nonneg fun w => norm_nonneg _
  calc ‖ii_mean μ W z‖ ^ 2 ≤ (∫ w, ‖W z w‖ ∂μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ ∫ w, ‖W z w‖ ^ 2 ∂μ := h2
    _ ≤ V₀ := hV

/-- Column `L¹` bound: for an antisymmetric kernel, `∫ ‖W(z,z')‖ dμ(z) = ∫ ‖W(z',w)‖ dμ(w)`. -/
lemma ii_col_norm_eq {μ : Measure Phase} {W : Phase → Phase → Pos}
    (hWa : ∀ z z', W z z' = -W z' z) (z' : Phase) :
    ∫ z, ‖W z z'‖ ∂μ = ∫ w, ‖W z' w‖ ∂μ := by
  congr 1
  funext z
  rw [hWa z z', norm_neg]

lemma ii_col_sq_eq {μ : Measure Phase} {W : Phase → Phase → Pos}
    (hWa : ∀ z z', W z z' = -W z' z) (z' : Phase) :
    ∫ z, ‖W z z'‖ ^ 2 ∂μ = ∫ w, ‖W z' w‖ ^ 2 ∂μ := by
  congr 1
  funext z
  rw [hWa z z', norm_neg]

/-- The centred kernel has mean zero in its second variable. -/
lemma ii_Y_mean_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) (z : Phase) :
    ∫ z', ii_Y μ W z z' ∂μ = 0 := by
  have hi : Integrable (fun z' => W z z') μ :=
    Integrable.of_bound (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun z' => hWB z z')
  unfold ii_Y ii_mean
  rw [integral_sub hi (integrable_const _)]
  simp

/-- Column `L¹` bound of the centred kernel, from the row `L¹` bound of `W` (antisymmetric `W`). -/
lemma ii_Y_col_L1 {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B M₀ : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2))
    (hWa : ∀ z z', W z z' = -W z' z) (hM : ∀ z, ∫ z', ‖W z z'‖ ∂μ ≤ M₀) (z' : Phase) :
    ∫ z, ‖ii_Y μ W z z'‖ ∂μ ≤ 2 * M₀ := by
  have hWz : Integrable (fun z => ‖W z z'‖) μ :=
    xm_int_of_bdd (C := B) ((hWm.comp (measurable_id.prodMk measurable_const)).norm) (fun z => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hWB z z')
  have hmz : Measurable (fun z => ‖ii_mean μ W z‖) := (ii_mean_meas hWm).norm
  have hMz : Integrable (fun z => ‖ii_mean μ W z‖) μ :=
    xm_int_of_bdd (C := M₀) hmz (fun z => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact ii_mean_norm_le z (hM z))
  have hmeas_norm : Integrable (fun z => ‖ii_Y μ W z z'‖) μ := by
    refine xm_int_of_bdd (C := B + M₀) ?_ (fun z => ?_)
    · have hYm : Measurable (fun z => ii_Y μ W z z') :=
        (ii_Y_meas hWm).comp (measurable_id.prodMk measurable_const)
      exact hYm.norm
    · rw [abs_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hWB z z'
      have h2 := ii_mean_norm_le z (hM z)
      linarith
  have hpt : ∀ z, ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := fun z =>
    norm_sub_le _ _
  calc ∫ z, ‖ii_Y μ W z z'‖ ∂μ ≤ ∫ z, (‖W z z'‖ + ‖ii_mean μ W z‖) ∂μ :=
        integral_mono hmeas_norm (hWz.add hMz) hpt
    _ = (∫ z, ‖W z z'‖ ∂μ) + ∫ z, ‖ii_mean μ W z‖ ∂μ := integral_add hWz hMz
    _ ≤ M₀ + M₀ := by
        refine add_le_add ?_ ?_
        · rw [ii_col_norm_eq hWa z']
          exact hM z'
        · exact integral_mono hMz (integrable_const M₀) (fun z => ii_mean_norm_le z (hM z)) |>.trans
            (by simp)
    _ = 2 * M₀ := by ring

/-- Column `L²` bound of the centred kernel, from the row `L²` bound of `W` (antisymmetric `W`). -/
lemma ii_Y_col_L2 {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B V₀ : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2))
    (hWa : ∀ z z', W z z' = -W z' z) (hV : ∀ z, ∫ z', ‖W z z'‖ ^ 2 ∂μ ≤ V₀) (z' : Phase) :
    ∫ z, ‖ii_Y μ W z z'‖ ^ 2 ∂μ ≤ 4 * V₀ := by
  have hWz : Integrable (fun z => ‖W z z'‖ ^ 2) μ :=
    xm_int_of_bdd (C := B ^ 2) ((hWm.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2)
      (fun z => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hWB z z') 2)
  have hmsq : ∀ z, ‖ii_mean μ W z‖ ^ 2 ≤ V₀ := fun z => ii_mean_sq_le hWB hWm z (hV z)
  have hMz : Integrable (fun z => ‖ii_mean μ W z‖ ^ 2) μ :=
    xm_int_of_bdd (C := V₀) ((ii_mean_meas hWm).norm.pow_const 2) (fun z => by
      rw [abs_of_nonneg (by positivity)]
      exact hmsq z)
  have hYsq : Integrable (fun z => ‖ii_Y μ W z z'‖ ^ 2) μ := by
    refine xm_int_of_bdd (C := (B + B) ^ 2) ?_ (fun z => ?_)
    · have hYm : Measurable (fun z => ii_Y μ W z z') :=
        (ii_Y_meas hWm).comp (measurable_id.prodMk measurable_const)
      exact (hYm.norm).pow_const 2
    · rw [abs_of_nonneg (by positivity)]
      have h1 : ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := norm_sub_le _ _
      have h2 : ‖ii_mean μ W z‖ ≤ B := ii_mean_le_B (μ := μ) hWB z
      have h3 : ‖W z z'‖ ≤ B := hWB z z'
      have h4 : ‖ii_Y μ W z z'‖ ≤ B + B := by linarith
      exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hpt : ∀ z, ‖ii_Y μ W z z'‖ ^ 2 ≤ 2 * ‖W z z'‖ ^ 2 + 2 * ‖ii_mean μ W z‖ ^ 2 := by
    intro z
    have h1 : ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := norm_sub_le _ _
    have h0 : 0 ≤ ‖ii_Y μ W z z'‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖W z z'‖ - ‖ii_mean μ W z‖), norm_nonneg (W z z'), norm_nonneg (ii_mean μ W z)]
  calc ∫ z, ‖ii_Y μ W z z'‖ ^ 2 ∂μ ≤ ∫ z, (2 * ‖W z z'‖ ^ 2 + 2 * ‖ii_mean μ W z‖ ^ 2) ∂μ :=
        integral_mono hYsq ((hWz.const_mul 2).add (hMz.const_mul 2)) hpt
    _ = 2 * (∫ z, ‖W z z'‖ ^ 2 ∂μ) + 2 * ∫ z, ‖ii_mean μ W z‖ ^ 2 ∂μ := by
        rw [integral_add (hWz.const_mul 2) (hMz.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * V₀ + 2 * V₀ := by
        refine add_le_add ?_ ?_
        · rw [ii_col_sq_eq hWa z']
          exact mul_le_mul_of_nonneg_left (hV z') zero_le_two
        · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          refine (integral_mono hMz (integrable_const V₀) hmsq).trans ?_
          simp
    _ = 4 * V₀ := by ring


/-- Row `L¹` bound of the centred kernel, from the row `L¹` bound of `W`. -/
lemma ii_Y_row_L1 {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B M₀ : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2))
    (hM : ∀ z, ∫ z', ‖W z z'‖ ∂μ ≤ M₀) (z : Phase) :
    ∫ z', ‖ii_Y μ W z z'‖ ∂μ ≤ 2 * M₀ := by
  have hWz : Integrable (fun z' => ‖W z z'‖) μ :=
    xm_int_of_bdd (C := B) ((hWm.comp (measurable_const.prodMk measurable_id)).norm) (fun z' => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hWB z z')
  have hMz : Integrable (fun _ : Phase => ‖ii_mean μ W z‖) μ := integrable_const (μ := μ) _
  have hpt : ∀ z', ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := fun z' => norm_sub_le _ _
  have hmeas : Integrable (fun z' => ‖ii_Y μ W z z'‖) μ := by
    refine xm_int_of_bdd (C := B + B) ?_ (fun z' => ?_)
    · exact ((ii_Y_meas hWm).comp (measurable_const.prodMk measurable_id)).norm
    · rw [abs_of_nonneg (norm_nonneg _)]
      have h1 := hpt z'
      have h2 := ii_mean_le_B (μ := μ) hWB z
      have h3 := hWB z z'
      linarith
  calc ∫ z', ‖ii_Y μ W z z'‖ ∂μ ≤ ∫ z', (‖W z z'‖ + ‖ii_mean μ W z‖) ∂μ :=
        integral_mono hmeas (hWz.add hMz) hpt
    _ = (∫ z', ‖W z z'‖ ∂μ) + ‖ii_mean μ W z‖ := by
        rw [integral_add hWz hMz]; simp
    _ ≤ M₀ + M₀ := add_le_add (hM z) (ii_mean_norm_le z (hM z))
    _ = 2 * M₀ := by ring

/-- Row `L²` bound of the centred kernel, from the row `L²` bound of `W`. -/
lemma ii_Y_row_L2 {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B V₀ : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2))
    (hV : ∀ z, ∫ z', ‖W z z'‖ ^ 2 ∂μ ≤ V₀) (z : Phase) :
    ∫ z', ‖ii_Y μ W z z'‖ ^ 2 ∂μ ≤ 4 * V₀ := by
  have hWz : Integrable (fun z' => ‖W z z'‖ ^ 2) μ :=
    xm_int_of_bdd (C := B ^ 2) ((hWm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2)
      (fun z' => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hWB z z') 2)
  have hMz : Integrable (fun _ : Phase => ‖ii_mean μ W z‖ ^ 2) μ := integrable_const (μ := μ) _
  have hYsq : Integrable (fun z' => ‖ii_Y μ W z z'‖ ^ 2) μ := by
    refine xm_int_of_bdd (C := (B + B) ^ 2) ?_ (fun z' => ?_)
    · exact (((ii_Y_meas hWm).comp (measurable_const.prodMk measurable_id)).norm).pow_const 2
    · rw [abs_of_nonneg (by positivity)]
      have h1 : ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := norm_sub_le _ _
      have h2 := ii_mean_le_B (μ := μ) hWB z
      have h3 := hWB z z'
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hpt : ∀ z', ‖ii_Y μ W z z'‖ ^ 2 ≤ 2 * ‖W z z'‖ ^ 2 + 2 * ‖ii_mean μ W z‖ ^ 2 := by
    intro z'
    have h1 : ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := norm_sub_le _ _
    have h0 : 0 ≤ ‖ii_Y μ W z z'‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖W z z'‖ - ‖ii_mean μ W z‖), norm_nonneg (W z z'), norm_nonneg (ii_mean μ W z)]
  calc ∫ z', ‖ii_Y μ W z z'‖ ^ 2 ∂μ ≤ ∫ z', (2 * ‖W z z'‖ ^ 2 + 2 * ‖ii_mean μ W z‖ ^ 2) ∂μ :=
        integral_mono hYsq ((hWz.const_mul 2).add (hMz.const_mul 2)) hpt
    _ = 2 * (∫ z', ‖W z z'‖ ^ 2 ∂μ) + 2 * ‖ii_mean μ W z‖ ^ 2 := by
        rw [integral_add (hWz.const_mul 2) (hMz.const_mul 2), integral_const_mul]
        simp
    _ ≤ 2 * V₀ + 2 * V₀ := by
        have := ii_mean_sq_le hWB hWm z (hV z)
        have := hV z
        linarith
    _ = 4 * V₀ := by ring

/-- Sup bound of the centred kernel. -/
lemma ii_Y_norm_le {μ : Measure Phase} [IsProbabilityMeasure μ] {W : Phase → Phase → Pos} {B : ℝ}
    (hWB : ∀ z z', ‖W z z'‖ ≤ B) (z z' : Phase) : ‖ii_Y μ W z z'‖ ≤ B + B := by
  have h1 : ‖ii_Y μ W z z'‖ ≤ ‖W z z'‖ + ‖ii_mean μ W z‖ := norm_sub_le _ _
  linarith [hWB z z', ii_mean_le_B (μ := μ) hWB z]

/-- Antisymmetry of the kernel `ic_W` for a symmetric set `S`. -/
lemma ii_ic_anti (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    {S : Set (Phase × Phase)} (hS : ∀ p : Phase × Phase, p ∈ S ↔ p.swap ∈ S) (z z' : Phase) :
    ic_W χ ζ ε d q φ a c e S z z' = -ic_W χ ζ ε d q φ a c e S z' z := by
  unfold ic_W
  by_cases h : (z, z') ∈ S
  · have h' : (z', z) ∈ S := (hS (z, z')).1 h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h', ic_UI_antisymm]
  · have h' : (z', z) ∉ S := fun h2 => h ((hS (z, z')).2 h2)
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', neg_zero]


/-- The sup constant `16 q l / d²` of `ic_W` (with `l = |e - c|`). -/
noncomputable def ii_Bq (q d l : ℝ) : ℝ := 16 * q / d ^ 2 * l

/-- The row `L¹` constant `q (ρ·3·ballVol + 1) l` of `im_UI`. -/
noncomputable def ii_Mq (Cf cf q l : ℝ) : ℝ :=
  q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * l

/-- The row `L²` constant of `ic_W`: a bound `V₀` for `∫ ‖im_UI‖²`, plus `q² l²` (to keep it positive). -/
noncomputable def ii_W (V₀ q l : ℝ) : ℝ := V₀ + q ^ 2 * l ^ 2

/-- The instance of the abstract bound for the centred impulse kernel `ic_Y` (`μ = markLaw f a`), for a symmetric set
`S`, given any bound `V₀` on the row `L²` norms of `im_UI`.  Constants: `B = 2 ii_Bq`, `M = 2 ii_Mq`, `v = 4 ii_W`. -/
theorem ii_instance_gen {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q a c e : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 < q) (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c < e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (hsym : ∀ p : Phase × Phase, p ∈ S ↔ p.swap ∈ S)
    {V₀ : ℝ} (hV0 : 0 ≤ V₀)
    (hVb : ∀ z : Phase, ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤ V₀)
    {N : ℕ} (hN : 2 ≤ N) (Sf : Finset (Fin N)) {Q : ℝ} (hQ : 1 ≤ Q)
    (hlog : Real.log (6 * (N : ℝ)) ≤ Q) (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤ ENNReal.ofReal (8 * Real.exp (-Q)) ∧
      ∀ Z ∈ G, (∀ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ ε d q φ a c e S) (Z i) (Z k)‖ ≤
            5 * (Real.sqrt (N * (4 * ii_W V₀ q |e - c|) * Q) + 2 * ii_Bq q d |e - c| * Q)) ∧
        ∑ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ ε d q φ a c e S) (Z i) (Z k)‖ ^ 2 ≤
            16 * (3 * (2 * N * xs_bound Kg N (2 * Q) (2 * ii_Mq Cf cf q |e - c|) (4 * ii_W V₀ q |e - c|)
                (2 * ii_Bq q d |e - c|) +
              (2 * Q) * (5 * (Real.sqrt (N * (4 * ii_W V₀ q |e - c|) * Q) +
                2 * ii_Bq q d |e - c| * Q)) ^ 2) +
              Real.exp (-Q) * (3 * ((N : ℝ) * ((N : ℝ) * (2 * ii_Bq q d |e - c|)) ^ 2))) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  have hel : 0 < e - c := by linarith
  have hl : 0 < |e - c| := abs_pos.2 (ne_of_gt hel)
  have hq0 : 0 ≤ q := hq.le
  have hWm : Measurable (fun p : Phase × Phase => ic_W χ ζ ε d q φ a c e S p.1 p.2) :=
    ic_W_meas hφ hχ hζ hε ha hc he hce.le hS
  have hanti := fun z z' => ii_ic_anti χ ζ ε d q φ a c e hsym z z'
  have hWB : ∀ z z', ‖ic_W χ ζ ε d q φ a c e S z z'‖ ≤ 16 * q / d ^ 2 * |e - c| :=
    fun z z' => ic_W_norm_le (T := T) (pad := pad) (f := f) (φ := φ) (a := a) (c := c) (e := e) hχ hζ hε hd hq0 S z z'
  have hUIm : ∀ z, Measurable (fun w => im_UI χ ζ ε d q φ a c e z w) :=
    fun z => ic_UI_row_meas hφ hχ hζ hε ha hc he hce.le z
  have hUIb : ∀ z z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ≤ 16 * q / d ^ 2 * |e - c| :=
    fun z z' => im_UI_norm_le hχ hζ hε hd hq0 φ a c e z z'
  have hUI_int : ∀ z, Integrable (fun z' => ‖im_UI χ ζ ε d q φ a c e z z'‖) (RepulsiveChaos.markLaw f a) :=
    fun z => xm_int_of_bdd (C := 16 * q / d ^ 2 * |e - c|) ((hUIm z).norm) (fun z' => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hUIb z z')
  have hUI2_int : ∀ z, Integrable (fun z' => ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2)
      (RepulsiveChaos.markLaw f a) :=
    fun z => xm_int_of_bdd (C := (16 * q / d ^ 2 * |e - c|) ^ 2) (((hUIm z).norm).pow_const 2) (fun z' => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hUIb z z') 2)
  have hM0 : ∀ z, ∫ z', ‖ic_W χ ζ ε d q φ a c e S z z'‖ ∂(RepulsiveChaos.markLaw f a) ≤
      ii_Mq Cf cf q |e - c| := fun z =>
    (integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _) (hUI_int z)
      (ae_of_all _ fun z' => ic_W_le_UI χ ζ ε d q φ a c e S z z')).trans
      (im_row_L1 hχ hζ hf hφ ha hc he hε hd hq0 z)
  have hV : ∀ z, ∫ z', ‖ic_W χ ζ ε d q φ a c e S z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      ii_W V₀ q |e - c| := by
    intro z
    have h1 : ∫ z', ‖ic_W χ ζ ε d q φ a c e S z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
        ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) :=
      integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) (hUI2_int z)
        (ae_of_all _ fun z' => pow_le_pow_left₀ (norm_nonneg _) (ic_W_le_UI χ ζ ε d q φ a c e S z z') 2)
    have hsq : 0 ≤ q ^ 2 * |e - c| ^ 2 := by positivity
    unfold ii_W
    linarith [hVb z]
  have hBpos : 0 < ii_Bq q d |e - c| := by
    unfold ii_Bq
    exact mul_pos (div_pos (mul_pos (by norm_num) hq) (pow_pos hd 2)) hl
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hbv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hMpos : 0 < ii_Mq Cf cf q |e - c| := by
    unfold ii_Mq
    have h1 : 0 < RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
      have := mul_nonneg hρ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbv)
      linarith
    exact mul_pos (mul_pos hq h1) hl
  have hWpos : 0 < ii_W V₀ q |e - c| := by
    unfold ii_W
    have hsq : 0 < q ^ 2 * |e - c| ^ 2 := by positivity
    linarith
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ia_main (RepulsiveChaos.markLaw f a) (ii_Y_meas hWm)
    (B := 2 * ii_Bq q d |e - c|) (M := 2 * ii_Mq Cf cf q |e - c|) (v := 4 * ii_W V₀ q |e - c|)
    (fun z z' => by
      have := ii_Y_norm_le (μ := RepulsiveChaos.markLaw f a) hWB z z'
      unfold ii_Bq
      linarith)
    (by linarith)
    (fun z => ii_Y_mean_zero (μ := RepulsiveChaos.markLaw f a) hWB hWm z)
    (fun z => ii_Y_row_L1 (μ := RepulsiveChaos.markLaw f a) hWB hWm hM0 z)
    (fun z' => ii_Y_col_L1 (μ := RepulsiveChaos.markLaw f a) hWB hWm hanti hM0 z')
    (fun z => ii_Y_row_L2 (μ := RepulsiveChaos.markLaw f a) hWB hWm hV z)
    (fun z' => ii_Y_col_L2 (μ := RepulsiveChaos.markLaw f a) hWB hWm hanti hV z')
    (by linarith) (by linarith) hN hQ hlog Kg hKg hKP Sf
  exact ⟨G, hGm, hGmass, hGgood⟩

end ChaosF.Proofs
