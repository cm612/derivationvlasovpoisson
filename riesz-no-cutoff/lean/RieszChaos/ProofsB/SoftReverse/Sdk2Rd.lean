module

public import RieszChaos.ProofsB.SoftReverse.SdkRow3
public import RieszChaos.ProofsB.SoftReverse.SdkDiff3
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain
public import RieszChaos.ProofsB.SoftReverse.SdtMeas
public import RieszChaos.ProofsB.SoftReverse.SdtTime

/-! # Row and column bounds of the derivative of `sdyW` (prefix `sdk_`, helpers `sdk2_`)

`∫ ‖DW_s(z,z')‖ dμ(z') ≤ C' (1 + log(1/d))` and the same in `z`, and the same for the partial
derivatives in the first mark and in the second mark (`fderiv` of `x ↦ W x z'` at `z`, resp.
`y ↦ W z y` at `z'`). The constant depends only on `C`. -/

@[expose] public section

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The partial derivatives of a `C¹` kernel are bounded by its full derivative. -/
lemma sdk2_partial_le (F : Phase → Phase → ℝ)
    (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2)) (z z' : Phase) :
    ‖fderiv ℝ (fun x : Phase => F x z') z‖ ≤
        ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')‖ ∧
      ‖fderiv ℝ (fun y : Phase => F z y) z'‖ ≤
        ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')‖ := by
  have hd : DifferentiableAt ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z') :=
    (hF.differentiable (by norm_num)) (z, z')
  constructor
  · have h3 : fderiv ℝ (fun x : Phase => F x z') z =
        (fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')).comp
          (ContinuousLinearMap.inl ℝ Phase Phase) :=
      ((hd.hasFDerivAt).comp z (hasFDerivAt_prodMk_left z z')).fderiv
    rw [h3]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Phase Phase))
  · have h3 : fderiv ℝ (fun y : Phase => F z y) z' =
        (fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')).comp
          (ContinuousLinearMap.inr ℝ Phase Phase) :=
      ((hd.hasFDerivAt).comp z' (hasFDerivAt_prodMk_right z z')).fderiv
    rw [h3]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Phase Phase))

/-- Integrated bound: `∫ ‖f‖ ≤ CD (∫ E + 1)` when `‖f z‖ ≤ CD (E z + 1)` pointwise. -/
lemma sdk2_int_le {M : Type*} [NormedAddCommGroup M] {μ : Measure Phase} [IsProbabilityMeasure μ]
    {f : Phase → M} {CD : ℝ} {E : Phase → ℝ} (hE : Integrable E μ) (_hCD : 0 ≤ CD)
    (hfE : ∀ z, ‖f z‖ ≤ CD * (E z + 1)) :
    ∫ z, ‖f z‖ ∂μ ≤ CD * (∫ z, E z ∂μ + 1) := by
  have hA : Integrable (fun z => CD * (E z + 1)) μ := (hE.add (integrable_const 1)).const_mul CD
  calc ∫ z, ‖f z‖ ∂μ ≤ ∫ z, CD * (E z + 1) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) hA (ae_of_all _ hfE)
    _ = CD * (∫ z, E z ∂μ + 1) := by
        rw [integral_const_mul, integral_add hE (integrable_const 1)]
        simp

/-- Elementary arithmetic for the constants. -/
lemma sdk2_arith {CD CM I ℓ : ℝ} (hCD : 0 ≤ CD) (hCM : 0 ≤ CM) (hℓ : 0 ≤ ℓ)
    (hI : I ≤ CM * (1 + ℓ)) : CD * (I + 1) ≤ CD * (CM + 1) * (1 + ℓ) := by
  have h1 : I + 1 ≤ (CM + 1) * (1 + ℓ) := by nlinarith
  calc CD * (I + 1) ≤ CD * ((CM + 1) * (1 + ℓ)) := mul_le_mul_of_nonneg_left h1 hCD
    _ = CD * (CM + 1) * (1 + ℓ) := by ring

/-- Combined: `∫ ‖f‖ ≤ CD (CM+1)(1+ℓ)` from the integrated envelope bound. -/
lemma sdk2_int_bound {M : Type*} [NormedAddCommGroup M] {μ : Measure Phase} [IsProbabilityMeasure μ]
    {f : Phase → M} {CD CM ℓ : ℝ} {E : Phase → ℝ} (hCD : 0 ≤ CD) (hCM : 0 ≤ CM) (hℓ : 0 ≤ ℓ)
    (hE : Integrable E μ) (hI : ∫ z, E z ∂μ ≤ CM * (1 + ℓ))
    (hfE : ∀ z, ‖f z‖ ≤ CD * (E z + 1)) :
    ∫ z, ‖f z‖ ∂μ ≤ CD * (CM + 1) * (1 + ℓ) :=
  (sdk2_int_le hE hCD hfE).trans (sdk2_arith hCD hCM hℓ hI)

/-- The envelope `E₃` is nonnegative. -/
lemma sdk2_E3_nonneg {d : ℝ} (hd : 0 < d) (x : Pos) : 0 ≤ sdyE 3 d x := by
  unfold sdyE
  exact Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _

/-- For fixed `z'`, the map `z ↦ X_s(z,z')` is continuous. -/
lemma sdk2_sdyX_cont_left {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z' : Phase) :
    Continuous (fun z : Phase => sdyX Φ s z z') := by
  unfold sdyX position
  have h0 : Continuous (fun w : Phase => Φ s 0 w) := sdt_flow_cont_fwd hD.frame hs
  exact (continuous_fst.comp (h0.comp continuous_id)).sub
    (continuous_fst.comp (h0.comp continuous_const))

/-- Row and column `L¹` bounds of the derivative of `sdyW` at a fixed time. -/
theorem sdk_rowcol_deriv (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T,
        (∀ z : Phase, ∫ z', ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ s q.1 q.2) (z, z')‖
            ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d))) ∧
        (∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ s q.1 q.2) (z, z')‖
            ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d))) ∧
        (∀ z : Phase, ∫ z', ‖fderiv ℝ (fun x : Phase => sdyW χ d g Φ s x z') z‖
            ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d))) ∧
        (∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun x : Phase => sdyW χ d g Φ s x z') z‖
            ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d))) ∧
        (∀ z : Phase, ∫ z', ‖fderiv ℝ (fun y : Phase => sdyW χ d g Φ s z y) z'‖
            ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d))) ∧
        (∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun y : Phase => sdyW χ d g Φ s z y) z'‖
            ∂(vlasovMeasure g 0) ≤ C' * (1 + Real.log (1 / d))) := by
  obtain ⟨CD, hCD0, hDW⟩ := sdk_W_diff C
  obtain ⟨CE, hCE0, hRow⟩ := sdt_row3 C
  obtain ⟨CF, hCF0, hCol⟩ := sdt_row3_left C
  have hM0 : 0 ≤ max CE CF := le_max_of_le_left hCE0
  refine ⟨CD * (max CE CF + 1), mul_nonneg hCD0 (by linarith), ?_⟩
  intro d T χ g Φ hD s hs
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  obtain ⟨hC1, hpt⟩ := hDW d T χ g Φ hD s hs
  have hℓ : 0 ≤ Real.log (1 / d) :=
    Real.log_nonneg (by rw [le_div_iff₀ hD.d_pos]; linarith [hD.d_le])
  have hℓ1 : 0 ≤ 1 + Real.log (1 / d) := by linarith
  -- integrability of the envelope in each variable
  have hEint_row : ∀ z : Phase,
      Integrable (fun z' : Phase => sdyE 3 d (sdyX Φ s z z')) (vlasovMeasure g 0) := fun z =>
    sdt_int_of_bdd (μ := vlasovMeasure g 0) (B := 1 / d ^ 3)
      (sdt_sdyE_measurable_right hD.frame hs z 3 hD.d_pos)
      (fun z' => by rw [abs_of_nonneg (sdk2_E3_nonneg hD.d_pos _)]; exact sdk_E3_le hD.d_pos _)
  have hEint_col : ∀ z' : Phase,
      Integrable (fun z : Phase => sdyE 3 d (sdyX Φ s z z')) (vlasovMeasure g 0) := fun z' =>
    sdt_int_of_bdd (μ := vlasovMeasure g 0) (B := 1 / d ^ 3)
      ((sdk_E_continuous 3 hD.d_pos).comp (sdk2_sdyX_cont_left hD hs z')).measurable
      (fun z => by rw [abs_of_nonneg (sdk2_E3_nonneg hD.d_pos _)]; exact sdk_E3_le hD.d_pos _)
  have hRowI : ∀ z : Phase, ∫ z', sdyE 3 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤
      max CE CF * (1 + Real.log (1 / d)) := fun z =>
    le_trans (hRow d T χ g Φ hD s hs z) (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ1)
  have hColI : ∀ z' : Phase, ∫ z, sdyE 3 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤
      max CE CF * (1 + Real.log (1 / d)) := fun z' =>
    le_trans (hCol d T χ g Φ hD s hs z') (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ1)
  have hCD : 0 ≤ CD := hCD0
  refine ⟨fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_⟩
  · exact sdk2_int_bound hCD hM0 hℓ (hEint_row z) (hRowI z) (fun z' => hpt z z')
  · exact sdk2_int_bound hCD hM0 hℓ (hEint_col z') (hColI z') (fun z => hpt z z')
  · exact sdk2_int_bound hCD hM0 hℓ (hEint_row z) (hRowI z)
      (fun z' => ((sdk2_partial_le (fun x y => sdyW χ d g Φ s x y) hC1 z z').1).trans (hpt z z'))
  · exact sdk2_int_bound hCD hM0 hℓ (hEint_col z') (hColI z')
      (fun z => ((sdk2_partial_le (fun x y => sdyW χ d g Φ s x y) hC1 z z').1).trans (hpt z z'))
  · exact sdk2_int_bound hCD hM0 hℓ (hEint_row z) (hRowI z)
      (fun z' => ((sdk2_partial_le (fun x y => sdyW χ d g Φ s x y) hC1 z z').2).trans (hpt z z'))
  · exact sdk2_int_bound hCD hM0 hℓ (hEint_col z') (hColI z')
      (fun z => ((sdk2_partial_le (fun x y => sdyW χ d g Φ s x y) hC1 z z').2).trans (hpt z z'))

end RieszChaos.ProofsB
