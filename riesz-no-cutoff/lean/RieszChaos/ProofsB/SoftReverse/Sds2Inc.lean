module

public import RieszChaos.ProofsB.SoftReverse.Sds2D1
public import RieszChaos.ProofsB.SoftReverse.Sds1Lin
public import RieszChaos.ProofsB.SoftReverse.SdgGradInc

/-! # Continuity in time of the first-mark derivative `t ↦ sdeD1 (P s t) a b` (prefix `sds2_`)

Route: `P_{s,t'} - P_{s,t} = P_{t,t'} + X^* P_{t,t'} + P_{t,t'} X + X^* P_{t,t'} X` (`sdx_increment`, with
`X` the kernel of `U_{t,s} - 1`). Differentiating in the first mark, every term is bounded by a constant
times `t' - t`: the first by `sds2_D1_pt`, the others by the sup bound `P_sup'`, the `L¹` row bounds of
`D₂X` (`sdgD_drow`) and the `L¹` column bounds of `X` (`sdu_X`). Hence `t ↦ D₁P_{s,t}(a,b)` is Lipschitz
on `[s,T]`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

namespace RieszChaos.ProofsB

/-- `‖∫ c • V‖ ≤ B L` when `|c| ≤ B` and `∫ ‖V‖ ≤ L`. -/
lemma sds2_smul_L1 {μ : Measure Phase} [IsProbabilityMeasure μ] {c : Phase → ℝ}
    {V : Phase → (Phase →L[ℝ] ℝ)} {B L : ℝ} (hc : ∀ w, |c w| ≤ B) (hVi : Integrable (fun w => ‖V w‖) μ)
    (hL : ∫ w, ‖V w‖ ∂μ ≤ L) (hB0 : 0 ≤ B) : ‖∫ w, c w • V w ∂μ‖ ≤ B * L := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun w => c w • V w) (g := fun w => B * ‖V w‖)
    (hVi.const_mul B) (ae_of_all _ fun w => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hc w) le_rfl (norm_nonneg _) hB0)
  calc ‖∫ w, c w • V w ∂μ‖ ≤ ∫ w, B * ‖V w‖ ∂μ := h
    _ = B * ∫ w, ‖V w‖ ∂μ := integral_const_mul _ _
    _ ≤ B * L := mul_le_mul_of_nonneg_left hL hB0

/-- `‖∫ c • V‖ ≤ B L` when `‖V‖ ≤ B` and `∫ |c| ≤ L`. -/
lemma sds2_smul_L1' {μ : Measure Phase} [IsProbabilityMeasure μ] {c : Phase → ℝ}
    {V : Phase → (Phase →L[ℝ] ℝ)} {B L : ℝ} (hV : ∀ w, ‖V w‖ ≤ B) (hci : Integrable (fun w => |c w|) μ)
    (hL : ∫ w, |c w| ∂μ ≤ L) (hB0 : 0 ≤ B) : ‖∫ w, c w • V w ∂μ‖ ≤ B * L := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun w => c w • V w) (g := fun w => B * |c w|)
    (hci.const_mul B) (ae_of_all _ fun w => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hV w) le_rfl (abs_nonneg _) hB0)
  calc ‖∫ w, c w • V w ∂μ‖ ≤ ∫ w, B * |c w| ∂μ := h
    _ = B * ∫ w, |c w| ∂μ := integral_const_mul _ _
    _ ≤ B * L := mul_le_mul_of_nonneg_left hL hB0

/-- The second-mark derivative at `(w,z)` equals the first-mark derivative at `(z,w)` for a symmetric kernel. -/
lemma sds2_D2_eq_D1 {F : Phase → Phase → ℝ} (hF : ContDiff ℝ 1 (fun p : Phase × Phase => F p.1 p.2))
    (hsym : ∀ a b, F a b = F b a) (w z : Phase) : sdx_D2 F w z = sdx_D1 F z w := by
  have h1 := sdx_D2_has hF w z
  have h2 := sdx_D1_has hF z w
  have e : (fun a => F w a) = (fun a => F a w) := funext fun a => hsym w a
  rw [e] at h1
  exact h1.unique h2

/-- Four-term triangle inequality for linear forms. -/
lemma sds2_tri4 (a b c d : Phase →L[ℝ] ℝ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  linarith

set_option maxHeartbeats 800000 in
/-- **Lipschitz bound of the first-mark derivative of the increment.** For `s ≤ t ≤ t'` in `[0,T]`,
`‖D₁P_{s,t'}(z,z') - D₁P_{s,t}(z,z')‖ ≤ M (t' - t)`, with `M` independent of `t, t', z, z'`. -/
theorem sds2_inc_D1 {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T,
      s ≤ t → t ≤ t' → ∀ z z' : Phase,
      ‖fderiv ℝ (fun a => O.P s t' a z') z - fderiv ℝ (fun a => O.P s t a z') z‖ ≤ M * (t' - t) := by
  obtain ⟨M1, hM1, hD1⟩ := sds2_D1_pt hD O
  obtain ⟨Ck, hCk1, hkerF⟩ := sdk2_ker C
  obtain ⟨Cr, hCr0, hCrc⟩ := sdk_rowcol_deriv C
  obtain ⟨Cw, hCw0, hCw⟩ := sdk_W_diff C
  obtain ⟨LP, hLP⟩ := sdg_P_dbd hD O
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont hD h0).measurable (hD.pos 0 h0)
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hT : 0 ≤ T := hD.T_pos.le
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr hd1)
  have hT1 : T ≤ 1 := sdt_T_le_one hD
  set Cs : ℝ := max Ck C₁ with hCsdef
  have hCs0 : 0 ≤ Cs := le_max_of_le_left (by linarith)
  set κ : ℝ := Cs * Real.exp (2 * Cs) with hκdef
  have hκ0 : 0 ≤ κ := mul_nonneg hCs0 (Real.exp_pos _).le
  set Λ : ℝ := Cr * (1 + Real.log (1 / d)) with hΛdef
  have hΛ0 : 0 ≤ Λ := mul_nonneg hCr0 (by linarith)
  set LD : ℝ := (1 + κ) * Λ with hLDdef
  have hLD0 : 0 ≤ LD := mul_nonneg (by linarith) hΛ0
  set KP : ℝ := |C₁| / d ^ 2 with hKPdef
  have hKP0 : 0 ≤ KP := div_nonneg (abs_nonneg _) (sq_nonneg d)
  have hK : SdoKer Cs d T (vlasovMeasure g 0) (sdyW χ d g Φ) :=
    sdg_SdoKer_mono (hkerF d T χ g Φ hD) (le_max_left Ck C₁)
  have hTc : Continuous (kpExt O.Tt 0 T) :=
    O.T_cont.comp_continuous (kpProj_continuous 0 T) (fun r => kpProj_mem hT r)
  have hM : ∀ r, ‖kpExt O.Tt 0 T r‖ ≤ Cs :=
    fun r => (O.T_norm _ (kpProj_mem hT r)).trans (le_max_right _ _)
  have hR : ∀ r, RepresentsIntegralOperator (fun z z' => sdyW χ d g Φ (kpProj 0 T r) z z')
      (kpExt O.Tt 0 T r) :=
    fun r => O.T_rep _ (kpProj_mem hT r)
  have hfix : ∀ r, kpExt O.Tt 0 T (kpProj 0 T r) = kpExt O.Tt 0 T r := by
    intro r
    unfold kpExt
    rw [kpProj_of_mem (kpProj_mem hT r)]
  refine ⟨M1 + KP * LD + M1 * κ + KP * κ * LD, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg hM1 (mul_nonneg hKP0 hLD0)) (mul_nonneg hM1 hκ0))
      (mul_nonneg (mul_nonneg hKP0 hκ0) hLD0)
  intro s hs t ht t' ht' hst htt' z z'
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  have hts1 : |t - s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hrS : ∀ r ∈ uIoc s t, r ∈ softTimeInterval T :=
    fun r hr => uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
  -- `L¹` bounds of the kernel `kpC` on `[s,t]`
  have hXbd : ∀ r ∈ softTimeInterval T,
      (∀ z : Phase, ∫ w, |kpC hK.wk (kpExt O.Tt 0 T) t r z w| ∂(vlasovMeasure g 0) ≤ κ) ∧
      (∀ w : Phase, ∫ z, |kpC hK.wk (kpExt O.Tt 0 T) t r z w| ∂(vlasovMeasure g 0) ≤ κ) := by
    intro r hr
    obtain ⟨X, hXeq, -, -, -, -, hb1, hb2⟩ := sdu_X hK hTc hM hR hfix O t ht r hr
    subst hXeq
    have hrt : |t - r| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
    have hκr : Cs * Real.exp (2 * Cs) * |t - r| ≤ κ :=
      mul_le_of_le_one_right hκ0 hrt
    exact ⟨fun z => (hb1 z).trans hκr, fun w => (hb2 w).trans hκr⟩
  -- `L¹` bounds of the derivative of the kernel `sdyW`
  have hΛr : ∀ r ∈ uIoc s t,
      (∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun a => sdyW χ d g Φ (kpProj 0 T r) z a) z'‖
          ∂(vlasovMeasure g 0) ≤ Λ) ∧
      (∀ z : Phase, ∫ z', ‖fderiv ℝ (fun a => sdyW χ d g Φ (kpProj 0 T r) z a) z'‖
          ∂(vlasovMeasure g 0) ≤ Λ) := by
    intro r hr
    have hp : kpProj 0 T r ∈ softTimeInterval T := kpProj_mem hT r
    obtain ⟨hFc, hFb⟩ := hCw d T χ g Φ hD (kpProj 0 T r) hp
    have hB : ∀ p : Phase × Phase,
        ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ (kpProj 0 T r) q.1 q.2) p‖
          ≤ Cw * (d ^ (-(3 : ℝ)) + 1) := by
      intro p
      have h3 := (sdt_sdyE_le 3 (by norm_num) hd (sdyX Φ (kpProj 0 T r) p.1 p.2)).2
      exact (hFb p.1 p.2).trans (mul_le_mul_of_nonneg_left (by linarith) hCw0)
    obtain ⟨hA, hB', -, -⟩ := hCrc d T χ g Φ hD (kpProj 0 T r) hp
    exact ⟨fun z' => (sdg_partial_fst_le (F := fun a b => sdyW χ d g Φ (kpProj 0 T r) a b) hFc hB z').trans
        (hB' z'),
      fun z => (sdg_partial_snd_le (F := fun a b => sdyW χ d g Φ (kpProj 0 T r) a b) hFc hB z).trans
        (hA z)⟩
  obtain ⟨hdr1, -⟩ := sdgD_drow hK.wk hTc hM hR t s κ Λ hκ0
    (fun r hr => (hXbd r (hrS r hr)).1) (fun r hr => (hXbd r (hrS r hr)).2)
    (fun r hr => (hΛr r hr).1) (fun r hr => (hΛr r hr).2)
  -- the kernel `X` of `U_{t,s} - 1`
  obtain ⟨X, hXeq, hXrep, hXC1, hXD, hXB, -, hXcol⟩ := sdu_X hK hTc hM hR hfix O t ht s hs
  rw [← hXeq] at hdr1
  have hdr1' : ∀ z' : Phase, ∫ w, ‖fderiv ℝ (fun a => X w a) z'‖ ∂(vlasovMeasure g 0) ≤ LD :=
    fun z' => (hdr1 z').trans (mul_le_of_le_one_right hLD0 hts1)
  have hXcol' : ∀ z' : Phase, ∫ w, |X w z'| ∂(vlasovMeasure g 0) ≤ κ :=
    fun z' => (hXcol z').trans (mul_le_of_le_one_right hκ0 hts1)
  obtain ⟨BX, hBX⟩ := hXB
  obtain ⟨DX, hDX⟩ := hXD
  obtain ⟨EX, -, -, hEX⟩ := sdx_D_bdd hDX
  have hPc1 : ContDiff ℝ 1 (fun p : Phase × Phase => O.P t t' p.1 p.2) := O.P_C1 t ht t' ht'
  have hPcont : Continuous (fun p : Phase × Phase => O.P t t' p.1 p.2) := hPc1.continuous
  have hXcont : Continuous (fun p : Phase × Phase => X p.1 p.2) := hXC1.continuous
  have hPD : ∀ p : Phase × Phase, ‖fderiv ℝ (fun p : Phase × Phase => O.P t t' p.1 p.2) p‖ ≤ LP :=
    fun p => hLP t ht t' ht' p.1 p.2
  obtain ⟨EP, -, -, hEP⟩ := sdx_D_bdd hPD
  have hPb : ∀ w w' : Phase, |O.P t t' w w'| ≤ |C₁ / d| :=
    fun w w' => (O.P_sup t ht t' ht' w w').trans (le_abs_self _)
  have hPΔ : ∀ w w' : Phase, |O.P t t' w w'| ≤ KP * (t' - t) := by
    intro w w'
    have h1 := O.P_sup' t ht t' ht' w w'
    rw [abs_of_nonneg hΔ] at h1
    calc |O.P t t' w w'| ≤ C₁ * (t' - t) / d ^ 2 := h1
      _ ≤ |C₁| * (t' - t) / d ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hΔ) (sq_nonneg d)
      _ = KP * (t' - t) := by rw [hKPdef]; ring
  have hcontX : Continuous (fun w : Phase => X w z') :=
    hXcont.comp (continuous_id.prodMk continuous_const)
  have hci : Integrable (fun w : Phase => |X w z'|) (vlasovMeasure g 0) :=
    (sds1_integrable_of_bdd hcontX (M := BX) (fun w => hBX w z')).abs
  -- the increment identity
  have hid := sdx_increment O hs ht ht' X hXcont ⟨BX, hBX⟩ hXrep
  have hfun : (fun a => O.P s t' a z' - O.P s t a z') = fun a =>
      O.P t t' a z' + (∫ w, X w a * O.P t t' w z' ∂(vlasovMeasure g 0))
        + (∫ w, O.P t t' w a * X w z' ∂(vlasovMeasure g 0))
        + ∫ w, X w a * kernelComposition (vlasovMeasure g 0) (O.P t t') X w z' ∂(vlasovMeasure g 0) := by
    funext a
    rw [hid a z']
    have e3 : ∫ w', O.P t t' a w' * X w' z' ∂(vlasovMeasure g 0)
        = ∫ w, O.P t t' w a * X w z' ∂(vlasovMeasure g 0) := by
      congr 1; funext w; rw [O.P_symm t ht t' ht' a w]
    have e4 : ∫ w, ∫ w', X w a * O.P t t' w w' * X w' z' ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
        = ∫ w, X w a * kernelComposition (vlasovMeasure g 0) (O.P t t') X w z' ∂(vlasovMeasure g 0) := by
      congr 1; funext w
      unfold kernelComposition
      rw [← integral_const_mul]
      congr 1; funext w'; ring
    rw [e3, e4]
  -- derivatives of the four terms
  have hd1 : DifferentiableAt ℝ (fun a => O.P s t' a z') z :=
    (sdx_D1_has (O.P_C1 s hs t' ht') z z').differentiableAt
  have hd2 : DifferentiableAt ℝ (fun a => O.P s t a z') z :=
    (sdx_D1_has (O.P_C1 s hs t ht) z z').differentiableAt
  have hsub : fderiv ℝ (fun a => O.P s t' a z') z - fderiv ℝ (fun a => O.P s t a z') z
      = fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z := (fderiv_sub hd1 hd2).symm
  have hA1 : HasFDerivAt (fun a => O.P t t' a z') (sdx_D1 (O.P t t') z z') z := sdx_D1_has hPc1 z z'
  have hcontw : Continuous (fun w : Phase => O.P t t' w z') :=
    hPcont.comp (continuous_id.prodMk continuous_const)
  have hA2 : HasFDerivAt (fun a => ∫ w, X w a * O.P t t' w z' ∂(vlasovMeasure g 0))
      (∫ w, O.P t t' w z' • sdx_D2 X w z ∂(vlasovMeasure g 0)) z :=
    sdx_deriv_int hXcont (sdx_D2_cont hXC1) (fun w a => sdx_D2_has hXC1 w a) hcontw
      (fun w z'' => hBX w z'') (fun w z'' => hEX w z'') (fun w => hPb w z') z
  have hA3 : HasFDerivAt (fun a => ∫ w, O.P t t' w a * X w z' ∂(vlasovMeasure g 0))
      (∫ w, X w z' • sdx_D2 (O.P t t') w z ∂(vlasovMeasure g 0)) z :=
    sdx_deriv_int hPcont (sdx_D2_cont hPc1) (fun w a => sdx_D2_has hPc1 w a) hcontX
      (fun w z'' => hPb w z'') (fun w z'' => hEP w z'') (fun w => hBX w z') z
  obtain ⟨hQc, hQb⟩ := sdx_kc_props (μ := vlasovMeasure g 0) hPcont hXcont
    (fun w w' => hPb w w') (fun w w' => hBX w w')
  have hA4 : HasFDerivAt
      (fun a => ∫ w, X w a * kernelComposition (vlasovMeasure g 0) (O.P t t') X w z' ∂(vlasovMeasure g 0))
      (∫ w, kernelComposition (vlasovMeasure g 0) (O.P t t') X w z' • sdx_D2 X w z ∂(vlasovMeasure g 0)) z :=
    sdx_deriv_int hXcont (sdx_D2_cont hXC1) (fun w a => sdx_D2_has hXC1 w a)
      (hQc.comp (continuous_id.prodMk continuous_const)) (fun w z'' => hBX w z'')
      (fun w z'' => hEX w z'') (fun w => hQb w z') z
  have hsum := ((hA1.add hA2).add hA3).add hA4
  have hfder : fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z
      = sdx_D1 (O.P t t') z z' + (∫ w, O.P t t' w z' • sdx_D2 X w z ∂(vlasovMeasure g 0))
        + (∫ w, X w z' • sdx_D2 (O.P t t') w z ∂(vlasovMeasure g 0))
        + ∫ w, kernelComposition (vlasovMeasure g 0) (O.P t t') X w z' • sdx_D2 X w z ∂(vlasovMeasure g 0) := by
    rw [hfun]
    exact hsum.fderiv
  -- bounds of the four terms
  have hsymP : ∀ a b : Phase, O.P t t' a b = O.P t t' b a := fun a b => O.P_symm t ht t' ht' a b
  have bA1 : ‖sdx_D1 (O.P t t') z z'‖ ≤ M1 * (t' - t) := by
    rw [← (sdx_D1_has hPc1 z z').fderiv]
    exact hD1 t ht t' ht' htt' z z'
  have hc2 : Continuous (fun w : Phase => sdx_D2 X w z) :=
    (sdx_D2_cont hXC1).comp (continuous_id.prodMk continuous_const)
  have hi2 : Integrable (fun w : Phase => ‖sdx_D2 X w z‖) (vlasovMeasure g 0) :=
    sds1_integrable_of_bdd hc2.norm (M := EX) (fun w => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hEX w z)
  have hL2 : ∫ w, ‖sdx_D2 X w z‖ ∂(vlasovMeasure g 0) ≤ LD := by
    have e : ∀ w : Phase, ‖sdx_D2 X w z‖ = ‖fderiv ℝ (fun a => X w a) z‖ :=
      fun w => by rw [(sdx_D2_has hXC1 w z).fderiv]
    simp_rw [e]
    exact hdr1' z
  have bA2 : ‖∫ w, O.P t t' w z' • sdx_D2 X w z ∂(vlasovMeasure g 0)‖ ≤ KP * (t' - t) * LD :=
    sds2_smul_L1 (c := fun w => O.P t t' w z') (V := fun w => sdx_D2 X w z)
      (fun w => hPΔ w z') hi2 hL2 (mul_nonneg hKP0 hΔ)
  have bA3 : ‖∫ w, X w z' • sdx_D2 (O.P t t') w z ∂(vlasovMeasure g 0)‖ ≤ M1 * (t' - t) * κ := by
    refine sds2_smul_L1' (c := fun w => X w z') (V := fun w => sdx_D2 (O.P t t') w z)
      (fun w => ?_) hci (hXcol' z') (mul_nonneg hM1 hΔ)
    rw [sds2_D2_eq_D1 hPc1 hsymP w z, ← (sdx_D1_has hPc1 z w).fderiv]
    exact hD1 t ht t' ht' htt' z w
  have hQΔ : ∀ w : Phase, |kernelComposition (vlasovMeasure g 0) (O.P t t') X w z'| ≤ KP * (t' - t) * κ := by
    intro w
    unfold kernelComposition
    calc |∫ v, O.P t t' w v * X v z' ∂(vlasovMeasure g 0)|
        ≤ ∫ v, |O.P t t' w v * X v z'| ∂(vlasovMeasure g 0) := abs_integral_le_integral_abs
      _ ≤ ∫ v, KP * (t' - t) * |X v z'| ∂(vlasovMeasure g 0) :=
          integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg _) (hci.const_mul _)
            (ae_of_all _ fun v => by
              show |O.P t t' w v * X v z'| ≤ KP * (t' - t) * |X v z'|
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hPΔ w v) (abs_nonneg _))
      _ = KP * (t' - t) * ∫ v, |X v z'| ∂(vlasovMeasure g 0) := integral_const_mul _ _
      _ ≤ KP * (t' - t) * κ := mul_le_mul_of_nonneg_left (hXcol' z') (mul_nonneg hKP0 hΔ)
  have bA4 : ‖∫ w, kernelComposition (vlasovMeasure g 0) (O.P t t') X w z' • sdx_D2 X w z
      ∂(vlasovMeasure g 0)‖ ≤ KP * (t' - t) * κ * LD :=
    sds2_smul_L1 (c := fun w => kernelComposition (vlasovMeasure g 0) (O.P t t') X w z')
      (V := fun w => sdx_D2 X w z) hQΔ hi2 hL2 (mul_nonneg (mul_nonneg hKP0 hΔ) hκ0)
  rw [hsub, hfder]
  refine (sds2_tri4 _ _ _ _).trans ?_
  have e : (M1 + KP * LD + M1 * κ + KP * κ * LD) * (t' - t)
      = M1 * (t' - t) + KP * (t' - t) * LD + M1 * (t' - t) * κ + KP * (t' - t) * κ * LD := by ring
  rw [e]
  linarith [bA1, bA2, bA3, bA4]

set_option maxHeartbeats 800000 in
/-- **Continuity in time of the first-mark derivative (`hDt`).** For `s ∈ [0,T]`, `t ↦ sdeD1 (P s t) a b`
is continuous on `[s,T]`. -/
theorem sds2_hDt {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (s : ℝ) (hs : s ∈ softTimeInterval T) (a b : Phase) :
    ContinuousOn (fun t => sdeD1 (O.P s t) a b) (Icc s T) := by
  obtain ⟨M, hM0, hM⟩ := sds2_inc_D1 hD O
  have hmemI : ∀ t ∈ Icc s T, t ∈ softTimeInterval T := fun t ht => ⟨hs.1.trans ht.1, ht.2⟩
  have hlip : ∀ x ∈ Icc s T, ∀ y ∈ Icc s T, x ≤ y →
      ‖sdeD1 (O.P s y) a b - sdeD1 (O.P s x) a b‖ ≤ M * (y - x) := by
    intro x hx y hy hxy
    exact hM s hs x (hmemI x hx) y (hmemI y hy) hx.1 hxy a b
  have hlip' : ∀ x ∈ Icc s T, ∀ y ∈ Icc s T,
      dist (sdeD1 (O.P s x) a b) (sdeD1 (O.P s y) a b) ≤ M * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have h := hlip x hx y hy hxy
      rw [norm_sub_rev, abs_of_nonpos (by linarith : x - y ≤ 0)]
      calc ‖sdeD1 (O.P s y) a b - sdeD1 (O.P s x) a b‖ ≤ M * (y - x) := h
        _ = M * -(x - y) := by ring
    · have h := hlip y hy x hx hxy
      rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
      exact h
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t ht hdist => ?_⟩
  show dist (sdeD1 (O.P s t) a b) (sdeD1 (O.P s t0) a b) < ε
  have h1 := hlip' t ht t0 ht0
  have h3 : M * dist t t0 ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM0
  have h4 : M * (ε / (M + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end RieszChaos.ProofsB
