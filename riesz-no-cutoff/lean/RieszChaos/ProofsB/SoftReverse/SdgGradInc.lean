module

public import RieszChaos.ProofsB.SoftReverse.SdgRowInc2
public import RieszChaos.ProofsB.SoftReverse.Sdu2
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.Sdk2Rd
public import RieszChaos.ProofsB.SoftReverse.SdkDiff3
public import RieszChaos.ProofsB.SoftReverse.SdgDRow
public import RieszChaos.ProofsB.SoftReverse.SdxL2b
public import RieszChaos.ProofsB.SoftReverse.SdtMeas
public import RieszChaos.ProofsB.SoftReverse.SdgGrad

/-! # Item (5): the gradient bound of the increment `P_{s,t'} - P_{s,t}` (prefix `sdg_`)

`sdg_grad_inc`: `N(P_{s,t'} - P_{s,t}) ≤ C' (1+ℓ)³ min(√Δ/d, Δ/d^{3/2})`, `Δ = t' - t`, from `sdx_grad_increment`,
with the bound of `N(P_{t,t'})` taken from the explicit hypothesis `hGrad` (item (4), the statement of `sdg_grad`),
the `L²` bound of `P_{t,t'}` from `sdg_L2_P`, and the kernel bounds of `sdx_drow`, `sdu_X`, `sdk_rowcol_deriv`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- `SdoKer` is monotone in its constant. -/
lemma sdg_SdoKer_mono {C₁ C₂ d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (h : SdoKer C₁ d T μ W) (hle : C₁ ≤ C₂) : SdoKer C₂ d T μ W :=
  { C'_one := le_trans h.C'_one hle
    d_pos := h.d_pos
    d_le := h.d_le
    T_pos := h.T_pos
    T_le := h.T_le
    wk := h.wk
    sup := fun s hs z z' => (h.sup s hs z z').trans (div_le_div_of_nonneg_right hle (sq_nonneg d))
    row := fun s hs z => (h.row s hs z).trans hle
    col := fun s hs z' => (h.col s hs z').trans hle
    time := fun s hs t ht z z' => (h.time s hs t ht z z').trans (div_le_div_of_nonneg_right hle h.d_pos.le) }

/-- Integrability in the first slot of a bounded, `C¹` kernel's derivative norm. -/
lemma sdg_int_fst {μ : Measure Phase} [IsFiniteMeasure μ] {F : Phase → Phase → ℝ}
    (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2)) {B : ℝ}
    (hB : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) p‖ ≤ B) (z' : Phase) :
    Integrable (fun z : Phase => ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')‖) μ := by
  have hc : Continuous (fun z : Phase => ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')‖) :=
    continuous_norm.comp ((hF.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const))
  exact Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB _)

/-- Integrability in the second slot of a bounded, `C¹` kernel's derivative norm. -/
lemma sdg_int_snd {μ : Measure Phase} [IsFiniteMeasure μ] {F : Phase → Phase → ℝ}
    (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2)) {B : ℝ}
    (hB : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) p‖ ≤ B) (z : Phase) :
    Integrable (fun w : Phase => ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, w)‖) μ := by
  have hc : Continuous (fun w : Phase => ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, w)‖) :=
    continuous_norm.comp ((hF.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))
  exact Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB _)

/-- The partial derivative in the second slot, integrated over the first slot, is bounded by the joint one. -/
lemma sdg_partial_fst_le {μ : Measure Phase} [IsProbabilityMeasure μ] {F : Phase → Phase → ℝ}
    (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2)) {B : ℝ}
    (hB : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) p‖ ≤ B) (z' : Phase) :
    ∫ z, ‖fderiv ℝ (fun a => F z a) z'‖ ∂μ
      ≤ ∫ z, ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, z')‖ ∂μ :=
  integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (sdg_int_fst hF hB z')
    (ae_of_all _ fun z => (sdk2_partial_le F hF z z').2)

/-- The partial derivative in the second slot, integrated over the second slot. -/
lemma sdg_partial_snd_le {μ : Measure Phase} [IsProbabilityMeasure μ] {F : Phase → Phase → ℝ}
    (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2)) {B : ℝ}
    (hB : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) p‖ ≤ B) (z : Phase) :
    ∫ w, ‖fderiv ℝ (fun a => F z a) w‖ ∂μ
      ≤ ∫ w, ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (z, w)‖ ∂μ :=
  integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) (sdg_int_snd hF hB z)
    (ae_of_all _ fun w => (sdk2_partial_le F hF z w).2)

/-- The `L²` bound of `P_{t,t'}` turned into the form with the minimum (case analysis). -/
lemma sdg_L2_le_min {Δ d ℓ Cp B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hΔ : 0 ≤ Δ) (hℓ : 0 ≤ ℓ)
    (hCp0 : 0 ≤ Cp) (hB0 : 0 ≤ B)
    (h1 : B ≤ Cp * Real.sqrt (Δ * (1 + ℓ))) (h2 : B ≤ Cp * (Δ / Real.sqrt d)) :
    B ≤ Cp * (1 + ℓ) * min (Real.sqrt Δ / d) (Δ / d ^ ((3:ℝ) / 2)) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hd32 : d ^ ((3:ℝ) / 2) = d * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, show ((3:ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one]
  have hsℓ : Real.sqrt (1 + ℓ) ≤ 1 + ℓ := by
    have hu := Real.sq_sqrt (show (0:ℝ) ≤ 1 + ℓ by linarith)
    have hu0 := Real.sqrt_nonneg (1 + ℓ)
    nlinarith
  have k1 : Real.sqrt (Δ * (1 + ℓ)) ≤ (1 + ℓ) * (Real.sqrt Δ / d) := by
    rw [Real.sqrt_mul hΔ]
    have hs2 : Real.sqrt Δ ≤ Real.sqrt Δ / d := by
      rw [le_div_iff₀ hd]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hd1
    calc Real.sqrt Δ * Real.sqrt (1 + ℓ) ≤ Real.sqrt Δ * (1 + ℓ) :=
          mul_le_mul_of_nonneg_left hsℓ (Real.sqrt_nonneg _)
      _ = (1 + ℓ) * Real.sqrt Δ := by ring
      _ ≤ (1 + ℓ) * (Real.sqrt Δ / d) := mul_le_mul_of_nonneg_left hs2 (by linarith)
  have k2 : Δ / Real.sqrt d ≤ Δ / d ^ ((3:ℝ) / 2) := by
    rw [hd32]
    exact div_le_div_of_nonneg_left hΔ (mul_pos hd hsd) (mul_le_of_le_one_left hsd.le hd1)
  rcases le_total (Real.sqrt Δ / d) (Δ / d ^ ((3:ℝ) / 2)) with hxy | hxy
  · rw [min_eq_left hxy]
    calc B ≤ Cp * Real.sqrt (Δ * (1 + ℓ)) := h1
      _ ≤ Cp * ((1 + ℓ) * (Real.sqrt Δ / d)) := mul_le_mul_of_nonneg_left k1 hCp0
      _ = Cp * (1 + ℓ) * (Real.sqrt Δ / d) := by ring
  · rw [min_eq_right hxy]
    have hm0 : 0 ≤ Δ / d ^ ((3:ℝ) / 2) := div_nonneg hΔ (Real.rpow_nonneg hd.le _)
    calc B ≤ Cp * (Δ / Real.sqrt d) := h2
      _ ≤ Cp * (Δ / d ^ ((3:ℝ) / 2)) := mul_le_mul_of_nonneg_left k2 hCp0
      _ ≤ Cp * (1 + ℓ) * (Δ / d ^ ((3:ℝ) / 2)) := by
          nlinarith [mul_nonneg (mul_nonneg hCp0 hm0) hℓ]

/-- Pure algebra for the final constant. -/
lemma sdg_alg (N A B κ a Cg Cp Cr ℓ m : ℝ) (hN : N ≤ (1 + κ) * (A + a * B)) (hκ : 0 ≤ κ)
    (ha : a = (1 + κ) * (Cr * (1 + ℓ))) (hCr : 0 ≤ Cr) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg)
    (hA : A ≤ Cg * (1 + ℓ) ^ 2 * m) (hB : B ≤ Cp * (1 + ℓ) * m) (hB0 : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hm : 0 ≤ m) :
    N ≤ (1 + κ) * (Cg + (1 + κ) * Cr * Cp) * (1 + ℓ) ^ 3 * m := by
  have hℓ1 : 1 ≤ 1 + ℓ := by linarith
  have haB : a * B ≤ (1 + κ) * (Cr * (1 + ℓ)) * (Cp * (1 + ℓ) * m) := by
    rw [ha]
    exact mul_le_mul_of_nonneg_left hB (mul_nonneg (by linarith) (mul_nonneg hCr (by linarith)))
  have hK0 : 0 ≤ (1 + κ) * (Cg + (1 + κ) * Cr * Cp) :=
    mul_nonneg (by linarith) (add_nonneg hCg (mul_nonneg (mul_nonneg (by linarith) hCr) hCp))
  have h2 : (1 + ℓ) ^ 2 ≤ (1 + ℓ) ^ 3 := by nlinarith
  calc N ≤ (1 + κ) * (A + a * B) := hN
    _ ≤ (1 + κ) * (Cg * (1 + ℓ) ^ 2 * m + (1 + κ) * (Cr * (1 + ℓ)) * (Cp * (1 + ℓ) * m)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA haB) (by linarith)
    _ = (1 + κ) * (Cg + (1 + κ) * Cr * Cp) * (1 + ℓ) ^ 2 * m := by ring
    _ ≤ (1 + κ) * (Cg + (1 + κ) * Cr * Cp) * (1 + ℓ) ^ 3 * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK0) hm


/-- **Item (5).** The gradient bound of the increment, with the item (4) bound `hGrad` as an explicit hypothesis
(the statement of `sdg_grad`). Constants depend only on `C`, `C₁` (and on the constant of `hGrad`). -/
theorem sdg_grad_inc (C C₁ : ℝ)
    (hGrad : ∀ Cq Cp : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData Cq d T χ g Φ)
      (O : SdyOps Cp d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t →
        Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t a z') z‖ ^ 2
            ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          ≤ C' * (1 + Real.log (1 / d)) ^ 2 * min (Real.sqrt (t - s) / d) ((t - s) / d ^ ((3:ℝ) / 2))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
        Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖ ^ 2
            ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          ≤ C' * (1 + Real.log (1 / d)) ^ 3
            * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) := by
  obtain ⟨Ck, hCk1, hkerF⟩ := sdk2_ker C
  obtain ⟨Cw, hCw0, hCw⟩ := sdk_W_diff C
  obtain ⟨Cr, hCr0, hCrc⟩ := sdk_rowcol_deriv C
  obtain ⟨Cg, hCg0, hG⟩ := hGrad C C₁
  obtain ⟨Cp, hCp0, hP⟩ := sdg_L2_P C C₁
  set Cs : ℝ := max Ck C₁ with hCsdef
  have hCs0 : 0 ≤ Cs := le_max_of_le_left (by linarith)
  set κ : ℝ := Cs * Real.exp (2 * Cs) with hκdef
  have hκ0 : 0 ≤ κ := mul_nonneg hCs0 (Real.exp_pos _).le
  refine ⟨(1 + κ) * (Cg + (1 + κ) * Cr * Cp),
    mul_nonneg (by linarith) (add_nonneg hCg0 (mul_nonneg (mul_nonneg (by linarith) hCr0) hCp0)), ?_⟩
  intro d T χ g Φ h O s hs t ht t' ht' hst htt'
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont h h0).measurable (h.pos 0 h0)
  have hd : 0 < d := h.d_pos
  have hd1 : d ≤ 1 := h.d_le
  have hT : 0 ≤ T := h.T_pos.le
  have hT1 : T ≤ 1 := by nlinarith [h.C_one, h.T_pos, h.T_small]
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr hd1)
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  have hK : SdoKer Cs d T (vlasovMeasure g 0) (sdyW χ d g Φ) :=
    sdg_SdoKer_mono (hkerF d T χ g Φ h) (le_max_left Ck C₁)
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
  obtain ⟨L, hL⟩ := sdu_P_dbd hK hTc hM hR hfix O
  have hrS : ∀ r ∈ uIoc s t, r ∈ softTimeInterval T :=
    fun r hr => uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
  have hts1 : |t - s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  -- the kernel `kpC` on the slices `[t,r]`
  have hXbd : ∀ r ∈ softTimeInterval T,
      (∀ z : Phase, ∫ w, |kpC hK.wk (kpExt O.Tt 0 T) t r z w| ∂(vlasovMeasure g 0) ≤ κ) ∧
      (∀ w : Phase, ∫ z, |kpC hK.wk (kpExt O.Tt 0 T) t r z w| ∂(vlasovMeasure g 0) ≤ κ) := by
    intro r hr
    obtain ⟨X, hXeq, -, -, -, -, hb1, hb2⟩ := sdu_X hK hTc hM hR hfix O t ht r hr
    subst hXeq
    have hrt : |t - r| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
    have hκr : Cs * Real.exp (2 * Cs) * |t - r| ≤ κ :=
      mul_le_of_le_one_right (mul_nonneg hCs0 (Real.exp_pos _).le) hrt
    exact ⟨fun z => (hb1 z).trans hκr, fun w => (hb2 w).trans hκr⟩
  -- the derivative of the kernel `sdyW` in the slots, on `uIoc s t`
  have hΛ : ∀ r ∈ uIoc s t,
      (∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun a => sdyW χ d g Φ (kpProj 0 T r) z a) z'‖
          ∂(vlasovMeasure g 0) ≤ Cr * (1 + Real.log (1 / d))) ∧
      (∀ z : Phase, ∫ z', ‖fderiv ℝ (fun a => sdyW χ d g Φ (kpProj 0 T r) z a) z'‖
          ∂(vlasovMeasure g 0) ≤ Cr * (1 + Real.log (1 / d))) := by
    intro r hr
    have hp : kpProj 0 T r ∈ softTimeInterval T := kpProj_mem hT r
    obtain ⟨hFc, hFb⟩ := hCw d T χ g Φ h (kpProj 0 T r) hp
    have hB : ∀ p : Phase × Phase,
        ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ (kpProj 0 T r) q.1 q.2) p‖
          ≤ Cw * (d ^ (-(3:ℝ)) + 1) := by
      intro p
      have h3 := (sdt_sdyE_le 3 (by norm_num) hd (sdyX Φ (kpProj 0 T r) p.1 p.2)).2
      exact (hFb p.1 p.2).trans (mul_le_mul_of_nonneg_left (by linarith) hCw0)
    obtain ⟨hA, hB', -, -⟩ := hCrc d T χ g Φ h (kpProj 0 T r) hp
    exact ⟨fun z' => (sdg_partial_fst_le (F := fun a b => sdyW χ d g Φ (kpProj 0 T r) a b) hFc hB z').trans
        (hB' z'),
      fun z => (sdg_partial_snd_le (F := fun a b => sdyW χ d g Φ (kpProj 0 T r) a b) hFc hB z).trans
        (hA z)⟩
  obtain ⟨hdr1, hdr2⟩ := sdgD_drow hK.wk hTc hM hR t s κ (Cr * (1 + Real.log (1 / d))) hκ0
    (fun r hr => (hXbd r (hrS r hr)).1) (fun r hr => (hXbd r (hrS r hr)).2)
    (fun r hr => (hΛ r hr).1) (fun r hr => (hΛ r hr).2)
  have ha0 : 0 ≤ (1 + κ) * (Cr * (1 + Real.log (1 / d))) :=
    mul_nonneg (by linarith) (mul_nonneg hCr0 (by linarith))
  have hab : ∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun a => kpC hK.wk (kpExt O.Tt 0 T) t s z a) z'‖
      ∂(vlasovMeasure g 0) ≤ (1 + κ) * (Cr * (1 + Real.log (1 / d))) :=
    fun z' => (hdr1 z').trans (mul_le_of_le_one_right ha0 hts1)
  have hab' : ∀ z : Phase, ∫ z', ‖fderiv ℝ (fun a => kpC hK.wk (kpExt O.Tt 0 T) t s z a) z'‖
      ∂(vlasovMeasure g 0) ≤ (1 + κ) * (Cr * (1 + Real.log (1 / d))) :=
    fun z => (hdr2 z).trans (mul_le_of_le_one_right ha0 hts1)
  obtain ⟨X, hXeq, hXrep, hXC1, hXD, hXB, -, -⟩ := sdu_X hK hTc hM hR hfix O t ht s hs
  subst hXeq
  have hPD : ∃ D : ℝ, ∀ p : Phase × Phase, ‖fderiv ℝ (fun p : Phase × Phase => O.P t t' p.1 p.2) p‖ ≤ D :=
    ⟨L, fun p => hL t ht t' ht' p.1 p.2⟩
  have hG2 := sdx_grad_increment O hs ht ht' (kpC hK.wk (kpExt O.Tt 0 T) t s) hXC1 hXB hXD hXrep hPD
    (κ := κ) (a₁ := (1 + κ) * (Cr * (1 + Real.log (1 / d)))) (a₂ := (1 + κ) * (Cr * (1 + Real.log (1 / d))))
    (hXbd s hs).1 (hXbd s hs).2 hab hab'
  rw [Real.sqrt_mul_self ha0] at hG2
  have hGt := hG d T χ g Φ h O t ht t' ht' htt'
  have hPt := hP d T χ g Φ h O t ht t' ht' htt'
  have hm0 : 0 ≤ min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) :=
    le_min (div_nonneg (Real.sqrt_nonneg _) hd.le) (div_nonneg hΔ (Real.rpow_nonneg hd.le _))
  have hB_le := sdg_L2_le_min hd hd1 hΔ hℓ hCp0 (Real.sqrt_nonneg _) hPt.1 hPt.2
  exact sdg_alg _ _ _ κ _ Cg Cp Cr _ _ hG2 hκ0 rfl hCr0 hCp0 hCg0 hGt hB_le (Real.sqrt_nonneg _) hℓ hm0

/-- **Item (5), hypothesis-free.** `sdg_grad_inc` with `hGrad` discharged by `sdg_grad` (SdgGrad.lean). -/
theorem sdg_grad_inc_free (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
      Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
        ≤ C' * (1 + Real.log (1 / d)) ^ 3
          * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) :=
  sdg_grad_inc C C₁ sdg_grad

end RieszChaos.ProofsB
