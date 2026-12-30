module

public import RieszChaos.ProofsB.Lead.CrfD

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

/-- The layer-cake weight `R1^{-2} R2^{-2}` on `CrsVar`, as an extended real. -/
noncomputable def crfG (p : CrsVar) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖p.2.2‖ ^ 2)⁻¹ * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹)

lemma crfG_meas : Measurable crfG := by
  unfold crfG
  exact ENNReal.measurable_ofReal.comp
    (((measurable_snd.snd.norm.pow_const 2).inv).mul
      (((measurable_snd.snd.add ((measurable_fst.snd).sub (measurable_snd.fst))).norm.pow_const 2).inv))

lemma crf_pt_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {r : ℝ} (hr : r ∈ softTimeInterval T0) (p : CrsVar) :
    ‖crsFree f r p‖ ≤ 4 * B ^ 2 * (crfDens f r p *
      ((‖p.2.2‖ ^ 2)⁻¹ * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹)) := by
  have hD1 : 0 ≤ f r (p.1.1, p.1.2) := (crf_pos hb hr _).le
  have hD2 : 0 ≤ f r (p.1.1, p.2.1) := (crf_pos hb hr _).le
  have hdens : 0 ≤ crfDens f r p := by unfold crfDens; positivity
  set Δ := velocityScore f r (p.1.1, p.1.2) - velocityScore f r (p.1.1, p.2.1) with hΔdef
  have hΔ : ‖Δ‖ ≤ 2 * B := by
    rw [hΔdef]
    have h1 := hBb r hr (p.1.1, p.1.2)
    have h2 := hBb r hr (p.1.1, p.2.1)
    linarith [norm_sub_le (velocityScore f r (p.1.1, p.1.2)) (velocityScore f r (p.1.1, p.2.1))]
  have hK1 : ‖rieszKernel 2 p.2.2‖ ≤ (‖p.2.2‖ ^ 2)⁻¹ := by
    have h := tns_K_norm_le p.2.2
    rwa [tns_rpow_m2 (norm_nonneg _)] at h
  have hK2 : ‖rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))‖ ≤ (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹ := by
    have h := tns_K_norm_le (p.2.2 + (p.1.2 - p.2.1))
    rwa [tns_rpow_m2 (norm_nonneg _)] at h
  have hu : |⟪Δ, rieszKernel 2 p.2.2⟫_ℝ| ≤ 2 * B * (‖p.2.2‖ ^ 2)⁻¹ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hΔ hK1 (norm_nonneg _) (by linarith))
  have hw : |⟪Δ, rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))⟫_ℝ| ≤
      2 * B * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hΔ hK2 (norm_nonneg _) (by linarith))
  have hcf : crsFree f r p = f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1) *
      (⟪Δ, rieszKernel 2 p.2.2⟫_ℝ * ⟪Δ, rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))⟫_ℝ) := rfl
  rw [hcf, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hD1 hD2), abs_mul]
  have hprod : |⟪Δ, rieszKernel 2 p.2.2⟫_ℝ| * |⟪Δ, rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))⟫_ℝ| ≤
      (2 * B * (‖p.2.2‖ ^ 2)⁻¹) * (2 * B * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹) :=
    mul_le_mul hu hw (abs_nonneg _) (by have := inv_nonneg.2 (sq_nonneg ‖p.2.2‖); positivity)
  have hfin := mul_le_mul_of_nonneg_left hprod (mul_nonneg hD1 hD2)
  unfold crfDens
  calc f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1) *
        (|⟪Δ, rieszKernel 2 p.2.2⟫_ℝ| * |⟪Δ, rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))⟫_ℝ|)
      ≤ f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1) *
        ((2 * B * (‖p.2.2‖ ^ 2)⁻¹) * (2 * B * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹)) := hfin
    _ = 4 * B ^ 2 * (f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1) *
        ((‖p.2.2‖ ^ 2)⁻¹ * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹)) := by ring

lemma crf_ma_mb {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) :
    Measurable (fun p : CrsVar => f r (p.1.1, p.1.2)) ∧
      Measurable (fun p : CrsVar => f r (p.1.1, p.2.1)) := by
  have hf : Measurable (f r) := crf_meas hb hr
  exact ⟨hf.comp measurable_fst, hf.comp ((measurable_fst.fst).prodMk (measurable_snd.fst))⟩

lemma crf_meas_free {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) : Measurable (crsFree f r) := by
  obtain ⟨m_a, m_b⟩ := crf_ma_mb hb hr
  have hv : Continuous (velocityScore f r) := crf_score_cont hb hr
  have m_va : Measurable (fun p : CrsVar => velocityScore f r (p.1.1, p.1.2)) :=
    hv.measurable.comp measurable_fst
  have m_vb : Measurable (fun p : CrsVar => velocityScore f r (p.1.1, p.2.1)) :=
    hv.measurable.comp ((measurable_fst.fst).prodMk (measurable_snd.fst))
  have m_D : Measurable (fun p : CrsVar =>
      velocityScore f r (p.1.1, p.1.2) - velocityScore f r (p.1.1, p.2.1)) := m_va.sub m_vb
  have m_K1 : Measurable (fun p : CrsVar => rieszKernel 2 p.2.2) :=
    tns_K_meas.comp (measurable_snd.snd)
  have m_K2 : Measurable (fun p : CrsVar => rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))) :=
    tns_K_meas.comp ((measurable_snd.snd).add ((measurable_fst.snd).sub (measurable_snd.fst)))
  unfold crsFree
  exact (m_a.mul m_b).mul ((m_D.inner m_K1).mul (m_D.inner m_K2))

lemma crf_dens_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) :
    Measurable (fun p : CrsVar => ENNReal.ofReal (crfDens f r p)) := by
  obtain ⟨m_a, m_b⟩ := crf_ma_mb hb hr
  exact ENNReal.measurable_ofReal.comp (m_a.mul m_b)

instance crfP_sfinite (f : ℝ → Phase → ℝ) (r : ℝ) : SFinite (crfP f r) := by
  unfold crfP; infer_instance

/-- Total mass of the layer-cake weight, from the layer-cake lemma. -/
theorem crf_total {T0 : ℝ} {f : ℝ → Phase → ℝ} {r K : ℝ} (hK0 : 0 ≤ K)
    (hPr : ∀ a b : ℝ, 0 < a → 0 < b → crfP f r {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧
      ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ≤ ENNReal.ofReal (K * min (min (a ^ 3) (b ^ 3))
        (a ^ 3 * b ^ 3 / 1 ^ 3))) :
    ∫⁻ p, crfG p ∂(crfP f r) ≤ ENNReal.ofReal (15 * K / 1) :=
  crs_layer_all (P := crfP f r) (R1 := fun ω : CrsVar => ‖ω.2.2‖)
    (R2 := fun ω : CrsVar => ‖ω.2.2 + (ω.1.2 - ω.2.1)‖)
    (measurable_snd.snd.norm) (measurable_snd.snd.add ((measurable_fst.snd).sub (measurable_snd.fst))).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) one_pos hK0 hPr

end RieszChaos.ProofsB
