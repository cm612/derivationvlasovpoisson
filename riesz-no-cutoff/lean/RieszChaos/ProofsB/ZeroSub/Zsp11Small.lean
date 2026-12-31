module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Dens

/-!
# zsp_11: integrals over the small set `{F < a}`

For `0 ≤ p`, `p + 1/4 < 1`: on `{F < a}`, `F^(-p) ≤ a^(1/4) F^(-(p+1/4))`. Hence
`∫ 1_{F<a} F^(-p) ≤ C a^(1/4)` and the same with a kernel factor `‖K(x - w.1)‖`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsp11_small_pt {F0 a p : ℝ} (hF : 0 < F0) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    (if F0 < a then F0 ^ (-p) else 0) ≤ a ^ (1 / 4 : ℝ) * F0 ^ (-(p + 1 / 4)) := by
  split_ifs with h
  · have hsplit : F0 ^ (-p) = F0 ^ (-(p + 1 / 4)) * F0 ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hF]
      congr 1
      ring
    have hle : F0 ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hF.le h.le (by norm_num)
    have hnn : 0 ≤ F0 ^ (-(p + 1 / 4)) := Real.rpow_nonneg hF.le _
    rw [hsplit]
    calc F0 ^ (-(p + 1 / 4)) * F0 ^ (1 / 4 : ℝ)
        = F0 ^ (1 / 4 : ℝ) * F0 ^ (-(p + 1 / 4)) := mul_comm _ _
      _ ≤ a ^ (1 / 4 : ℝ) * F0 ^ (-(p + 1 / 4)) := mul_le_mul_of_nonneg_right hle hnn
  · have : 0 ≤ a ^ (1 / 4 : ℝ) * F0 ^ (-(p + 1 / 4)) :=
      mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hF.le _)
    exact this

theorem zsp11_small_int {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p + 1 / 4 < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ a : ℝ, 0 ≤ a →
      Integrable (fun w : Phase => if F N s w < a then F N s w ^ (-p) else 0)
        (vlasovMeasure (F N) s) ∧
      ∫ w, (if F N s w < a then F N s w ^ (-p) else 0) ∂(vlasovMeasure (F N) s)
        ≤ C * a ^ (1 / 4 : ℝ) := by
  obtain ⟨C0, hC0, hw⟩ := zsp11_weight_int hS (q := p + 1 / 4) (by linarith) hp1
  refine ⟨C0, hC0, fun N hN s hs a ha => ?_⟩
  obtain ⟨hI, hInt⟩ := hw N hN s hs
  have hmeasF : Measurable (fun w : Phase => F N s w) :=
    (hS.smooth N hN s hs).continuous.measurable
  have hmeas : Measurable (fun w : Phase => if F N s w < a then F N s w ^ (-p) else 0) :=
    Measurable.ite (measurableSet_lt hmeasF measurable_const)
      ((hmeasF.pow_const _)) measurable_const
  have hdom : Integrable (fun w : Phase => a ^ (1 / 4 : ℝ) * F N s w ^ (-(p + 1 / 4)))
      (vlasovMeasure (F N) s) := hI.const_mul _
  have hnn : ∀ w : Phase, 0 ≤ (if F N s w < a then F N s w ^ (-p) else 0) := by
    intro w
    split_ifs
    · exact Real.rpow_nonneg (hS.pos N hN s hs w).le _
    · exact le_refl _
  constructor
  · refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]
    exact zsp11_small_pt (hS.pos N hN s hs w) ha hp0
  · calc ∫ w, (if F N s w < a then F N s w ^ (-p) else 0) ∂(vlasovMeasure (F N) s)
        ≤ ∫ w, a ^ (1 / 4 : ℝ) * F N s w ^ (-(p + 1 / 4))
            ∂(vlasovMeasure (F N) s) :=
          integral_mono_of_nonneg (Eventually.of_forall hnn) hdom
            (Eventually.of_forall fun w => zsp11_small_pt (hS.pos N hN s hs w) ha hp0)
      _ = a ^ (1 / 4 : ℝ) * ∫ w, F N s w ^ (-(p + 1 / 4)) ∂(vlasovMeasure (F N) s) :=
          integral_const_mul _ _
      _ ≤ a ^ (1 / 4 : ℝ) * C0 :=
          mul_le_mul_of_nonneg_left hInt (Real.rpow_nonneg ha _)
      _ = C0 * a ^ (1 / 4 : ℝ) := mul_comm _ _

theorem zsp11_small_row {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p + 1 / 4 < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ x : Pos, ∀ a : ℝ, 0 ≤ a →
      Integrable (fun w : Phase => (if F N s w < a then F N s w ^ (-p) else 0) *
        ‖RieszChaos.rieszKernel α (x - w.1)‖) (vlasovMeasure (F N) s) ∧
      ∫ w, (if F N s w < a then F N s w ^ (-p) else 0) * ‖RieszChaos.rieszKernel α (x - w.1)‖
        ∂(vlasovMeasure (F N) s) ≤ C * a ^ (1 / 4 : ℝ) := by
  obtain ⟨C0, hC0, hw⟩ := zsp11_row_int hS hα0 hα3 (q := p + 1 / 4) (by linarith) hp1
  refine ⟨C0, hC0, fun N hN s hs x a ha => ?_⟩
  obtain ⟨hI, hInt⟩ := hw N hN s hs x
  have hmeasF : Measurable (fun w : Phase => F N s w) :=
    (hS.smooth N hN s hs).continuous.measurable
  have hmeasK : Measurable (fun w : Phase => ‖RieszChaos.rieszKernel α (x - w.1)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_const.sub measurable_fst)).norm
  have hmeas : Measurable (fun w : Phase =>
      (if F N s w < a then F N s w ^ (-p) else 0) * ‖RieszChaos.rieszKernel α (x - w.1)‖) :=
    (Measurable.ite (measurableSet_lt hmeasF measurable_const)
      (hmeasF.pow_const _) measurable_const).mul hmeasK
  have hdom : Integrable (fun w : Phase =>
      a ^ (1 / 4 : ℝ) * (F N s w ^ (-(p + 1 / 4)) * ‖RieszChaos.rieszKernel α (x - w.1)‖))
      (vlasovMeasure (F N) s) := hI.const_mul _
  have hnn : ∀ w : Phase, 0 ≤ (if F N s w < a then F N s w ^ (-p) else 0) *
      ‖RieszChaos.rieszKernel α (x - w.1)‖ := by
    intro w
    apply mul_nonneg _ (norm_nonneg _)
    split_ifs
    · exact Real.rpow_nonneg (hS.pos N hN s hs w).le _
    · exact le_refl _
  have hpt : ∀ w : Phase, (if F N s w < a then F N s w ^ (-p) else 0) *
      ‖RieszChaos.rieszKernel α (x - w.1)‖ ≤
      a ^ (1 / 4 : ℝ) * (F N s w ^ (-(p + 1 / 4)) * ‖RieszChaos.rieszKernel α (x - w.1)‖) := by
    intro w
    have h := mul_le_mul_of_nonneg_right
      (zsp11_small_pt (hS.pos N hN s hs w) ha hp0) (norm_nonneg (RieszChaos.rieszKernel α (x - w.1)))
    calc _ ≤ _ := h
      _ = _ := by ring
  constructor
  · refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]
    exact hpt w
  · calc ∫ w, (if F N s w < a then F N s w ^ (-p) else 0) * ‖RieszChaos.rieszKernel α (x - w.1)‖
          ∂(vlasovMeasure (F N) s)
        ≤ ∫ w, a ^ (1 / 4 : ℝ) * (F N s w ^ (-(p + 1 / 4)) *
            ‖RieszChaos.rieszKernel α (x - w.1)‖) ∂(vlasovMeasure (F N) s) :=
          integral_mono_of_nonneg (Eventually.of_forall hnn) hdom (Eventually.of_forall hpt)
      _ = a ^ (1 / 4 : ℝ) * ∫ w, F N s w ^ (-(p + 1 / 4)) *
            ‖RieszChaos.rieszKernel α (x - w.1)‖ ∂(vlasovMeasure (F N) s) :=
          integral_const_mul _ _
      _ ≤ a ^ (1 / 4 : ℝ) * C0 :=
          mul_le_mul_of_nonneg_left hInt (Real.rpow_nonneg ha _)
      _ = C0 * a ^ (1 / 4 : ℝ) := mul_comm _ _

end RieszChaos.ProofsB
