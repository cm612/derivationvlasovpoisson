module

public import RieszChaos.ProofsB.Lead.CrfE

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

/-- The tail of the layer-cake weight outside the good set. -/
theorem crf_tail_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {r K : ℝ} (hK0 : 0 ≤ K)
    (hPr : ∀ a b : ℝ, 0 < a → 0 < b → crfP f r {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧
      ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ≤ ENNReal.ofReal (K * min (min (a ^ 3) (b ^ 3))
        (a ^ 3 * b ^ 3 / 1 ^ 3)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ p in (crsGood ρ)ᶜ, crfG p ∂(crfP f r) ≤ ENNReal.ofReal (33 * K * ρ) := by
  have h1 : Measurable (fun ω : CrsVar => ‖ω.2.2‖) := measurable_snd.snd.norm
  have h2 : Measurable (fun ω : CrsVar => ‖ω.2.2 + (ω.1.2 - ω.2.1)‖) :=
    (measurable_snd.snd.add ((measurable_fst.snd).sub (measurable_snd.fst))).norm
  have h10 : ∀ ω : CrsVar, 0 ≤ ‖ω.2.2‖ := fun _ => norm_nonneg _
  have h20 : ∀ ω : CrsVar, 0 ≤ ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ := fun _ => norm_nonneg _
  have hA : ∫⁻ ω in {ω : CrsVar | ‖ω.2.2‖ ≤ ρ}, crfG ω ∂(crfP f r) ≤ ENNReal.ofReal (9 * K * ρ / 1 ^ 2) :=
    crs_layer_near (P := crfP f r) (R1 := fun ω : CrsVar => ‖ω.2.2‖)
      (R2 := fun ω : CrsVar => ‖ω.2.2 + (ω.1.2 - ω.2.1)‖) h1 h2 h10 h20 one_pos hK0 hPr hρ
  have h2ρ : 0 < 2 * ρ := by linarith
  have hB : ∫⁻ ω in {ω : CrsVar | ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ 2 * ρ}, crfG ω ∂(crfP f r)
      ≤ ENNReal.ofReal (9 * K * (2 * ρ) / 1 ^ 2) :=
    crs_layer_near' (P := crfP f r) (R1 := fun ω : CrsVar => ‖ω.2.2‖)
      (R2 := fun ω : CrsVar => ‖ω.2.2 + (ω.1.2 - ω.2.1)‖) h1 h2 h10 h20 one_pos hK0 hPr h2ρ
  have hinv : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hC : ∫⁻ ω in {ω : CrsVar | ρ⁻¹ ≤ ‖ω.2.2‖}, crfG ω ∂(crfP f r)
      ≤ ENNReal.ofReal (6 * K / ρ⁻¹) :=
    crs_layer_far (P := crfP f r) (R1 := fun ω : CrsVar => ‖ω.2.2‖)
      (R2 := fun ω : CrsVar => ‖ω.2.2 + (ω.1.2 - ω.2.1)‖) h1 h2 h10 h20 one_pos hK0 hPr hinv
  have hsub : (crsGood ρ)ᶜ ⊆ {ω : CrsVar | ‖ω.2.2‖ ≤ ρ} ∪
      ({ω : CrsVar | ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ 2 * ρ} ∪ {ω : CrsVar | ρ⁻¹ ≤ ‖ω.2.2‖}) := by
    intro ω hω
    simp only [crsGood, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_lt] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases hω with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hsum : ENNReal.ofReal (9 * K * ρ / 1 ^ 2) + (ENNReal.ofReal (9 * K * (2 * ρ) / 1 ^ 2) +
      ENNReal.ofReal (6 * K / ρ⁻¹)) = ENNReal.ofReal (33 * K * ρ) := by
    have n1 : 0 ≤ 9 * K * ρ / 1 ^ 2 := by positivity
    have n2 : 0 ≤ 9 * K * (2 * ρ) / 1 ^ 2 := by positivity
    have n3 : 0 ≤ 6 * K / ρ⁻¹ := by positivity
    rw [← ENNReal.ofReal_add n2 n3, ← ENNReal.ofReal_add n1 (by positivity)]
    congr 1
    field_simp
    ring
  calc ∫⁻ p in (crsGood ρ)ᶜ, crfG p ∂(crfP f r)
      ≤ ∫⁻ p in ({ω : CrsVar | ‖ω.2.2‖ ≤ ρ} ∪
          ({ω : CrsVar | ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ 2 * ρ} ∪ {ω : CrsVar | ρ⁻¹ ≤ ‖ω.2.2‖})),
          crfG p ∂(crfP f r) := lintegral_mono_set hsub
    _ ≤ (∫⁻ p in {ω : CrsVar | ‖ω.2.2‖ ≤ ρ}, crfG p ∂(crfP f r)) +
          ∫⁻ p in ({ω : CrsVar | ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ 2 * ρ} ∪
            {ω : CrsVar | ρ⁻¹ ≤ ‖ω.2.2‖}), crfG p ∂(crfP f r) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ p in {ω : CrsVar | ‖ω.2.2‖ ≤ ρ}, crfG p ∂(crfP f r)) +
          ((∫⁻ p in {ω : CrsVar | ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ 2 * ρ}, crfG p ∂(crfP f r)) +
          ∫⁻ p in {ω : CrsVar | ρ⁻¹ ≤ ‖ω.2.2‖}, crfG p ∂(crfP f r)) :=
          add_le_add le_rfl (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (9 * K * ρ / 1 ^ 2) + (ENNReal.ofReal (9 * K * (2 * ρ) / 1 ^ 2) +
          ENNReal.ofReal (6 * K / ρ⁻¹)) := add_le_add hA (add_le_add hB hC)
    _ = ENNReal.ofReal (33 * K * ρ) := hsum

/-- Restriction of the layer-cake measure as a density integral. -/
lemma crf_restrict_P {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) {S : Set CrsVar} (hS : MeasurableSet S) :
    ∫⁻ p in S, crfG p ∂(crfP f r) = ∫⁻ p in S, ENNReal.ofReal (crfDens f r p) * crfG p := by
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  unfold crfP
  rw [lintegral_withDensity_eq_lintegral_mul volume (crf_dens_meas hb hr)
    (crfG_meas.indicator hS)]
  congr 1
  funext p
  by_cases hp : p ∈ S
  · simp [indicator_of_mem hp]
  · simp [indicator_of_notMem hp]

/-- The pointwise-to-lintegral bound for the free integrand. -/
lemma crf_lint_abs {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {r : ℝ} (hr : r ∈ softTimeInterval T0) {S : Set CrsVar} (hS : MeasurableSet S) :
    ∫⁻ p in S, ENNReal.ofReal ‖crsFree f r p‖ ≤
      ENNReal.ofReal (4 * B ^ 2) * ∫⁻ p in S, crfG p ∂(crfP f r) := by
  rw [crf_restrict_P hb hr hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  have hpt := crf_pt_bound hb hB0 hBb hr p
  have hdens : 0 ≤ crfDens f r p := by
    unfold crfDens
    have := crf_pos hb hr (p.1.1, p.1.2)
    have := crf_pos hb hr (p.1.1, p.2.1)
    positivity
  have hRt : 0 ≤ (‖p.2.2‖ ^ 2)⁻¹ * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹ := by positivity
  calc ENNReal.ofReal ‖crsFree f r p‖
      ≤ ENNReal.ofReal (4 * B ^ 2 * (crfDens f r p *
          ((‖p.2.2‖ ^ 2)⁻¹ * (‖p.2.2 + (p.1.2 - p.2.1)‖ ^ 2)⁻¹))) :=
        ENNReal.ofReal_le_ofReal hpt
    _ = ENNReal.ofReal (4 * B ^ 2) * (ENNReal.ofReal (crfDens f r p) * crfG p) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hdens, crfG]

end RieszChaos.ProofsB
