module

public import RieszChaos.ProofsB.Lead.CrfC
public import RieszChaos.ProofsB.Lead.CrsLayer

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace RieszChaos.ProofsB

lemma crf_toReal_ofReal_eq {x : ℝ≥0∞} (hx : x ≠ ∞) : ENNReal.ofReal x.toReal = x :=
  ENNReal.ofReal_toReal hx

/-- The real constant of the free-side measure bound. -/
noncomputable def crfK (C : ℝ) : ℝ :=
  C ^ 2 * (∫⁻ p, crfW1 p).toReal * (((∫⁻ w, crfW2 w)).toReal * crfKap.toReal
    + crfKap.toReal ^ 2)

lemma crfK_nonneg (C : ℝ) (hC : 0 ≤ C) : 0 ≤ crfK C := by
  unfold crfK; positivity

lemma crf_h1 {C : ℝ} (hC : 0 ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (C ^ 2) * ((∫⁻ p, crfW1 p) * ((∫⁻ w, crfW2 w) *
      (ENNReal.ofReal t * crfKap))) ≤ ENNReal.ofReal (crfK C * t) := by
  have hM1 := crf_toReal_ofReal_eq (ne_top_of_lt crfW1_lint)
  have hM2 := crf_toReal_ofReal_eq (ne_top_of_lt crfW2_lint)
  have hκ := crf_toReal_ofReal_eq crfKap_ne_top
  set M1 := (∫⁻ p, crfW1 p).toReal
  set M2 := (∫⁻ w, crfW2 w).toReal
  set kr := crfKap.toReal
  have hM1n : 0 ≤ M1 := ENNReal.toReal_nonneg
  have hM2n : 0 ≤ M2 := ENNReal.toReal_nonneg
  have hkn : 0 ≤ kr := ENNReal.toReal_nonneg
  rw [← hM1, ← hM2, ← hκ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have key : C ^ 2 * (M1 * (M2 * (t * kr))) = crfK C * t - C ^ 2 * M1 * kr ^ 2 * t := by
    unfold crfK; ring
  have h0 : 0 ≤ C ^ 2 * M1 * kr ^ 2 * t := by positivity
  linarith

lemma crf_h3 {C : ℝ} (hC : 0 ≤ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal (C ^ 2) * ((∫⁻ p, crfW1 p) * ((ENNReal.ofReal s * crfKap) *
      (ENNReal.ofReal t * crfKap))) ≤ ENNReal.ofReal (crfK C * (s * t)) := by
  have hM1 := crf_toReal_ofReal_eq (ne_top_of_lt crfW1_lint)
  have hκ := crf_toReal_ofReal_eq crfKap_ne_top
  set M1 := (∫⁻ p, crfW1 p).toReal
  set M2 := (∫⁻ w, crfW2 w).toReal
  set kr := crfKap.toReal
  have hM1n : 0 ≤ M1 := ENNReal.toReal_nonneg
  have hM2n : 0 ≤ M2 := ENNReal.toReal_nonneg
  have hkn : 0 ≤ kr := ENNReal.toReal_nonneg
  rw [← hM1, ← hκ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have key : C ^ 2 * (M1 * (s * kr * (t * kr))) = crfK C * (s * t) - C ^ 2 * M1 * M2 * kr * (s * t) := by
    unfold crfK; ring
  have h0 : 0 ≤ C ^ 2 * M1 * M2 * kr * (s * t) := by positivity
  linarith

/-- The real-constant form of the free-side bound for the layer-cake hypothesis. -/
theorem crf_hP {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ softTimeInterval T0, ∀ a b : ℝ, 0 < a → 0 < b →
      crfP f r {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧ ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ≤
        ENNReal.ofReal (K * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / 1 ^ 3)) := by
  obtain ⟨C, hC0, hmaj⟩ := crf_majorant hb
  refine ⟨crfK C, crfK_nonneg C hC0, fun r hr a b ha hb' => ?_⟩
  have hpos : ∀ z : Phase, 0 ≤ f r z := fun z => (crf_pos hb hr z).le
  have hm := hmaj r hr
  have b1 := (crf_P_R1 hC0 hpos hm ha.le).trans (crf_h1 hC0 (by positivity : (0:ℝ) ≤ a ^ 3))
  have b2 := (crf_P_R2 hC0 hpos hm hb'.le).trans (crf_h1 hC0 (by positivity : (0:ℝ) ≤ b ^ 3))
  have b3 := (crf_P_R12 hC0 hpos hm ha.le hb'.le).trans
    (crf_h3 hC0 (by positivity : (0:ℝ) ≤ a ^ 3) (by positivity : (0:ℝ) ≤ b ^ 3))
  simp only [div_one, one_pow]
  have sA : {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧ ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ⊆ {p : CrsVar | ‖p.2.2‖ ≤ a} :=
    fun ω h => h.1
  have sB : {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧ ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ⊆ crfS2 b :=
    fun ω h => h.2
  have sAB : {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧ ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} =
      {p : CrsVar | ‖p.2.2‖ ≤ a} ∩ crfS2 b := rfl
  rcases min_choice (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3) with h | h
  · rw [h]
    rcases min_choice (a ^ 3) (b ^ 3) with h' | h'
    · rw [h']; exact (measure_mono sA).trans b1
    · rw [h']; exact (measure_mono sB).trans b2
  · rw [h]; rw [sAB]; exact b3

end RieszChaos.ProofsB
