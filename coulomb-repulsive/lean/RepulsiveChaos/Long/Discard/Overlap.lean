module
public import RepulsiveChaos.Long.Discard.RangeIncidence

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- Overlap of all extended cells of a fixed height. -/
theorem discard_cell_overlap (j : ℤ) (u : ℝ) :
    (∑' c : ℤ, if u ∈ longCellExtended (heightUnit j) c then (1:ℝ≥0∞) else 0) ≤ 76802 := by
  let cs := Finset.Icc (⌊u/cellLength (heightUnit j)⌋-38401) (⌊u/cellLength (heightUnit j)⌋+38400)
  rw [tsum_eq_sum (s := cs)]
  swap
  · intro c hc
    exact if_neg (fun h => hc (Finset.mem_Icc.mpr (cell_window j u c h)))
  calc
    _ ≤ ∑ c ∈ cs, (1:ℝ≥0∞) := Finset.sum_le_sum (fun c hc => by split_ifs <;> simp)
    _ = cs.card := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by
      have hcard : cs.card = 76802 := by unfold cs; rw [Int.card_Icc]; omega
      rw [hcard]; norm_num

/-- One-scale integrated overlap for arbitrary selected cells contained in the prefix. -/
theorem discard_lintegral_overlap_scale (H s : ℝ) (j : ℤ) (Q : ℤ → Prop)
    (hQ : ∀ c, Q c → longCellExtended (heightUnit j) c ⊆ Icc 0 (H*s))
    (F : ℝ → ℝ≥0∞) (hF : AEMeasurable F (volume.restrict (Icc 0 (H*s)))) :
    (∑' c : ℤ, if Q c then ∫⁻ u in longCellExtended (heightUnit j) c,F u else 0) ≤
      76802 * ∫⁻ u in Icc 0 (H*s),F u := by
  let f (c : ℤ) (u : ℝ) : ℝ≥0∞ :=
    if Q c then (longCellExtended (heightUnit j) c).indicator F u else 0
  have hf (c : ℤ) : AEMeasurable (f c) (volume.restrict (Icc 0 (H*s))) := by
    by_cases h : Q c
    · simp only [f,h,if_true]
      exact hF.indicator measurableSet_Icc
    · simp only [f,h,if_false]
      exact aemeasurable_const
  have heq (c : ℤ) : (if Q c then ∫⁻ u in longCellExtended (heightUnit j) c,F u else 0) =
      ∫⁻ u in Icc 0 (H*s), f c u := by
    by_cases h : Q c
    · simp only [f,h,if_true]
      have hE : MeasurableSet (longCellExtended (heightUnit j) c) := measurableSet_Icc
      rw [lintegral_indicator hE,Measure.restrict_restrict hE,
        inter_eq_left.mpr (hQ c h)]
    · simp [f,h]
  simp_rw [heq]
  rw [← lintegral_tsum hf,← lintegral_const_mul' _ _ (by norm_num : (76802:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono
  intro u
  calc
    _ ≤ ∑' c : ℤ, (if u ∈ longCellExtended (heightUnit j) c then (1:ℝ≥0∞) else 0) * F u := by
      apply ENNReal.tsum_le_tsum
      intro c
      by_cases h : Q c <;> by_cases hu : u ∈ longCellExtended (heightUnit j) c <;>
        simp [f,h,hu,Set.indicator_of_mem,Set.indicator_of_notMem]
    _ = _ * F u := by rw [ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul_of_nonneg_right (discard_cell_overlap j u) bot_le

/-- DB5/DB7 common summation: scales and extended cells are charged separately. -/
theorem discard_lintegral_overlap (H s J0 : ℝ) (hJ0 : 0 ≤ J0) (Q : ℤ × ℤ → Prop)
    (hQ : ∀ x, Q x → prefixCell H s J0 x ∧ longCellExtended (heightUnit x.1) x.2 ⊆ Icc 0 (H*s))
    (F : ℝ → ℝ≥0∞) (hF : AEMeasurable F (volume.restrict (Icc 0 (H*s)))) :
    (∑' x : ℤ × ℤ, if Q x then ∫⁻ u in longCellExtended (heightUnit x.1) x.2,F u else 0) ≤
      ENNReal.ofReal (76802*(J0+1)) * ∫⁻ u in Icc 0 (H*s),F u := by
  rw [ENNReal.tsum_prod']
  let js := Finset.Icc (1:ℤ) ⌊J0⌋
  rw [tsum_eq_sum (s := js)]
  swap
  · intro j hj
    apply ENNReal.tsum_eq_zero.mpr
    intro c
    apply if_neg
    intro h
    apply hj
    exact Finset.mem_Icc.mpr ⟨(hQ (j,c) h).1.1,Int.le_floor.mpr (hQ (j,c) h).1.2.1⟩
  have hc : (js.card:ℝ) ≤ J0+1 := by
    unfold js
    rw [Int.card_Icc]
    have hf := Int.floor_le J0
    have hf0 : 0 ≤ ⌊J0⌋ := Int.floor_nonneg.mpr hJ0
    rw [show ⌊J0⌋ + 1 - 1 = ⌊J0⌋ by omega,← Int.cast_natCast,Int.toNat_of_nonneg hf0]
    linarith
  calc
    _ ≤ ∑ j ∈ js, (76802:ℝ≥0∞) * ∫⁻ u in Icc 0 (H*s),F u :=
      Finset.sum_le_sum (fun j _ => discard_lintegral_overlap_scale H s j (fun c => Q (j,c))
        (fun c h => (hQ (j,c) h).2) F hF)
    _ = (js.card * 76802:ℝ≥0∞) * ∫⁻ u in Icc 0 (H*s),F u := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end RepulsiveChaos
