module

public import RieszChaos.ProofsB.S11.Weighted.Weighted

/-!
# S11 force-weighted estimate: constants and shell decomposition
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

/-- Constant in the shifted dyadic cutoff cube sum. -/
noncomputable def shiftCutConst (β : ℝ) : ℝ :=
  8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7)

/-- Constant in the shifted dyadic tail sum. -/
noncomputable def shiftTailConst (d β : ℝ) : ℝ :=
  (2 : ℝ) ^ β *
    ((1 - (2 : ℝ) ^ ((1 + d) - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)

/-- The dyadic shell decomposition of `‖K(x)‖` at scale `R = 1`. -/
lemma eventually_signH_lt_half (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, signH row N < 1 / 2 := by
  have hhpos : 0 < (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(row.h : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hhpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcomp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
  simpa [signH, lengthScale] using hN

lemma shiftCutConst_nonneg {β : ℝ} (hβ0 : 0 < β) (hβ3 : β < 3) :
    0 ≤ shiftCutConst β := by
  unfold shiftCutConst
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ (3 - β) := one_sub_half_rpow_pos (by linarith)
  have hbase : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  positivity

lemma shiftTailConst_nonneg {d β : ℝ} (hd : -1 < d) (htail : 1 + d < β) :
    0 ≤ shiftTailConst d β := by
  unfold shiftTailConst
  have hbase : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_lt : (2 : ℝ) ^ ((1 + d) - β) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith
  have hden2 : 0 < 1 - (2 : ℝ) ^ ((1 + d) - β) := by linarith
  have hden3 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + d) := one_sub_half_rpow_pos (by linarith)
  positivity

lemma one_le_rpow_target {a u d : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hsum1 : a + u < 1) (hd1 : d < 1 / 2) :
    1 ≤ (a + u) ^ (-1 + d) := by
  have hsumpos : 0 < a + u := by linarith
  have hle : a + u ≤ 1 := le_of_lt hsum1
  have hexp : -1 + d ≤ 0 := by linarith
  have h := Real.rpow_le_rpow_of_nonpos hsumpos hle hexp
  simpa [Real.one_rpow] using h

lemma rpow_half_le {N : ℕ} {η : ℝ} (hN : 1 ≤ N) (hη : 0 < η) :
    (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma kernel_shell_pointwise_one {α d : ℝ} (hα0 : 0 < α) (hαβ : α ≤ 2 - d)
    (hd1 : d < 1 / 2) (x : Pos) :
    ENNReal.ofReal ‖rieszKernel α x‖ ≤
      ENNReal.ofReal (1 : ℝ) + ∑' q : ℕ,
        Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
          (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - d)))) x := by
  have hβ : 0 < 2 - d := by linarith
  have h := shl_shell_pointwise (α := α) (β := 2 - d) (R := 1)
    hα0 hαβ hβ zero_lt_one le_rfl x
  simpa using h

/-- Pointwise multiplication by the good-event indicator restricts the
spatial ball indicator to the good event. -/
lemma ofReal_fiberGoodSingle_mul_ball_indicator
    {l α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {ζ : Pos} {c : ℝ} (z : Phase) :
    ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ({z' : Phase | ‖position z' - ζ‖ ≤ c}).indicator (fun _ => (1 : ℝ≥0∞)) z =
      ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z) *
        (({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | ‖position z' - ζ‖ ≤ c}).indicator
            (fun _ => (1 : ℝ≥0∞)) z) := by
  by_cases hG : fiberGood α T f χ row flow n s N i j Z z
  · by_cases hB : ‖position z - ζ‖ ≤ c
    · have hmem1 : z ∈ {z' : Phase | ‖position z' - ζ‖ ≤ c} := hB
      have hmem2 : z ∈ ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | ‖position z' - ζ‖ ≤ c}) := ⟨hG, hB⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
    · have hnot1 : z ∉ {z' : Phase | ‖position z' - ζ‖ ≤ c} := hB
      have hnot2 : z ∉ ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | ‖position z' - ζ‖ ≤ c}) := fun h => hB h.2
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  · have hz0 : fiberGoodSingle l α χ row flow n s N i j u Z z = 0 :=
      fiberGoodSingle_eq_zero_of_not_mem hG
    simp [hz0]

end RieszChaos.ProofsB.S11
