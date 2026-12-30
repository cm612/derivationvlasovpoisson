module

public import RieszChaos.ProofsB.Cut.SourcePair
public import RieszChaos.ProofsB.Cut.SourceScale
public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The source powers leave room for a small loss in mark estimates. -/
theorem cut_source_scale_slack (row : ScalesRow) (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    let d := (row.d : ℝ)
    (N : ℝ) ^ ((1 : ℝ) / 200) * ((N : ℝ) * signRstar row N ^ (1 + d)) ≤
        (N : ℝ) ^ ((49 : ℝ) / 100) ∧
    (N : ℝ) ^ ((1 : ℝ) / 200) * signA row N ^ (-1 / 2 + d) ≤
        (N : ℝ) ^ ((49 : ℝ) / 100) := by
  intro d
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  change (N : ℝ)^((1 : ℝ) / 200) *
    ((N : ℝ) * ((N : ℝ) ^ (-(row.Rstar : ℝ))) ^ (1 + d)) ≤ _ ∧
    (N : ℝ)^((1 : ℝ) / 200) * ((N : ℝ) ^ (-(row.a : ℝ))) ^ (-1 / 2 + d) ≤ _
  constructor
  · rw [← Real.rpow_mul hp.le, mul_comm (N : ℝ), ← Real.rpow_add_one hp.ne', ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold d
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold d
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

theorem cut_source_kernel_symm (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase) :
    cut_Q D N s z w = cut_Q D N s w z := by
  unfold cut_Q
  rw [norm_sub_rev (velocity z) (velocity w),
    show D.a N s z - D.a N s w = -(D.a N s w - D.a N s z) by abel]
  congr 1
  unfold predictionForce
  rw [norm_sub_rev (position z) (position w),
    show position z - position w = -(position w - position z) by abel,
    rieszKernel_neg, smul_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- The canonical second moment and the source projection estimates
under the single-time law. -/
def cut_source_inputs : Prop := ∀ D : CutTrial, ∃ C : ℝ, 0 ≤ C ∧
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    let μ := vlasovMeasure (D.F N) s
    let K := cut_Q D N s
    let J := fun x => ∫ y, K x y ∂μ
    let m := ∫ x, J x ∂μ
    let q := separatelyCentredKernel μ K
    let d := (D.row.d : ℝ)
    let C₁ := C * (N : ℝ) ^ ((1 : ℝ) / 200)
    Measurable (Function.uncurry q) ∧
    Integrable (fun p : Phase × Phase => q p.1 p.2 ^ 2) (μ.prod μ) ∧
    (∀ w, ∫ z, q z w ∂μ = 0) ∧ (∀ z, ∫ w, q z w ∂μ = 0) ∧
    (∫ p : Phase × Phase, q p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤
      (C₁ * signA D.row N ^ (-1/2+d)) ^ 2 ∧
    MemLp (fun x => J x - m) 2 μ ∧
    eLpNorm (fun x => J x - m) 2 μ ≤ ENNReal.ofReal (C₁ * signRstar D.row N ^ (1+d)) ∧
    |m| ≤ C₁ * signRstar D.row N ^ (1+d)

theorem cut_source_of_inputs (hinput : cut_source_inputs) : cut_E8source := by
  intro D
  obtain ⟨C,hC,H⟩ := hinput D
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs Q
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let C₁ := C * (N : ℝ) ^ ((1 : ℝ) / 200)
  let A := C₁ * signA D.row N ^ (-1/2+(D.row.d:ℝ))
  let B := C₁ * signRstar D.row N ^ (1+(D.row.d:ℝ))
  have hA : 0 ≤ A := by
    unfold A C₁
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (lengthScale_pos _ hN).le _)
  have hB : 0 ≤ B := by
    unfold B C₁
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (lengthScale_pos _ hN).le _)
  obtain ⟨hq,hqi,hqL,hqR,hq2,hJ,hJn,hm⟩ := H s hs
  obtain ⟨hn,hb⟩ := cut_source_pair_L2 (N := N) (μ := μ) (cut_source_kernel_symm D N s)
    hN hA hB hq hqi hqL hqR hq2 ⟨hJ,hJn,hm⟩
  rw [productLaw_eq_pi]
  refine ⟨hn, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have ⟨hR,ha⟩ := cut_source_scale_slack D.row D.hrow hN
  have hAA : A ≤ C * (N : ℝ) ^ ((49 : ℝ) / 100) := by
    dsimp [A,C₁]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha hC
  have hBB : (N : ℝ) * B ≤ C * (N : ℝ) ^ ((49 : ℝ) / 100) := calc
    _ = C * ((N : ℝ) ^ ((1 : ℝ) / 200) *
      ((N : ℝ) * signRstar D.row N ^ (1+(D.row.d:ℝ)))) := by dsimp [B,C₁]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR hC
  linarith only [hAA,hBB]

end RieszChaos.ProofsB
