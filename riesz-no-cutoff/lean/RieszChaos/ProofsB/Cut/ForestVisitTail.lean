module

public import RieszChaos.ProofsB.Cut.ForestVisitPair
public import RieszChaos.ProofsB.Cut.TriOrdinaryTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_visit_block_le_four (r : ScalesRow) {N : ℕ} (i j k l : Fin N) (Z : Config N) :
    cut_twoVisitBlock r i j k l Z ≤ 4 := by
  unfold cut_twoVisitBlock
  calc
    _ ≤ ∑ _b : Bool, ∑ _c : Bool, (1:ℝ) := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      split
      · exact zero_le_one
      have h := cut_visit_pair_factor r i j k b Z
      have g := cut_visit_pair_factor r i j l c Z
      exact (mul_le_mul h.2 g.2 g.1 zero_le_one).trans_eq (one_mul 1)
    _ = _ := by norm_num

theorem cut_visit_tail (D : CutTrial) (hD : cut_is_score D) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, ∀ i j k l : Fin N,
    ∀ u ∈ Icc 0 (signH D.row N),
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal (|cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z)
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  obtain ⟨K,hK,hscore⟩ := hD.1.toBaseProfile.score_boundedLipschitz.bounded
  let E : ℝ := (D.row.a : ℝ) * D.α
  refine ⟨8*K,by positivity,?_⟩
  filter_upwards [cut_tri_ordinary_tail_probability D hD.1.toBaseProfile hD.2.1 hδ (E+P),
    eventually_ge_atTop (1:ℕ)] with N H hn
  intro s hs n i j k l u hu
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have htime : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,
    add_le_add hs.2 (hu.2.trans (signH_le_one D.hrow hn))⟩
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  have hbound (Z : Config N) :
      |cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z ≤ 8*K * (N:ℝ)^E := by
    have h := abs_predictionL_le D.hα D.row D.hrow D.hχ D.flow n s hn i j u hK
      (hscore (s+u) htime) Z
    have heq : cut_raw D n N s i j u Z = predictionL D.row D.χ D.flow n s i j u Z := by
      simp [cut_raw, cutPredictedSymbol, predictionL, hD.2.2 N, flowClamp_eq_of_mem htime]
    rw [heq]
    unfold signA lengthScale at h
    rw [← Real.rpow_mul hN.le, show -(D.row.a : ℝ) * -D.α = E by unfold E; ring] at h
    refine (mul_le_mul_of_nonneg_left (cut_visit_block_le_four D.row i j k l Z)
      (abs_nonneg _)).trans ?_
    linarith only [h]
  calc
    _ ≤ ∫⁻ _Z in Gᶜ, ENNReal.ofReal (8*K*(N:ℝ)^E) ∂μ :=
      lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hbound Z)
    _ ≤ ENNReal.ofReal (8*K*(N:ℝ)^E) * ENNReal.ofReal ((N:ℝ)^(-(E+P))) := by
      rw [setLIntegral_const]
      exact mul_le_mul' le_rfl (H s hs)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.rpow_add hN,
        show E + -(E + P) = -P by ring]

end RieszChaos.ProofsB
