module

public import RieszChaos.ProofsB.Cut.TriOrdinaryTail
public import RieszChaos.ProofsB.Cut.ForestSymbolDiscard
public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_forest_second_tail (D : CutTrial) (h : cut_forest_ordinary D) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal ((cut_raw D n N s i j u Z)^2) ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  rcases h with hD|⟨hF,hf,a,ha,he⟩
  case inr => exact cut_forest_symbol_second_tail D hf hF ha he hδ P
  obtain ⟨K,hK,hscore⟩ := hD.1.toBaseProfile.score_boundedLipschitz.bounded
  let E : ℝ := (D.row.a : ℝ) * D.α
  refine ⟨(2*K)^2,by positivity,?_⟩
  filter_upwards [cut_tri_ordinary_tail_probability D hD.1.toBaseProfile hD.2.1 hδ (2*E+P),
    eventually_ge_atTop (1:ℕ)] with N H hn
  intro s hs n _ i j _ u hu
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have htime : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,
    add_le_add hs.2 (hu.2.trans (signH_le_one D.hrow hn))⟩
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  have hbound (Z : Config N) :
      (cut_raw D n N s i j u Z)^2 ≤ (2*K)^2 * (N:ℝ)^(2*E) := by
    have h := abs_predictionL_le D.hα D.row D.hrow D.hχ D.flow n s hn i j u hK
      (hscore (s+u) htime) Z
    have heq : cut_raw D n N s i j u Z = predictionL D.row D.χ D.flow n s i j u Z := by
      simp [cut_raw, cutPredictedSymbol, predictionL, hD.2.2 N, flowClamp_eq_of_mem htime]
    rw [heq]
    unfold signA lengthScale at h
    rw [← Real.rpow_mul hN.le, show -(D.row.a : ℝ) * -D.α = E by unfold E; ring] at h
    rw [mul_comm (2:ℝ) E, Real.rpow_mul hN.le, Real.rpow_two, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h]) _
  calc
    _ ≤ ∫⁻ _Z in Gᶜ, ENNReal.ofReal ((2*K)^2*(N:ℝ)^(2*E)) ∂μ :=
      lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hbound Z)
    _ ≤ ENNReal.ofReal ((2*K)^2*(N:ℝ)^(2*E)) * ENNReal.ofReal ((N:ℝ)^(-(2*E+P))) := by
      rw [setLIntegral_const]
      exact mul_le_mul' le_rfl (H s hs)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.rpow_add hN,
        show 2*E + -(2*E + P) = -P by ring]

end RieszChaos.ProofsB
