module

public import RieszChaos.ProofsB.Cut.TriScoreEnvelope
public import RieszChaos.ProofsB.Cut.TriMarked
public import RieszChaos.ProofsB.Cut.RepTailLaw
public import RieszChaos.ProofsB.S3.GoodRowUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- Both discarded ordinary events have superpolynomial mass. -/
theorem cut_tri_ordinary_tail_probability (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      (productLaw (D.F N) s N) (cut_tri_good_marks D s N δ)ᶜ ≤
        ENNReal.ofReal ((N : ℝ)^(-P)) := by
  have hg := prediction_good_probability_row_uniform D.hα D.hrow D.hd hf D.frame D.hχ (P+1)
  have ht := cut_repeat_mark_tail_eventually hf D.frame hδ (P+1)
  filter_upwards [hg, ht, eventually_ge_atTop (2 : ℕ)] with N hg ht hN
  intro s hs
  rw [hF N]
  let μ := productLaw D.g s N
  let E := {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
  let F := {Z : Config N | ∃ i : Fin N, (N : ℝ)^δ ≤ japaneseBracket (Z i)}
  have hE : (cut_tri_good_marks D s N δ)ᶜ = E ∪ F := by
    ext Z
    simp [cut_tri_good_marks, cut_chart_good, E, F]
  rw [hE]
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  letI : IsProbabilityMeasure (vlasovMeasure D.g s) := hf.isProbabilityMeasure_vlasovMeasure D.frame hs'
  have : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hfinite : μ (E ∪ F) ≠ ⊤ := measure_ne_top _ _
  change μ (E ∪ F) ≤ _
  rw [← ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hpow := Real.rpow_pos_of_pos hN0 (-(P+1))
  calc
    _ ≤ μ.real E + μ.real F := measureReal_union_le _ _
    _ ≤ (N : ℝ)^(-(P+1)) + (N : ℝ)^(-(P+1)) := add_le_add (hg s hs) (ht s hs)
    _ ≤ (N : ℝ) * (N : ℝ)^(-(P+1)) := by
      linarith [mul_le_mul_of_nonneg_right hN2 hpow.le]
    _ = _ := by rw [show (N : ℝ) * (N : ℝ)^(-(P+1)) =
      (N : ℝ)^(1:ℝ) * (N : ℝ)^(-(P+1)) by rw [Real.rpow_one], ← Real.rpow_add hN0]; congr 1; ring

/-- Discard the complement for all three ordinary-score triangle rows. -/
theorem cut_tri_ordinary_tail (D : CutTrial) (hD : cut_is_score D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ n, ∀ u ∈ Icc 0 (signH D.row N), ∀ v ∈ Icc 0 (signH D.row N),
      ∀ (i j k : Fin N) (a : Fin 3),
      (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
        ENNReal.ofReal (cut_tri_integrand D n N s i j k u v a Z) ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C * (cut_tri_scale D.row N * cut_tri_factor D.row N a)) := by
  obtain ⟨C,hC,hcap⟩ := cut_tri_score_envelope D hD
  let e := 2 * (D.row.a : ℝ) * D.α
  let P := max (2 * (D.row.Rstar : ℝ) * (1 + (D.row.d : ℝ)))
    ((D.row.Rstar : ℝ) * (1 + (D.row.d : ℝ)) + (D.row.m : ℝ) + 2 * (D.row.b : ℝ))
  have hprob := cut_tri_ordinary_tail_probability D hD.1.toBaseProfile hD.2.1 hδ
    (e + 4 * (D.row.h : ℝ) + P)
  refine ⟨C,hC,?_⟩
  filter_upwards [hprob, eventually_ge_atTop (1 : ℕ)] with N hprob hN
  intro s hs n u hu v hv i j k a
  exact cut_tri_tail_budget _ _ D.row hN a hC (hcap n N hN s hs u hu v hv i j k a) (hprob s hs)

end RieszChaos.ProofsB
