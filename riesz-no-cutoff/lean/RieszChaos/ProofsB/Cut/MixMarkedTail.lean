module

public import RieszChaos.ProofsB.Cut.MixTail
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- The two discarded mixture events have superpolynomial mass. -/
theorem cut_mix_marked_tail_probability (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hgood : ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
          (N:ℝ)^(-A)) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      (productLaw (D.F N) s N) (cut_tri_good_marks D s N δ)ᶜ ≤
        ENNReal.ofReal ((N : ℝ)^(-P)) := by
  let Q := max 1 (P+1)
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_left _ _)
  have hg := hgood Q hQ
  have ht := cut_mix_mark_tail D hm hδ Q
  filter_upwards [hg, ht, eventually_ge_atTop (2 : ℕ)] with N hg ht hN
  intro s hs
  let μ := productLaw (D.F N) s N
  let E := {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
  let F := {Z : Config N | ∃ i : Fin N, (N : ℝ)^δ ≤ japaneseBracket (Z i)}
  have hE : (cut_tri_good_marks D s N δ)ᶜ = E ∪ F := by
    ext Z
    simp [cut_tri_good_marks, cut_chart_good, E, F]
  rw [hE]
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  letI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N (by omega) s hs'
  have : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hfinite : μ (E ∪ F) ≠ ⊤ := measure_ne_top _ _
  change μ (E ∪ F) ≤ _
  rw [← ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hle : (N:ℝ)^(-Q) ≤ (N:ℝ)^(-(P+1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_right _ _))
  have hpow := Real.rpow_pos_of_pos hN0 (-(P+1))
  calc
    _ ≤ μ.real E + μ.real F := measureReal_union_le _ _
    _ ≤ (N : ℝ)^(-(P+1)) + (N : ℝ)^(-(P+1)) := add_le_add ((hg s hs).trans hle) ((ht s hs).trans hle)
    _ ≤ (N : ℝ) * (N : ℝ)^(-(P+1)) := by
      linarith [mul_le_mul_of_nonneg_right hN2 hpow.le]
    _ = _ := by rw [show (N : ℝ) * (N : ℝ)^(-(P+1)) =
      (N : ℝ)^(1:ℝ) * (N : ℝ)^(-(P+1)) by rw [Real.rpow_one], ← Real.rpow_add hN0]; congr 1; ring

end RieszChaos.ProofsB
