module
public import RieszChaos.ProofsB.Cut.TriPolynomialTail
public import RieszChaos.ProofsB.Cut.PathTail

public import RieszChaos.ProofsB.Cut.ForestSymbolDiscard
public import RieszChaos.ProofsB.Cut.TriAssemble
public import RieszChaos.ProofsB.Cut.TrpSection

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_tri_polynomial_tail (D : CutTrial) (hamp0 : cut_path_amplitude_at D) (htail : cut_path_tail_at D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ u ∈ Icc 0 (signH D.row N), ∀ v ∈ Icc 0 (signH D.row N), ∀ ℓ : Fin 3,
      (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
        ENNReal.ofReal (cut_tri_integrand D n N s i j k u v ℓ Z) ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C * (cut_tri_scale D.row N * cut_tri_factor D.row N ℓ)) := by
  let E := max (2 * (D.row.Rstar : ℝ) * (1 + (D.row.d : ℝ)))
    ((D.row.Rstar : ℝ) * (1 + (D.row.d : ℝ)) + (D.row.m : ℝ) + 2 * (D.row.b : ℝ))
  let P := 4 * (D.row.h : ℝ) + E
  obtain ⟨C,hC,hsecond⟩ := cut_path_second_tail D hamp0 htail hδ P
  refine ⟨2*C+1, by positivity, ?_⟩
  filter_upwards [hsecond, htail hδ P,
    eventually_ge_atTop (1 : ℕ)] with N hsecond hprob hN
  intro s hs n hn i j k hij hk u hu v hv ℓ
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  let X := fun Z => cut_raw D n N s i j u Z
  let Y := fun Z => cut_raw D n N s i k v Z
  have hik := (mem_predictionIndexSet.mp hk).1.symm
  have hma := (cut_triple_symbol_continuous D N hN).measurable
  let xu : Config N → Config N × ℝ := fun Z => (Z,u)
  let xv : Config N → Config N × ℝ := fun Z => (Z,v)
  have hxu : Measurable xu := measurable_id.prodMk measurable_const
  have hxv : Measurable xv := measurable_id.prodMk measurable_const
  have hX : Measurable X := by
    change Measurable ((fun p : Config N × ℝ => cut_raw D n N s i j p.2 p.1) ∘ xu)
    exact (cut_triple_raw_measurable D n N s hN hma i j).comp hxu
  have hY : Measurable Y := by
    change Measurable ((fun p : Config N × ℝ => cut_raw D n N s i k p.2 p.1) ∘ xv)
    exact (cut_triple_raw_measurable D n N s hN hma i k).comp hxv
  have hN₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ (N : ℝ)^(-P) := Real.rpow_nonneg hN₀ _
  have hM : (μ.restrict Gᶜ) univ ≤ ENNReal.ofReal ((N : ℝ)^(-P)) := by
    rw [Measure.restrict_apply_univ]
    exact hprob s hs
  have hx : (∫⁻ Z in Gᶜ, ENNReal.ofReal (X Z^2) ∂μ) ≤ ENNReal.ofReal (C*(N : ℝ)^(-P)) :=
    hsecond s hs n hn i j hij u hu
  have hy : (∫⁻ Z in Gᶜ, ENNReal.ofReal (Y Z^2) ∂μ) ≤ ENNReal.ofReal (C*(N : ℝ)^(-P)) :=
    hsecond s hs n hn i k hik v hv
  have ht := cut_tri_tail_two_moments (μ.restrict Gᶜ) X Y
    (fun Z => cut_tri_integrand D n N s i j k u v ℓ Z) hX hY
    (cut_tri_integrand_le_squares D n N s i j k u v ℓ) hC hp hx hy hM
  have hpow : (N : ℝ)^(-P) ≤ cut_tri_scale D.row N * cut_tri_factor D.row N ℓ := by
    have he : -P = -4 * (D.row.h : ℝ) - E := by dsimp [P]; ring
    rw [he]
    exact cut_tri_factor_power D.row hN ℓ
  exact ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (by positivity)))

end RieszChaos.ProofsB
