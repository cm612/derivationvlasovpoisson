module

public import RieszChaos.ProofsB.Cut.ForestSymbolDiscard
public import RieszChaos.ProofsB.Cut.TriAssemble
public import RieszChaos.ProofsB.Cut.TrpSection

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- Pointwise Young inequalities for the three nonnegative triangle terms. -/
theorem cut_tri_integrand_le_squares (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k : Fin N)
    (u v : ℝ) (ℓ : Fin 3) (Z : Config N) :
    cut_tri_integrand D n N s i j k u v ℓ Z ≤
      (cut_raw D n N s i j u Z)^2 + (cut_raw D n N s i k v Z)^2 + 1 := by
  let X := fun Z => cut_raw D n N s i j u Z
  let Y := fun Z => cut_raw D n N s i k v Z
  have hS (a b : Fin N) : switchS D.row N (Z a) (Z b) ≤ 1 := by unfold switchS; split <;> norm_num
  have hmul : |X Z| * |Y Z| ≤ X Z^2 + Y Z^2 + 1 := by
    nlinarith only [sq_nonneg (|X Z| - |Y Z|), sq_abs (X Z), sq_abs (Y Z), sq_nonneg (Y Z), sq_nonneg (X Z)]
  fin_cases ℓ
  · exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS j k)).trans hmul
  · exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS i j)).trans hmul
  · have hNN : 0 ≤ switchS D.row N (Z i) (Z k) := by unfold switchS; split <;> norm_num
    have h₀ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg (X Z)) hNN) (hS j k)
    have h₁ := mul_le_of_le_one_right (abs_nonneg (X Z)) (hS i k)
    exact h₀.trans (h₁.trans (by
      nlinarith only [sq_nonneg (|X Z| - 1 / 2), sq_abs (X Z), sq_nonneg (Y Z)]))

/-- The quadratic envelope on a restricted measure is controlled by
its two second moments and its mass. -/
theorem cut_tri_tail_two_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y F : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hF : ∀ z, F z ≤ X z ^ 2 + Y z ^ 2 + 1) {K P : ℝ} (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hx : (∫⁻ z, ENNReal.ofReal (X z ^ 2) ∂μ) ≤ ENNReal.ofReal (K * P))
    (hy : (∫⁻ z, ENNReal.ofReal (Y z ^ 2) ∂μ) ≤ ENNReal.ofReal (K * P))
    (hm : μ univ ≤ ENNReal.ofReal P) :
    (∫⁻ z, ENNReal.ofReal (F z) ∂μ) ≤ ENNReal.ofReal ((2*K+1) * P) := by
  have hXm : Measurable (fun z => ENNReal.ofReal (X z ^ 2)) := (hX.pow_const 2).ennreal_ofReal
  have hYm : Measurable (fun z => ENNReal.ofReal (Y z ^ 2)) := (hY.pow_const 2).ennreal_ofReal
  have hXY : Measurable (fun z => ENNReal.ofReal (X z ^ 2) + ENNReal.ofReal (Y z ^ 2)) :=
    hXm.add hYm
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (X z^2) + ENNReal.ofReal (Y z^2) + 1 ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (F z) ≤ _
      calc
        _ ≤ ENNReal.ofReal (X z^2 + Y z^2 + 1) := ENNReal.ofReal_le_ofReal (hF z)
        _ = _ := by
          rw [ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one,
            ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (K*P) + ENNReal.ofReal (K*P) + ENNReal.ofReal P := by
      rw [lintegral_add_left hXY, lintegral_add_left hXm, lintegral_const, one_mul]
      exact add_le_add (add_le_add hx hy) hm
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hK hP) (mul_nonneg hK hP),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hK hP) (mul_nonneg hK hP)) hP]
      congr 1
      ring

set_option maxHeartbeats 700000 in
/-- The fixed-offset discard bound for polynomial symbols, conditional
only on the hypotheses of the one-particle and second-moment estimates. -/
theorem cut_tri_polynomial_tail (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (heq : ∀ N, D.a N = a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ u ∈ Icc 0 (signH D.row N), ∀ v ∈ Icc 0 (signH D.row N), ∀ ℓ : Fin 3,
      (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
        ENNReal.ofReal (cut_tri_integrand D n N s i j k u v ℓ Z) ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C * (cut_tri_scale D.row N * cut_tri_factor D.row N ℓ)) := by
  let E := max (2 * (D.row.Rstar : ℝ) * (1 + (D.row.d : ℝ)))
    ((D.row.Rstar : ℝ) * (1 + (D.row.d : ℝ)) + (D.row.m : ℝ) + 2 * (D.row.b : ℝ))
  let P := 4 * (D.row.h : ℝ) + E
  obtain ⟨C,hC,hsecond⟩ := cut_forest_symbol_second_tail D hf hF ha heq hδ P
  refine ⟨2*C+1, by positivity, ?_⟩
  filter_upwards [hsecond, cut_tri_ordinary_tail_probability D hf hF hδ P,
    eventually_ge_atTop (1 : ℕ)] with N hsecond hprob hN
  intro s hs n hn i j k hij hk u hu v hv ℓ
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  let X := fun Z => cut_raw D n N s i j u Z
  let Y := fun Z => cut_raw D n N s i k v Z
  have hik := (mem_predictionIndexSet.mp hk).1.symm
  have hsa : ContinuousOn (Function.uncurry (D.a N))
      (profileTimeInterval D.T ×ˢ (univ : Set Phase)) := by rw [heq N]; exact ha.continuous
  have hma := (cut_triple_symbol_clamp_continuous D N hsa).measurable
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
