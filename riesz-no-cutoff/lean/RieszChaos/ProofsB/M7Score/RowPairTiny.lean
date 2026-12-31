module

public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.M7Score.RowBoundedTerm
public import RieszChaos.ProofsB.S11.Fields.TinyBounds
public import RieszChaos.ProofsB.S11.Fields.TinyDelta

/-!
# One-row uniform tiny-term bound

A short proof of the one-row version of `m2_pair_tiny_bound`, using the
bounded-multiplier domination `tinyTermGen_nonneg_le` and the uniform
`L¹` bound `m2_predictionDelta_L1_uniform`.  This replaces the closed
`goodInd`-based estimate without changing its production copy.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m2_integral_le_of_pointwise_le'
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ :=
  m2_integral_le_of_pointwise_le hfg hg0 hg

lemma m2_intervalIntegral_le_of_pointwise_le'
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ u ∈ Set.Icc a b, f u ≤ g u) (hg0 : ∀ u ∈ Set.Icc a b, 0 ≤ g u)
    (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u :=
  m2_intervalIntegral_le_of_pointwise_le hab hfg hg0 hg

/-- One-row analogue of `m2_pair_tiny_bound`. -/
lemma pair_tiny_bound_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (hN : 1 ≤ N) (i j : Fin N) (CΔ : ℝ) (hCΔ0 : 0 ≤ CΔ)
    (hΔ : ∀ k : Fin N,
      Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
          (productLaw f s N) ∧
        (∫ Z : Config N, ‖predictionDelta α f s N Z k‖
            ∂(productLaw f s N)) ≤ CΔ) :
    (∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
        ∂(productLaw f s N)) ≤
      signH row N *
        ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) *
          (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
  classical
  let μ := productLaw f s N
  let H : ℝ := signH row N
  have hHpos : 0 < H := signH_pos'' row hN
  have hHnn : 0 ≤ H := hHpos.le
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let Mmax : ℝ := H * c1 + c2
  have hMmax0 : 0 ≤ Mmax := add_nonneg (mul_nonneg hHnn hc10) hc20
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1000 : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg hNpos.le _
  let A : Config N → ℝ := fun Z =>
    (N : ℝ) ^ (-100 : ℝ) *
      (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)
  have hA0 : ∀ Z, 0 ≤ A Z := by
    intro Z
    exact mul_nonneg hN1000 (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hAint : Integrable A μ :=
    ((hΔ i).1.add (hΔ j).1).const_mul ((N : ℝ) ^ (-100 : ℝ))
  have hAsum : (∫ Z : Config N, A Z ∂μ) ≤
      (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := by
    dsimp only [A]
    rw [integral_const_mul, integral_add (hΔ i).1 (hΔ j).1]
    have hsum_le : (∫ Z : Config N, ‖predictionDelta α f s N Z i‖ ∂μ) +
        (∫ Z : Config N, ‖predictionDelta α f s N Z j‖ ∂μ) ≤ 2 * CΔ := by
      have hi := (hΔ i).2
      have hj := (hΔ j).2
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le hN1000
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) H, ∀ Z : Config N,
      goodTinyTermRow α T f χ row flow n s N i j u Z ≤ Mmax * A Z := by
    intro u hu Z
    have h := tinyTermGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hrow hN i j (θ := goodIndRow α T f χ row flow s N)
      (fun Z' => (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (s := s) (N := N) Z').1)
      (fun Z' => (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (s := s) (N := N) Z').2) hA0 hu Z
    have heq : goodTinyTermRow α T f χ row flow n s N i j u Z =
        tinyTermGen α T f χ row flow n s N i j u
          (goodIndRow α T f χ row flow s N) A Z := rfl
    rw [heq]
    simpa [Mmax, c1, c2] using h.2
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) H,
      (∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z ∂μ) ≤
        Mmax * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
    intro u hu
    have hgint : Integrable (fun Z : Config N => Mmax * A Z) μ :=
      hAint.const_mul Mmax
    have hle := m2_integral_le_of_pointwise_le'
      (f := fun Z : Config N => goodTinyTermRow α T f χ row flow n s N i j u Z)
      (g := fun Z : Config N => Mmax * A Z)
      (hpoint u hu) (fun Z => mul_nonneg hMmax0 (hA0 Z)) hgint
    calc (∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z ∂μ)
        ≤ ∫ Z : Config N, Mmax * A Z ∂μ := hle
      _ = Mmax * ∫ Z : Config N, A Z ∂μ := integral_const_mul _ _
      _ ≤ Mmax * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) :=
          mul_le_mul_of_nonneg_left hAsum hMmax0
  have hconst0 : 0 ≤ Mmax * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
    have : 0 ≤ 2 * CΔ := by linarith
    positivity
  have houter := m2_intervalIntegral_le_of_pointwise_le' (a := (0 : ℝ))
    (b := H) hHnn (f := fun u : ℝ =>
      ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z ∂μ)
    (g := fun _ : ℝ => Mmax * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)))
    hinner (fun _ _ => hconst0) (intervalIntegrable_const)
  calc (∫ u in (0 : ℝ)..H,
        ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z ∂μ)
      ≤ ∫ _u in (0 : ℝ)..H, Mmax * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := houter
    _ = H * (Mmax * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ))) := by
        rw [intervalIntegral.integral_const]
        simp
    _ = H * (Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by ring
    _ = signH row N *
        ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) *
          (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
        simp only [H, Mmax, c1, c2]

end RieszChaos.ProofsB.S11RowMigrate
