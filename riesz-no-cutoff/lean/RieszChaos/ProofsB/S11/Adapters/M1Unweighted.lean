module

public import RieszChaos.ProofsB.S11.Adapters.FiberZero

/-!
# Unweighted `m1_unweighted` field from `fiber_expect_bound`

This module proves the exact `S11Input.m1_unweighted` field from the proved
unweighted fibre estimate `RieszChaos.ProofsB.S11.Weighted.Bounds.fiber_expect_bound` (and its `u = 0`
specialisation), using the product-law adapter of `Adapters.FiberProduct`.
The explicit remaining hypothesis is the S5 fibre input `S5FiberInput`
together with the measurability fields `good_meas` and `measurable_D` that
live in `S11Input`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

/-- The unweighted `S11Input.m1_unweighted` field, bundled with its exact
field type. -/
structure M1UnweightedField (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) : Prop where
  m1_unweighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ g : Config N → ℝ, Measurable g →
      (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
      (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
      Integrable (fun Z : Config N =>
        goodInd α T f χ flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
        (productLaw f s N) ∧
      (∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, g Z ∂(productLaw f s N)

/-- Constructor of `M1UnweightedField` from `fiber_expect_bound` and the
explicit S5 fibre hypothesis. -/
theorem m1UnweightedField_of_fiber_expect_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z) :
    M1UnweightedField α T f χ row flow n s := by
  refine ⟨?_⟩
  intro η hη
  obtain ⟨Cpos, hCpos0, hCpos_ev⟩ := fiber_expect_bound hα hf hχ hrow η hη
  obtain ⟨Czero, hCzero0, hCzero_ev⟩ :=
    fiber_expect_bound_at_zero (hf := hf) (χ := χ) (row := row) hrow η hη
  let C : ℝ := max Cpos Czero
  have hC0 : 0 ≤ C := le_trans hCpos0 (le_max_left _ _)
  have hCpos_le : Cpos ≤ C := le_max_left _ _
  have hCzero_le : Czero ≤ C := le_max_right _ _
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCpos_ev, hCzero_ev, eventually_ge_atTop 1] with N hposN hzeroN hNge
  intro i j hij u hu g hg_meas hg_ind hg_nn hg_int
  have hN : 1 ≤ N := by
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (i : ℕ)) i.isLt)
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hRnn : 0 ≤ signRstar row N := hRpos.le
  have hRpow_nn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) :=
    Real.rpow_nonneg hRnn _
  have hNη_nn : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) η
  have hu_nn : 0 ≤ u := hu.1
  have huh : u ≤ signH row N := hu.2
  -- The fibre bound with the uniform constant `C`.
  have hfib : ∀ W : Config N,
      Integrable (fun z : Phase => fiberGoodK α χ row flow n s N i j u W z)
          (oneParticleMeasure (f s)) ∧
        (∫ z : Phase, fiberGoodK α χ row flow n s N i j u W z
            ∂(oneParticleMeasure (f s))) ≤
          C * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
    intro W
    by_cases hu0 : u = 0
    · subst hu0
      have hb := hzeroN (flow := flow) (n := n) (s := s) (i := i) (j := j)
        hij hN hs (hgood_meas N) W
      refine ⟨hb.1, ?_⟩
      have hfac : 0 ≤ (N : ℝ) ^ η *
          ((0 + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by positivity
      calc (∫ z : Phase, fiberGoodK α χ row flow n s N i j 0 W z
            ∂(oneParticleMeasure (f s)))
          ≤ Czero * (N : ℝ) ^ η *
              ((0 + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := hb.2
        _ ≤ C * (N : ℝ) ^ η *
              ((0 + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hCzero_le hfac
            simpa [mul_assoc] using this
    · have hupos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hW := hS5 N i j hij hN u hupos huh W
      have hb := hposN flow hij hN hs hupos huh W hW
      refine ⟨hb.1, ?_⟩
      have hfac : 0 ≤ (N : ℝ) ^ η *
          ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by positivity
      calc (∫ z : Phase, fiberGoodK α χ row flow n s N i j u W z
            ∂(oneParticleMeasure (f s)))
          ≤ Cpos * (N : ℝ) ^ η *
              ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := hb.2
        _ ≤ C * (N : ℝ) ^ η *
              ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hCpos_le hfac
            simpa [mul_assoc] using this
  -- Measurability, nonnegativity and fibre identity of the `S11Input` integrand.
  let F : Config N → ℝ := fun Z =>
    goodInd α T f χ flow s N Z *
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z
  let κ : Config N → Phase → ℝ := fun W z =>
    fiberGoodK α χ row flow n s N i j u W z
  have hF_meas : Measurable F := by
    dsimp only [F]
    exact ((measurable_goodInd (hgood_meas N)).mul (hD_meas N i j u)).mul hg_meas
  have hF_nn : ∀ Z : Config N, 0 ≤ F Z := by
    intro Z
    dsimp only [F]
    exact mul_nonneg
      (mul_nonneg (goodInd_nonneg Z)
        (derivFactor_nonneg (row := row) hN hu_nn _)) (hg_nn Z)
  have hF_eq : ∀ (W : Config N) (z : Phase),
      F (Function.update W j z) = κ W z * g W := by
    intro W z
    dsimp only [F, κ]
    rw [goodInd_mul_derivFactor_update_eq_fiberGoodK hij u W z, hg_ind W z]
  have hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z := by
    intro W z
    exact fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := u) (Z := W) (z := z) hN hu_nn
  let B : ℝ := C * (N : ℝ) ^ η *
    ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ))
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have hsum : 0 ≤ u + signRstar row N := by linarith
    positivity
  have hmain := integrable_and_integral_le_of_fiber_bound (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hfib W).1) (fun W => (hfib W).2)
  refine ⟨?_, ?_⟩
  · -- Integrability conclusion.
    exact hmain.1
  · -- Integral inequality, converting `B * ∫ g` to the field's product shape.
    have hle := hmain.2
    have hshape : B * ∫ Z : Config N, g Z ∂(productLaw f s N) =
        C * (N : ℝ) ^ η * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, g Z ∂(productLaw f s N) := by
      dsimp only [B]
      ring
    rw [hshape] at hle
    exact hle

/-- Projection of the live `S11Input.m1_unweighted` field to
`M1UnweightedField`. -/
lemma S11Input.toM1UnweightedField
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0) :
    M1UnweightedField α T f χ row flow n s :=
  ⟨hIn.m1_unweighted⟩

end RieszChaos.ProofsB.S11.Adapters
