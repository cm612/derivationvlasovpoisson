module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.M1RowIcc
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreRowFibreAdapters
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM1RowZero

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.M1RowIcc`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m7sc_m1_unweighted_icc_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw (lawN N) s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z
              ∂(productLaw (lawN N) s N)) ≤
            C * (N : ℝ) ^ η * (u + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
  intro η hη
  obtain ⟨Cp, hCp, hp⟩ :=
    RieszChaos.ProofsB.S11.Adapters.m7rf_m1_unweighted_row_gen
      (f := f) hα hf hχ hrow hd (flow := flow) (n := n) hn η hη
  obtain ⟨Cz, hCz, hz⟩ := m7sc_m1_unweighted_zero_gen
    (f := f) hα hf hχ hrow hd (flow := flow) (n := n) hn η hη
  refine ⟨max Cp Cz, le_max_iff.mpr (Or.inl hCp), ?_⟩
  filter_upwards [hp, hz, eventually_ge_atTop 1] with N hNp hNz hN
  intro s hs i j hij u hu g hg_meas hg_ind hg_nn hg_int
  rcases eq_or_lt_of_le hu.1 with h0 | hpos
  · have hu0 : u = 0 := h0.symm
    subst u
    have h := hNz s hs i j hij g hg_meas hg_ind hg_nn hg_int
    refine ⟨h.1, ?_⟩
    have hle1 : Cz ≤ max Cp Cz := le_max_right _ _
    have hI0 : 0 ≤ ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := integral_nonneg hg_nn
    have hX0 : 0 ≤ (N : ℝ) ^ η * (0 + signRstar row N) *
        signRstar row N ^ (row.d : ℝ) * ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      have h1 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have h2 : 0 ≤ 0 + signRstar row N := by linarith [(signRstar_pos row (by omega : 1 ≤ N)).le]
      have h3 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row (by omega : 1 ≤ N)).le _
      positivity
    have hle : Cz * (N : ℝ) ^ η * (0 + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) ≤
        max Cp Cz * (N : ℝ) ^ η * (0 + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      calc Cz * (N : ℝ) ^ η * (0 + signRstar row N) *
            signRstar row N ^ (row.d : ℝ) *
            ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)
          = Cz * ((N : ℝ) ^ η * (0 + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) := by ring
        _ ≤ max Cp Cz * ((N : ℝ) ^ η * (0 + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) :=
            mul_le_mul_of_nonneg_right hle1 hX0
        _ = max Cp Cz * (N : ℝ) ^ η * (0 + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by ring
    exact h.2.trans hle
  · have h := hNp s hs i j hij u ⟨hpos, hu.2⟩ g hg_meas hg_ind hg_nn hg_int
    have hInt : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
        (productLaw (lawN N) s N) := by
      refine h.1.congr (Filter.Eventually.of_forall fun Z => ?_)
      ring
    refine ⟨hInt, ?_⟩
    have hIntEq : (∫ Z : Config N, goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z
          ∂(productLaw (lawN N) s N)) =
        ∫ Z : Config N, goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
          ∂(productLaw (lawN N) s N) :=
      integral_congr_ae (Filter.Eventually.of_forall fun Z => by ring)
    rw [hIntEq]
    have hle1 : Cp ≤ max Cp Cz := le_max_left _ _
    have hI0 : 0 ≤ ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := integral_nonneg hg_nn
    have hX0 : 0 ≤ (N : ℝ) ^ η * (u + signRstar row N) *
        signRstar row N ^ (row.d : ℝ) * ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      have h1 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have h2 : 0 ≤ u + signRstar row N := by
        linarith [hu.1, (signRstar_pos row (by omega : 1 ≤ N)).le]
      have h3 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row (by omega : 1 ≤ N)).le _
      positivity
    have hle : Cp * (N : ℝ) ^ η * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) ≤
        max Cp Cz * (N : ℝ) ^ η * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      calc Cp * (N : ℝ) ^ η * (u + signRstar row N) *
            signRstar row N ^ (row.d : ℝ) *
            ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)
          = Cp * ((N : ℝ) ^ η * (u + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) := by ring
        _ ≤ max Cp Cz * ((N : ℝ) ^ η * (u + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) :=
            mul_le_mul_of_nonneg_right hle1 hX0
        _ = max Cp Cz * (N : ℝ) ^ η * (u + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by ring
    exact h.2.trans hle

lemma m7sc_m1_weighted_icc_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ (ζ : Config N → Pos),
          (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
          Measurable ζ →
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw (lawN N) s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
              ∂(productLaw (lawN N) s N)) ≤
            C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
  intro η hη
  obtain ⟨Cp, hCp, hp⟩ :=
    RieszChaos.ProofsB.S11.Adapters.m7rf_m1_weighted_row_gen
      (f := f) hα hf hχ hrow hd (flow := flow) (n := n) hn η hη
  obtain ⟨Cz, hCz, hz⟩ := m7sc_m1_weighted_zero_gen
    (f := f) hα hf hχ hrow hd (flow := flow) (n := n) hn η hη
  refine ⟨max Cp Cz, le_max_iff.mpr (Or.inl hCp), ?_⟩
  filter_upwards [hp, hz, eventually_ge_atTop 1] with N hNp hNz hN
  intro s hs i j hij u hu ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
  rcases eq_or_lt_of_le hu.1 with h0 | hpos
  · have hu0 : u = 0 := h0.symm
    subst u
    have h := hNz s hs i j hij ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
    refine ⟨h.1, ?_⟩
    have hle1 : Cz ≤ max Cp Cz := le_max_right _ _
    have hI0 : 0 ≤ ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := integral_nonneg hg_nn
    have hX0 : 0 ≤ (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
        (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      have h1 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have h3 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row (by omega : 1 ≤ N)).le _
      have h4 : 0 ≤ (signA row N + 0) ^ (-1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (by linarith [(signA_pos row (by omega : 1 ≤ N)).le]) _
      positivity
    have hle : Cz * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
          (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) ≤
        max Cp Cz * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
          (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      calc Cz * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
            (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
            ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)
          = Cz * ((N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) := by ring
        _ ≤ max Cp Cz * ((N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) :=
            mul_le_mul_of_nonneg_right hle1 hX0
        _ = max Cp Cz * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by ring
    exact h.2.trans hle
  · have h := hNp s hs i j hij u ⟨hpos, hu.2⟩ ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
    have hInt : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
        (productLaw (lawN N) s N) := by
      refine h.1.congr (Filter.Eventually.of_forall fun Z => ?_)
      ring
    refine ⟨hInt, ?_⟩
    have hIntEq : (∫ Z : Config N, goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
          ∂(productLaw (lawN N) s N)) =
        ∫ Z : Config N, goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z))
          ∂(productLaw (lawN N) s N) :=
      integral_congr_ae (Filter.Eventually.of_forall fun Z => by ring)
    rw [hIntEq]
    have hle1 : Cp ≤ max Cp Cz := le_max_left _ _
    have hI0 : 0 ≤ ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := integral_nonneg hg_nn
    have hX0 : 0 ≤ (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      have h1 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have h3 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row (by omega : 1 ≤ N)).le _
      have h4 : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (by linarith [hu.1, (signA_pos row (by omega : 1 ≤ N)).le]) _
      positivity
    have hle : Cp * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) ≤
        max Cp Cz * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
      calc Cp * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)
          = Cp * ((N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) := by ring
        _ ≤ max Cp Cz * ((N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N)) :=
            mul_le_mul_of_nonneg_right hle1 hX0
        _ = max Cp Cz * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by ring
    exact h.2.trans hle

end RieszChaos.ProofsB.S11
