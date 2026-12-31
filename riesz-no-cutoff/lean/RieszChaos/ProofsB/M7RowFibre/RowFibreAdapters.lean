module

public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds03
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedMain
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedCoulomb
public import RieszChaos.ProofsB.M7RowFibre.S5.Uniform.UniformMain
public import RieszChaos.ProofsB.S11.Adapters.FiberProduct
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11.Fields.TinySupport
public import RieszChaos.ProofsB.S11.Fields.SoftInvariance
public import RieszChaos.ProofsB.S7.S7Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S7

open RieszChaos
open RieszChaos.ProofsB.S11

lemma m7rf_goodIndRow_mul_derivFactor_update_eq_fiberGoodK
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (u : ℝ) (W : Config N) (z : Phase) :
    goodIndRow α T f χ row flow s N (Function.update W j z) *
        derivFactor row N u
          (predRelPos χ row flow n s N i j u (Function.update W j z)) =
      m7rf_fiberGoodK α χ row flow n s N i j u W z := by
  classical
  change goodIndRow α T f χ row flow s N (Function.update W j z) *
        derivFactor row N u
          (predRelPos χ row flow n s N i j u (Function.update W j z)) =
      ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j W z'}.indicator
        (m7rf_fiberKSum α χ row flow n s N i j u W)) z
  by_cases hG : PredictionGoodRow 1 α T f χ row flow s N (Function.update W j z)
  · have hGf : fiberGoodRow α T f χ row flow n s N i j W z := hG
    have hgoodInd : goodIndRow α T f χ row flow s N (Function.update W j z) = 1 := by
      simp [goodIndRow, hG]
    rw [hgoodInd]
    have hKsum : ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j W z'}.indicator
        (m7rf_fiberKSum α χ row flow n s N i j u W)) z =
        m7rf_fiberKSum α χ row flow n s N i j u W z :=
      Set.indicator_of_mem hGf _
    rw [hKsum]
    have hYnorm : ‖predRelPos χ row flow n s N i j u
          (Function.update W j z)‖ = fiberRel α χ row flow n s N i j u W z := by
      have hFi : predictedPos α χ row flow n s N i j i u
            (Function.update W j z) = fiberTarget α χ row flow n s N i j u W :=
        fiberTarget_eq (α := α) (T := T) (f := f) (χ := χ) (row := row)
          (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
          hij u W z
      have hFj : predictedPos α χ row flow n s N i j j u
            (Function.update W j z) = fiberX α χ row flow n s N i j u W z := rfl
      unfold predRelPos fiberRel
      rw [← hFi, ← hFj]
      exact norm_sub_rev _ _
    have hrelGood : m7rf_fiberRelGood α χ row flow n s N i j u W z =
        fiberRel α χ row flow n s N i j u W z :=
      m7rf_fiberRelGood_eq_of_mem (u := u) (Z := W) (z := z) hGf
    have hKsingle : ∀ l : ℝ,
        truncKernel row N l (predRelPos χ row flow n s N i j u
            (Function.update W j z)) = m7rf_fiberK l α χ row flow n s N i j u W z := by
      intro l
      unfold truncKernel m7rf_fiberK
      rw [hrelGood, ← hYnorm]
      by_cases hle : ‖predRelPos χ row flow n s N i j u
          (Function.update W j z)‖ ≤ 2 * signRstar row N <;>
        simp [hle]
    unfold derivFactor m7rf_fiberKSum
    rw [hKsingle 3, hKsingle 2]
    simp
  · have hGf : ¬ fiberGoodRow α T f χ row flow n s N i j W z := hG
    have hgoodInd : goodIndRow α T f χ row flow s N (Function.update W j z) = 0 := by
      simp [goodIndRow, hG]
    rw [hgoodInd]
    have hzero : ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j W z'}.indicator
        (m7rf_fiberKSum α χ row flow n s N i j u W)) z = 0 :=
      Set.indicator_of_notMem hGf _
    rw [hzero]
    simp

end RieszChaos.ProofsB.S7

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S5Uniform

/-- Unconditional one-row unweighted fibre estimate (`u > 0`). -/
theorem m7rf_fiber_expect_bound_row_uncond
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) (flow : IndependentVlasovFlow α T f) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N),
          Integrable (m7rf_fiberGoodK α χ row flow n s N i j u Z)
            (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z
              ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
  intro η hη
  have hd1 : (row.d : ℝ) < 1 := by linarith [hα.one_lt, hd]
  obtain ⟨C, hC, hbound⟩ := m7rf_fiber_expect_bound hα hf hχ hrow η hη
  have hS5ev := m7rf_eventually_nonempty_S5FiberInput_uniform
    (flow := flow) hα hχ hf hrow hd1 hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hS5ev] with N hb hS5
  intro n s i j hij hN hs hn u hu0 huH Z
  exact hb flow hij hN hs hu0 huH Z (Classical.choice (hS5 s hs i j hij Z n hn u ⟨hu0, huH⟩))

/-- Unconditional one-row weighted fibre estimate, positive `u`, nonzero `d`. -/
theorem m7rf_fiber_weighted_expect_bound_row_subcritical_uncond
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hdpos : 0 < (row.d : ℝ))
    (flow : IndependentVlasovFlow α T f) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
  intro η hη
  have hd1 : (row.d : ℝ) < 1 := by linarith [hα.one_lt, hαd]
  have hdα : (row.d : ℝ) ≤ 2 - α := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    m7rf_fiber_weighted_expect_bound_subcritical hα hf hχ hrow hαd hdpos η hη
  have hS5ev := m7rf_eventually_nonempty_S5FiberInput_uniform
    (flow := flow) hα hχ hf hrow hd1 hdα
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hS5ev] with N hb hS5
  intro n s i j hij hN hs hn u hu0 huH Z ζ
  exact hb flow hij hN hs hu0 huH Z
    (Classical.choice (hS5 s hs i j hij Z n hn u ⟨hu0, huH⟩)) ζ

/-- Unconditional one-row weighted fibre estimate, positive `u`, zero `d`. -/
theorem m7rf_fiber_weighted_expect_bound_row_coulomb_uncond
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hd : (row.d : ℝ) = 0)
    (flow : IndependentVlasovFlow α T f) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
  intro η hη
  have hd1 : (row.d : ℝ) < 1 := by linarith [hα.one_lt, hαd]
  have hdα : (row.d : ℝ) ≤ 2 - α := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    m7rf_fiber_weighted_expect_bound_coulomb hα hf hχ hrow hαd hd η hη
  have hS5ev := m7rf_eventually_nonempty_S5FiberInput_uniform
    (flow := flow) hα hχ hf hrow hd1 hdα
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hS5ev] with N hb hS5
  intro n s i j hij hN hs hn u hu0 huH Z ζ
  simpa [hd] using hb flow hij hN hs hu0 huH Z
    (Classical.choice (hS5 s hs i j hij Z n hn u ⟨hu0, huH⟩)) ζ

/-- One-row unweighted fibre bound on the product law (positive offsets). -/
theorem m7rf_m1_unweighted_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z))
            (productLaw f s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
              ∂(productLaw f s N)) ≤
            C * (N : ℝ) ^ η * (u + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw f s N) := by
  intro η hη
  obtain ⟨C, hC, hb⟩ := m7rf_fiber_expect_bound_row_uncond hα hf hχ hrow hd flow η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with N hbN hN
  intro s hs i j hij u hu g hg_meas hg_ind hg_nn hg_int
  have hN1 : 1 ≤ N := hN
  have hu0 : 0 < u := hu.1
  have huH : u ≤ signH row N := hu.2
  have hsprof : s ∈ Set.Icc (0 : ℝ) T := hs
  let F : Config N → ℝ := fun Z =>
    goodIndRow α T f χ row flow s N Z *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
  let κ : Config N → Phase → ℝ := fun W z =>
    m7rf_fiberGoodK α χ row flow n s N i j u W z
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hf.toBaseProfile.toC2 hχ row hrow flow hs N
  have hgood_meas_row : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hD_meas : Measurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z)) :=
    m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) hχ N i j u
  have hF_meas : Measurable F := by
    dsimp only [F]
    exact hgood_meas_row.mul (hD_meas.mul hg_meas)
  have hF_nn : ∀ Z : Config N, 0 ≤ F Z := by
    intro Z
    dsimp only [F]
    exact mul_nonneg (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (s := s) (N := N) Z).1
      (mul_nonneg (derivFactor_nonneg (row := row) hN1 hu0.le _) (hg_nn Z))
  have hF_eq : ∀ (W : Config N) (z : Phase), F (Function.update W j z) = κ W z * g W := by
    intro W z
    dsimp only [F, κ]
    rw [← mul_assoc, m7rf_goodIndRow_mul_derivFactor_update_eq_fiberGoodK hij u W z]
    rw [hg_ind W z]
  have hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z := by
    intro W z
    exact m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := u) (Z := W) (z := z) hN1 hu0.le
  let B : ℝ := C * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ))
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN1).le _
    have h2 : 0 ≤ u + signRstar row N := by linarith [hu0.le, (signRstar_pos row hN1).le]
    positivity
  have hmain := integrable_and_integral_le_of_fiber_bound (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hbN (n := n) (s := s) (i := i) (j := j) hij hN1 hsprof hn hu0 huH W).1)
    (fun W => (hbN (n := n) (s := s) (i := i) (j := j) hij hN1 hsprof hn hu0 huH W).2)
  refine ⟨hmain.1, ?_⟩
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw f s N) =
      C * (N : ℝ) ^ η * (u + signRstar row N) * signRstar row N ^ (row.d : ℝ) *
        ∫ Z : Config N, g Z ∂(productLaw f s N) := by
    dsimp only [B]; ring
  rw [hshape] at hmain
  exact hmain.2

/-- One-row force-weighted fibre bound on the product law (positive offsets). -/
theorem m7rf_m1_weighted_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ (ζ : Config N → Pos),
          (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
          Measurable ζ →
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                (‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)))
            (productLaw f s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  (‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z))
              ∂(productLaw f s N)) ≤
            C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw f s N) := by
  intro η hη
  have hboundEv : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n' : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n' →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
    rcases eq_or_lt_of_le (by
        rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb] :
        (0 : ℝ) ≤ (row.d : ℝ)) with hd0 | hdpos
    · have hdz : (row.d : ℝ) = 0 := hd0.symm
      have hαd : α ≤ 2 - (row.d : ℝ) := by linarith
      exact m7rf_fiber_weighted_expect_bound_row_coulomb_uncond hα hf hχ hrow hαd hdz flow η hη
    · have hαd : α ≤ 2 - (row.d : ℝ) := by linarith
      exact m7rf_fiber_weighted_expect_bound_row_subcritical_uncond hα hf hχ hrow hαd hdpos flow η hη
  obtain ⟨C, hC, hb⟩ := hboundEv
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with N hbN hN
  intro s hs i j hij u hu ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
  have hN1 : 1 ≤ N := hN
  have hu0 : 0 < u := hu.1
  have huH : u ≤ signH row N := hu.2
  let F : Config N → ℝ := fun Z =>
    goodIndRow α T f χ row flow s N Z *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        (‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z))
  let κ : Config N → Phase → ℝ := fun W z =>
    m7rf_fiberGoodK α χ row flow n s N i j u W z *
      ‖rieszKernel α (position z - ζ W)‖
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hf.toBaseProfile.toC2 hχ row hrow flow hs N
  have hgood_meas_row : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hD_meas : Measurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z)) :=
    m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) hχ N i j u
  have hposj_meas : Measurable (fun Z : Config N => position (Z j)) := by
    have h1 : Measurable (fun Z : Config N => Z j) := measurable_pi_apply j
    change Measurable (fun Z : Config N => (Z j).1)
    exact h1.fst
  have hKmeas : Measurable (fun Z : Config N =>
      ‖rieszKernel α (position (Z j) - ζ Z)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (hposj_meas.sub hζ_meas)).norm
  have hF_meas : Measurable F := by
    dsimp only [F]
    exact hgood_meas_row.mul (hD_meas.mul (hKmeas.mul hg_meas))
  have hF_nn : ∀ Z : Config N, 0 ≤ F Z := by
    intro Z
    dsimp only [F]
    exact mul_nonneg (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (s := s) (N := N) Z).1
      (mul_nonneg (derivFactor_nonneg (row := row) hN1 hu0.le _)
        (mul_nonneg (norm_nonneg _) (hg_nn Z)))
  have hF_eq : ∀ (W : Config N) (z : Phase), F (Function.update W j z) = κ W z * g W := by
    intro W z
    dsimp only [F, κ]
    rw [← mul_assoc, m7rf_goodIndRow_mul_derivFactor_update_eq_fiberGoodK hij u W z]
    have hupd : (Function.update W j z) j = z := by simp
    rw [hupd, hζ_ind W z, hg_ind W z]
    ring
  have hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z := by
    intro W z
    exact mul_nonneg
      (m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := u) (Z := W) (z := z) hN1 hu0.le)
      (norm_nonneg _)
  let B : ℝ := C * (N : ℝ) ^ η *
    ((signRstar row N) ^ (row.d : ℝ) *
      (signA row N + u) ^ (-1 + (row.d : ℝ)))
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith [hu0.le, signA_pos row hN1]) _
    have h2 : 0 ≤ (signRstar row N) ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN1).le _
    positivity
  have hmain := integrable_and_integral_le_of_fiber_bound (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hbN (n' := n) (s := s) (i := i) (j := j) hij hN1 hs hn hu0 huH W (ζ W)).1)
    (fun W => (hbN (n' := n) (s := s) (i := i) (j := j) hij hN1 hs hn hu0 huH W (ζ W)).2)
  refine ⟨hmain.1, ?_⟩
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw f s N) =
      C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N, g Z ∂(productLaw f s N) := by
    dsimp only [B]; ring
  rw [hshape] at hmain
  exact hmain.2

end RieszChaos.ProofsB.S11.Adapters
