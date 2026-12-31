module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.RowFibreAdapters
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedBounds03
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedCoulomb
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedMain
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS5UniformUniformMain
public import RieszChaos.ProofsB.TwoLaw.S11AdaptersFiberProduct
public import RieszChaos.ProofsB.TwoLaw.S11OneRowOneRowGood

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.RowFibreAdapters`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S7

open RieszChaos
open RieszChaos.ProofsB.S11

end RieszChaos.ProofsB.S7

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S5Uniform

theorem m7rf_fiber_expect_bound_row_uncond_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) (flow : IndependentVlasovFlow α T f) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N),
          Integrable (m7rf_fiberGoodK α χ row flow n s N i j u Z)
            (oneParticleMeasure (lawD s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z
              ∂(oneParticleMeasure (lawD s))) ≤
            C * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
  intro η hη
  have hd1 : (row.d : ℝ) < 1 := by linarith [hα.one_lt, hd]
  obtain ⟨C, hC, hbound⟩ := m7rf_fiber_expect_bound_gen hα hf hχ hrow η hη
  have hS5ev := m7rf_eventually_nonempty_S5FiberInput_uniform_gen
    (flow := flow) hα hχ hf.toGPath hrow hd1 hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hS5ev] with N hb hS5
  intro n s i j hij hN hs hn u hu0 huH Z
  exact hb flow hij hN hs hu0 huH Z (Classical.choice (hS5 s hs i j hij Z n hn u ⟨hu0, huH⟩))

theorem m7rf_fiber_weighted_expect_bound_row_subcritical_uncond_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hdpos : 0 < (row.d : ℝ))
    (flow : IndependentVlasovFlow α T f) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (lawD s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
  intro η hη
  have hd1 : (row.d : ℝ) < 1 := by linarith [hα.one_lt, hαd]
  have hdα : (row.d : ℝ) ≤ 2 - α := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    m7rf_fiber_weighted_expect_bound_subcritical_gen hα hf hχ hrow hαd hdpos η hη
  have hS5ev := m7rf_eventually_nonempty_S5FiberInput_uniform_gen
    (flow := flow) hα hχ hf.toGPath hrow hd1 hdα
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hS5ev] with N hb hS5
  intro n s i j hij hN hs hn u hu0 huH Z ζ
  exact hb flow hij hN hs hu0 huH Z
    (Classical.choice (hS5 s hs i j hij Z n hn u ⟨hu0, huH⟩)) ζ

theorem m7rf_fiber_weighted_expect_bound_row_coulomb_uncond_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hd : (row.d : ℝ) = 0)
    (flow : IndependentVlasovFlow α T f) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (lawD s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
  intro η hη
  have hd1 : (row.d : ℝ) < 1 := by linarith [hα.one_lt, hαd]
  have hdα : (row.d : ℝ) ≤ 2 - α := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    m7rf_fiber_weighted_expect_bound_coulomb_gen hα hf hχ hrow hαd hd η hη
  have hS5ev := m7rf_eventually_nonempty_S5FiberInput_uniform_gen
    (flow := flow) hα hχ hf.toGPath hrow hd1 hdα
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hS5ev] with N hb hS5
  intro n s i j hij hN hs hn u hu0 huH Z ζ
  simpa [hd] using hb flow hij hN hs hu0 huH Z
    (Classical.choice (hS5 s hs i j hij Z n hn u ⟨hu0, huH⟩)) ζ

theorem m7rf_m1_unweighted_row_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw (lawN N) s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z))
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
              ∂(productLaw (lawN N) s N)) ≤
            C * (N : ℝ) ^ η * (u + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
  intro η hη
  obtain ⟨C, hC, hb⟩ := m7rf_fiber_expect_bound_row_uncond_gen hα hf hχ hrow hd flow η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with N hbN hN
  intro s hs i j hij u hu g hg_meas hg_ind hg_nn hg_int
  have hN1 : 1 ≤ N := hN
  have hu0 : 0 < u := hu.1
  have huH : u ≤ signH row N := hu.2
  have hsprof : s ∈ Set.Icc (0 : ℝ) T := hs
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let F : Config N → ℝ := fun Z =>
    goodIndRow α T f χ row flow s N Z *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
  let κ : Config N → Phase → ℝ := fun W z =>
    m7rf_fiberGoodK α χ row flow n s N i j u W z
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hf.toGPath hχ row hrow flow hs N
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
  have hmain := integrable_and_integral_le_of_fiber_bound_gen (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hf.integral_lawN_le N hsP (hκ_nn W)
      (hbN (n := n) (s := s) (i := i) (j := j) hij hN1 hsprof hn hu0 huH W).1).1)
    (fun W => ((hf.integral_lawN_le N hsP (hκ_nn W)
      (hbN (n := n) (s := s) (i := i) (j := j) hij hN1 hsprof hn hu0 huH W).1).2.trans
      (hbN (n := n) (s := s) (i := i) (j := j) hij hN1 hsprof hn hu0 huH W).2))
  refine ⟨hmain.1, ?_⟩
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) =
      C * (N : ℝ) ^ η * (u + signRstar row N) * signRstar row N ^ (row.d : ℝ) *
        ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
    dsimp only [B]; ring
  rw [hshape] at hmain
  exact hmain.2

theorem m7rf_m1_weighted_row_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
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
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw (lawN N) s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                (‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)))
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  (‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z))
              ∂(productLaw (lawN N) s N)) ≤
            C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
  intro η hη
  have hboundD : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n' : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n' →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (lawD s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
    rcases eq_or_lt_of_le (by
        rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb] :
        (0 : ℝ) ≤ (row.d : ℝ)) with hd0 | hdpos
    · have hdz : (row.d : ℝ) = 0 := hd0.symm
      have hαd : α ≤ 2 - (row.d : ℝ) := by linarith
      exact m7rf_fiber_weighted_expect_bound_row_coulomb_uncond_gen hα hf hχ hrow hαd hdz flow η hη
    · have hαd : α ≤ 2 - (row.d : ℝ) := by linarith
      exact m7rf_fiber_weighted_expect_bound_row_subcritical_uncond_gen hα hf hχ hrow hαd hdpos flow η hη
  have hboundEv : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {n' : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T → 1 ≤ n' →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N → ∀ (Z : Config N) (ζ : Pos),
          Integrable (fun z : Phase => m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure ((lawN N) s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure ((lawN N) s))) ≤
            C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
    obtain ⟨C, hC, hb⟩ := hboundD
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb] with N hbN
    intro n' s i j hij hN hs hn u hu0 huH Z ζ
    have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hnn : ∀ z : Phase, 0 ≤ m7rf_fiberGoodK α χ row flow n' s N i j u Z z *
        ‖rieszKernel α (position z - ζ)‖ := fun z =>
      mul_nonneg (m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n') (s := s) (N := N) (i := i) (j := j) (u := u) (Z := Z) (z := z)
        hN hu0.le) (norm_nonneg _)
    obtain ⟨h1, h2⟩ := hbN (n' := n') (s := s) (i := i) (j := j) hij hN hs hn hu0 huH Z ζ
    obtain ⟨hI, hL⟩ := hf.integral_lawN_le N hsP hnn h1
    exact ⟨hI, hL.trans h2⟩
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
    oneRow_good_measurableSet_gen 1 hα hf.toGPath hχ row hrow flow hs N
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
  have hmain := integrable_and_integral_le_of_fiber_bound_gen (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hbN (n' := n) (s := s) (i := i) (j := j) hij hN1 hs hn hu0 huH W (ζ W)).1)
    (fun W => (hbN (n' := n) (s := s) (i := i) (j := j) hij hN1 hs hn hu0 huH W (ζ W)).2)
  refine ⟨hmain.1, ?_⟩
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) =
      C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
    dsimp only [B]; ring
  rw [hshape] at hmain
  exact hmain.2

end RieszChaos.ProofsB.S11.Adapters
