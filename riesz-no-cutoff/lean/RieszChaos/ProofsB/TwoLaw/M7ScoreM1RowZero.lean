module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.M1RowZero
public import RieszChaos.ProofsB.TwoLaw.M7ScoreZeroFiberZero
public import RieszChaos.ProofsB.TwoLaw.M7ScoreZeroMain
public import RieszChaos.ProofsB.TwoLaw.S11AdaptersFiberProduct
public import RieszChaos.ProofsB.TwoLaw.S11OneRowOneRowGood

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.M1RowZero`:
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
open RieszChaos.ProofsB.S11.Adapters

lemma m7sc_m1_unweighted_zero_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw (lawN N) s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z) * g Z)
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z) * g Z
              ∂(productLaw (lawN N) s N)) ≤
            C * (N : ℝ) ^ η * (0 + signRstar row N) *
              signRstar row N ^ (row.d : ℝ) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
  intro η hη
  obtain ⟨C, hC, hb⟩ := m7zz_fiber_expect_bound_at_zero_gen
    (f := f) hf hrow η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with N hbN hN
  intro s hs i j hij g hg_meas hg_ind hg_nn hg_int
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hN1 : 1 ≤ N := by have := i.isLt; omega
  let F : Config N → ℝ := fun Z =>
    goodIndRow α T f χ row flow s N Z *
      derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z) * g Z
  let κ : Config N → Phase → ℝ := fun W z =>
    m7rf_fiberGoodK α χ row flow n s N i j 0 W z
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hf.toGPath hχ row hrow flow hs N
  have hgood_meas_row : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hD_meas : Measurable (fun Z : Config N =>
      derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z)) :=
    m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) hχ N i j 0
  have hF_meas : Measurable F := (hgood_meas_row.mul hD_meas).mul hg_meas
  have hF_nn : ∀ Z : Config N, 0 ≤ F Z := by
    intro Z
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (goodIndRow_mem_Icc (row := row) Z).1
      (derivFactor_nonneg (row := row) hN1 le_rfl _)) (hg_nn Z)
  have hF_eq : ∀ (W : Config N) (z : Phase), F (Function.update W j z) = κ W z * g W := by
    intro W z
    dsimp only [F, κ]
    rw [RieszChaos.ProofsB.S7.m7rf_goodIndRow_mul_derivFactor_update_eq_fiberGoodK hij 0 W z]
    rw [hg_ind W z]
  have hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z := by
    intro W z
    exact m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := 0) (Z := W) (z := z) hN1 le_rfl
  let B : ℝ := C * (N : ℝ) ^ η * ((0 + signRstar row N) * (signRstar row N) ^ (row.d : ℝ))
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ (signRstar row N) ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN1).le _
    have h2 : 0 ≤ 0 + signRstar row N := by linarith [(signRstar_pos row hN1).le]
    positivity
  have hmain := integrable_and_integral_le_of_fiber_bound_gen (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hf.integral_lawN_le N hsprof (hκ_nn W)
      (hbN flow (n := n) hij hN1 hs hgoodmeas W).1).1)
    (fun W => ((hf.integral_lawN_le N hsprof (hκ_nn W)
      (hbN flow (n := n) hij hN1 hs hgoodmeas W).1).2.trans
      (hbN flow (n := n) hij hN1 hs hgoodmeas W).2))
  refine ⟨hmain.1, ?_⟩
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) =
      C * (N : ℝ) ^ η * (0 + signRstar row N) *
        signRstar row N ^ (row.d : ℝ) *
        ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
    dsimp only [B]; ring
  rw [hshape] at hmain
  exact hmain.2

lemma m7sc_m1_weighted_zero_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ (ζ : Config N → Pos),
          (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
          Measurable ζ →
        ∀ g : Config N → ℝ, Measurable g →
          (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
          (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw (lawN N) s N) →
          Integrable (fun Z : Config N =>
            goodIndRow α T f χ row flow s N Z *
              derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z) *
              ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z) *
                ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
              ∂(productLaw (lawN N) s N)) ≤
            C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
              (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
              ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
  intro η hη
  have hαd : α ≤ 2 - (row.d : ℝ) := by linarith
  obtain ⟨C, hC, hb⟩ := m7zz_fiber_weighted_zero_bound_row_gen
    (f := f) hα hf hχ hrow hαd η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with N hbN hN
  intro s hs i j hij ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hN1 : 1 ≤ N := by have := i.isLt; omega
  let F : Config N → ℝ := fun Z =>
    goodIndRow α T f χ row flow s N Z *
      derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z) *
        ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
  let κ : Config N → Phase → ℝ := fun W z =>
    m7rf_fiberGoodK α χ row flow n s N i j 0 W z *
      ‖rieszKernel α (position z - ζ W)‖
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hf.toGPath hχ row hrow flow hs N
  have hgood_meas_row : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hD_meas : Measurable (fun Z : Config N =>
      derivFactor row N 0 (predRelPos χ row flow n s N i j 0 Z)) :=
    m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) hχ N i j 0
  have hposj_meas : Measurable (fun Z : Config N => position (Z j)) := by
    have h1 : Measurable (fun Z : Config N => Z j) := measurable_pi_apply j
    change Measurable (fun Z : Config N => (Z j).1)
    exact h1.fst
  have hKmeas : Measurable (fun Z : Config N =>
      ‖rieszKernel α (position (Z j) - ζ Z)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (hposj_meas.sub hζ_meas)).norm
  have hF_meas : Measurable F := ((hgood_meas_row.mul hD_meas).mul hKmeas).mul hg_meas
  have hF_nn : ∀ Z : Config N, 0 ≤ F Z := by
    intro Z
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (goodIndRow_mem_Icc (row := row) Z).1
      (derivFactor_nonneg (row := row) hN1 le_rfl _)) (norm_nonneg _)) (hg_nn Z)
  have hF_eq : ∀ (W : Config N) (z : Phase), F (Function.update W j z) = κ W z * g W := by
    intro W z
    dsimp only [F, κ]
    rw [RieszChaos.ProofsB.S7.m7rf_goodIndRow_mul_derivFactor_update_eq_fiberGoodK hij 0 W z]
    have hupd : (Function.update W j z) j = z := by simp
    rw [hupd, hζ_ind W z, hg_ind W z]
  have hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z := by
    intro W z
    exact mul_nonneg
      (m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := 0) (Z := W) (z := z) hN1 le_rfl)
      (norm_nonneg _)
  let B : ℝ := C * (N : ℝ) ^ η *
    ((signRstar row N) ^ (row.d : ℝ) *
      (signA row N + 0) ^ (-1 + (row.d : ℝ)))
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ (signA row N + 0) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith [signA_pos row hN1]) _
    have h2 : 0 ≤ (signRstar row N) ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN1).le _
    positivity
  have hmain := integrable_and_integral_le_of_fiber_bound_gen (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hf.integral_lawN_le N hsprof (hκ_nn W)
      (hbN flow (n := n) hij hN1 hs W (ζ W)).1).1)
    (fun W => ((hf.integral_lawN_le N hsprof (hκ_nn W)
      (hbN flow (n := n) hij hN1 hs W (ζ W)).1).2.trans
      (hbN flow (n := n) hij hN1 hs W (ζ W)).2))
  refine ⟨hmain.1, ?_⟩
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) =
      C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
        (signA row N + 0) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N, g Z ∂(productLaw (lawN N) s N) := by
    dsimp only [B]; ring
  rw [hshape] at hmain
  exact hmain.2

end RieszChaos.ProofsB.S11
