module

public import RieszChaos.ProofsB.S11.Adapters.FiberProduct

/-!
# Weighted `m1_weighted` field from a named weighted fibre bound

The force-weighted fibre estimate of TeX 1682--1685 is not reproved here:
its exact statement is taken as the explicit named hypothesis
`FiberWeightedBoundPositive` (for `u > 0`, matched to DIRECTION 1's
`fiber_weighted_expect_bound_subcritical`) together with a separate named
hypothesis `FiberWeightedBoundZero` at `u = 0`.  From these and Tonelli /
Fubini we derive the exact product-law field `m1_weighted`.

Two explicit hypotheses remain visible in the constructor:
* `S5FiberInput` for all fibre configurations;
* `Measurable ζ` for the mark-`j`-independent centre `ζ`.  The live
  `S11Input.m1_weighted` field does not state measurability of `ζ`; without
  it the outer integrand need not be measurable.  We therefore prove the
  field with the measurability hypothesis (`M1WeightedFieldMeasurable`) and
  give the exact live field only under the explicit hypothesis that every
  fibre-independent `ζ` is measurable.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

/-- Named form of DIRECTION 1's exact force-weighted fibre estimate
`fiber_weighted_expect_bound_subcritical`: for every `η > 0` there is `C ≥ 0`
such that eventually, for all admissible data and `u > 0`,
`E_j 1_G (u k_3 + k_2)|K(x_j - ζ)| ≤ C N^η R_*^d (a + u)^{-1+d}`,
with integrability. -/
structure FiberWeightedBoundPositive (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) : Prop where
  bound : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
      i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
      ∀ {u : ℝ}, 0 < u → u ≤ signH row N →
      ∀ (Z : Config N), S5FiberInput α T f χ row flow n s N i j u Z →
      ∀ ζ : Pos,
        Integrable (fun z : Phase => fiberGoodK α χ row flow n s N i j u Z z *
            ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
        (∫ z : Phase, fiberGoodK α χ row flow n s N i j u Z z *
            ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
          C * (N : ℝ) ^ η *
            ((signRstar row N) ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)))

/-- The same weighted fibre estimate at `u = 0` (where the `k_3` term
vanishes).  This case is not covered by `FiberWeightedBoundPositive`, whose
statement requires `0 < u`; it is kept as an explicit named hypothesis. -/
structure FiberWeightedBoundZero (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) : Prop where
  bound : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
      i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
      (hgood : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z}) →
      ∀ (Z : Config N), ∀ ζ : Pos,
        Integrable (fun z : Phase => fiberGoodK α χ row flow n s N i j 0 Z z *
            ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
        (∫ z : Phase, fiberGoodK α χ row flow n s N i j 0 Z z *
            ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
          C * (N : ℝ) ^ η *
            ((signRstar row N) ^ (row.d : ℝ) *
              (signA row N + 0) ^ (-1 + (row.d : ℝ)))

/-- Bundle of the positive-`u` and zero-`u` weighted fibre bounds. -/
structure FiberWeightedBound (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) : Prop where
  positive : FiberWeightedBoundPositive α T f χ row
  zero : FiberWeightedBoundZero α T f χ row

/-- The weighted `S11Input.m1_weighted` field with the additional explicit
measurability hypothesis on `ζ`. -/
structure M1WeightedFieldMeasurable (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) : Prop where
  m1_weighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ →
      ∀ g : Config N → ℝ, Measurable g →
        (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
        (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
        Integrable (fun Z : Config N =>
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
          (productLaw f s N) ∧
        (∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
            ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            ∫ Z : Config N, g Z ∂(productLaw f s N)

/-- The corrected `S11Input.m1_weighted` field, including `Measurable ζ`. -/
structure M1WeightedField (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) : Prop where
  m1_weighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ →
      ∀ g : Config N → ℝ, Measurable g →
        (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
        (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
        Integrable (fun Z : Config N =>
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
          (productLaw f s N) ∧
        (∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
            ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            ∫ Z : Config N, g Z ∂(productLaw f s N)

/-- Constructor of the weighted field (with `Measurable ζ`) from the two
named weighted fibre bounds and the explicit S5 fibre hypothesis. -/
theorem m1WeightedFieldMeasurable_of_bounds
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hpos : FiberWeightedBoundPositive α T f χ row)
    (hzero : FiberWeightedBoundZero α T f χ row)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z) :
    M1WeightedFieldMeasurable α T f χ row flow n s := by
  refine ⟨?_⟩
  intro η hη
  obtain ⟨Cpos, hCpos0, hCpos_ev⟩ := hpos.bound η hη
  obtain ⟨Czero, hCzero0, hCzero_ev⟩ := hzero.bound η hη
  let C : ℝ := max Cpos Czero
  have hC0 : 0 ≤ C := le_trans hCpos0 (le_max_left _ _)
  have hCpos_le : Cpos ≤ C := le_max_left _ _
  have hCzero_le : Czero ≤ C := le_max_right _ _
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCpos_ev, hCzero_ev, eventually_ge_atTop 1] with N hposN hzeroN hNge
  intro i j hij u hu ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
  have hN : 1 ≤ N := by
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (i : ℕ)) i.isLt)
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hRnn : 0 ≤ signRstar row N := hRpos.le
  have hRpow_nn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) :=
    Real.rpow_nonneg hRnn _
  have hNη_nn : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) η
  have hu_nn : 0 ≤ u := hu.1
  have huh : u ≤ signH row N := hu.2
  have hapos : 0 < signA row N := signA_pos row hN
  -- The fibre bound with the uniform constant `C`.
  have hfib : ∀ W : Config N,
      Integrable (fun z : Phase => fiberGoodK α χ row flow n s N i j u W z *
          ‖rieszKernel α (position z - ζ W)‖) (oneParticleMeasure (f s)) ∧
        (∫ z : Phase, fiberGoodK α χ row flow n s N i j u W z *
            ‖rieszKernel α (position z - ζ W)‖ ∂(oneParticleMeasure (f s))) ≤
          C * (N : ℝ) ^ η *
            ((signRstar row N) ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
    intro W
    by_cases hu0 : u = 0
    · subst hu0
      have hb := hzeroN (flow := flow) (n := n) (s := s) (i := i) (j := j)
        hij hN hs (hgood_meas N) W (ζ W)
      refine ⟨hb.1, ?_⟩
      have hfac_nn : 0 ≤ (N : ℝ) ^ η *
          ((signRstar row N) ^ (row.d : ℝ) *
            (signA row N + 0) ^ (-1 + (row.d : ℝ))) := by
        have h1 : 0 ≤ (signA row N + 0) ^ (-1 + (row.d : ℝ)) :=
          Real.rpow_nonneg (by linarith) _
        positivity
      calc (∫ z : Phase, fiberGoodK α χ row flow n s N i j 0 W z *
            ‖rieszKernel α (position z - ζ W)‖ ∂(oneParticleMeasure (f s)))
          ≤ Czero * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + 0) ^ (-1 + (row.d : ℝ))) := hb.2
        _ ≤ C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + 0) ^ (-1 + (row.d : ℝ))) := by
            have := mul_le_mul_of_nonneg_right hCzero_le hfac_nn
            simpa [mul_assoc] using this
    · have hupos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hW := hS5 N i j hij hN u hupos huh W
      have hb := hposN (flow := flow) (n := n) (s := s) (i := i) (j := j)
        hij hN hs hupos huh W hW (ζ W)
      refine ⟨hb.1, ?_⟩
      have hfac_nn : 0 ≤ (N : ℝ) ^ η *
          ((signRstar row N) ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
        have h1 : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
          Real.rpow_nonneg (by linarith) _
        positivity
      calc (∫ z : Phase, fiberGoodK α χ row flow n s N i j u W z *
            ‖rieszKernel α (position z - ζ W)‖ ∂(oneParticleMeasure (f s)))
          ≤ Cpos * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := hb.2
        _ ≤ C * (N : ℝ) ^ η *
              ((signRstar row N) ^ (row.d : ℝ) *
                (signA row N + u) ^ (-1 + (row.d : ℝ))) := by
            have := mul_le_mul_of_nonneg_right hCpos_le hfac_nn
            simpa [mul_assoc] using this
  -- Measurability, nonnegativity and fibre identity of the `S11Input` integrand.
  let F : Config N → ℝ := fun Z =>
    goodInd α T f χ flow s N Z *
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
      ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
  let κ : Config N → Phase → ℝ := fun W z =>
    fiberGoodK α χ row flow n s N i j u W z *
      ‖rieszKernel α (position z - ζ W)‖
  have hposj_meas : Measurable (fun Z : Config N => position (Z j)) := by
    have h1 : Measurable (fun Z : Config N => Z j) := measurable_pi_apply j
    change Measurable (fun Z : Config N => (Z j).1)
    exact h1.fst
  have hKmeas : Measurable (fun Z : Config N =>
      ‖rieszKernel α (position (Z j) - ζ Z)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (hposj_meas.sub hζ_meas)).norm
  have hF_meas : Measurable F := by
    dsimp only [F]
    exact ((((measurable_goodInd (hgood_meas N)).mul (hD_meas N i j u)).mul hKmeas).mul
      hg_meas)
  have hF_nn : ∀ Z : Config N, 0 ≤ F Z := by
    intro Z
    dsimp only [F]
    have h1 : 0 ≤ goodInd α T f χ flow s N Z *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) :=
      mul_nonneg (goodInd_nonneg Z) (derivFactor_nonneg (row := row) hN hu_nn _)
    have h2 : 0 ≤ ‖rieszKernel α (position (Z j) - ζ Z)‖ := norm_nonneg _
    exact mul_nonneg (mul_nonneg h1 h2) (hg_nn Z)
  have hF_eq : ∀ (W : Config N) (z : Phase),
      F (Function.update W j z) = κ W z * g W := by
    intro W z
    dsimp only [F, κ]
    rw [goodInd_mul_derivFactor_update_eq_fiberGoodK hij u W z]
    have hupd : (Function.update W j z) j = z := by simp
    rw [hupd, hζ_ind W z, hg_ind W z]
  have hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z := by
    intro W z
    exact mul_nonneg
      (fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := u) (Z := W) (z := z) hN hu_nn)
      (norm_nonneg _)
  let B : ℝ := C * (N : ℝ) ^ η *
    ((signRstar row N) ^ (row.d : ℝ) *
      (signA row N + u) ^ (-1 + (row.d : ℝ)))
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    positivity
  have hmain := integrable_and_integral_le_of_fiber_bound (hf := hf) (hs := hs)
    (j := j) (g := g) (F := F) (κ := κ) (B := B) hB0
    hg_meas hg_ind hg_nn hg_int hF_meas hF_nn hF_eq hκ_nn
    (fun W => (hfib W).1) (fun W => (hfib W).2)
  refine ⟨hmain.1, ?_⟩
  have hle := hmain.2
  have hshape : B * ∫ Z : Config N, g Z ∂(productLaw f s N) =
      C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N, g Z ∂(productLaw f s N) := by
    dsimp only [B]
    ring
  rw [hshape] at hle
  exact hle

/-- Bundled constructor from `FiberWeightedBound`. -/
theorem m1WeightedFieldMeasurable_of_weightedBound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hW : FiberWeightedBound α T f χ row)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z) :
    M1WeightedFieldMeasurable α T f χ row flow n s :=
  m1WeightedFieldMeasurable_of_bounds hf hs hW.positive hW.zero
    hgood_meas hD_meas hS5

/-- If every fibre-independent centre `ζ` is measurable, the measurable-`ζ`
field gives the exact live `S11Input.m1_weighted` field. -/
lemma M1WeightedFieldMeasurable.toM1WeightedField
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (h : M1WeightedFieldMeasurable α T f χ row flow n s)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    M1WeightedField α T f χ row flow n s := by
  refine ⟨?_⟩
  intro η hη
  obtain ⟨C, hC0, hCev⟩ := h.m1_weighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hN i j hij u hu ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int
  exact hN i j hij u hu ζ hζ_ind hζ_meas g hg_meas hg_ind hg_nn hg_int

/-- Projection of the live `S11Input.m1_weighted` field to
`M1WeightedField`. -/
lemma S11Input.toM1WeightedField
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0) :
    M1WeightedField α T f χ row flow n s :=
  ⟨hIn.m1_weighted⟩

end RieszChaos.ProofsB.S11.Adapters
