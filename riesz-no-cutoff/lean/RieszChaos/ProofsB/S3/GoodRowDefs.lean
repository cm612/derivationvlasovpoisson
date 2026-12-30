module

public import RieszChaos.ProofsB.S3.GoodAux

/-!
# One-row good event and one-row prediction inputs (D3 for S3)

`PredictionGood` (S4GoodDefs) is the conjunction of `PredictionRowGoodAt`
over **both** rows of `eq:scales` (`r : Fin 2` with `signRowOf r`), and
`PredictionInputs` (GoodAux) is quantified over **both** sign rows in every
one of its six fields.  For `lemma_sign`, whose hypothesis is a single
fixed `row` with `(row.d : ℝ) ≤ 2 - α`, the other row need not satisfy
`row.d ≤ 2 - α` (this is exactly the gap `α ≤ maxSubcriticalAlpha`
addressed by D3).  We therefore keep `PredictionGood`/`PredictionInputs`
untouched and introduce their row-parametrised counterparts.

Main declarations:
* `PredictionGoodRow`: `eq:good` for one fixed row, both radii, all centres
  and after omitting up to two labels;
* `predictionGood_iff_forall_rows`,
  `predictionGood_iff_forall_fin2`: `PredictionGood` is the conjunction of
  `PredictionGoodRow` over the two sign rows;
* `PredictionInputsRow`: the S1/S2 interface of `PredictionInputs` restricted
  to one fixed row.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

/-- One-row form of the good event `G` of TeX 1394: the `eq:good`
inequality for a fixed scale row `row`, for both radii, every centre and
after omitting up to two other labels. -/
def PredictionGoodRow (C : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ)
    (Z : Config N) : Prop :=
  ∀ (j : Fin 2) (i j₁ j₂ : Fin N),
    PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z

/-- `PredictionGood` is the conjunction of the one-row events over the two
sign rows. -/
lemma predictionGood_iff_forall_rows {C α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {Z : Config N} :
    PredictionGood C α T f χ flow s N Z ↔
      ∀ row : ScalesRow, IsSignScaleRow row →
        PredictionGoodRow C α T f χ row flow s N Z := by
  constructor
  · intro h row hrow
    rcases hrow with rfl | rfl
    · intro j i j₁ j₂; exact h 0 j i j₁ j₂
    · intro j i j₁ j₂; exact h 1 j i j₁ j₂
  · intro h r j i j₁ j₂
    fin_cases r
    · exact h scalesRowSubcritical (Or.inl rfl) j i j₁ j₂
    · exact h scalesRowCoulomb (Or.inr rfl) j i j₁ j₂

/-- Indexed form of `predictionGood_iff_forall_rows`. -/
lemma predictionGood_iff_forall_fin2 {C α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {Z : Config N} :
    PredictionGood C α T f χ flow s N Z ↔
      ∀ r : Fin 2, PredictionGoodRow C α T f χ (signRowOf r) flow s N Z := by
  constructor
  · intro h r
    exact (predictionGood_iff_forall_rows.mp h) (signRowOf r)
      (isSignScaleRow_iff_exists.mpr ⟨r, rfl⟩)
  · intro h
    rw [predictionGood_iff_forall_rows]
    intro row hrow
    obtain ⟨r, rfl⟩ := isSignScaleRow_iff_exists.mp hrow
    exact h r

lemma predictionGoodRow_of_predictionGood {C α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {Z : Config N} {row : ScalesRow} (hrow : IsSignScaleRow row)
    (h : PredictionGood C α T f χ flow s N Z) :
    PredictionGoodRow C α T f χ row flow s N Z :=
  (predictionGood_iff_forall_rows.mp h) row hrow

/-- The S1/S2 inputs of `PredictionInputs`, restricted to one fixed row.
The fields are those of `PredictionInputs` with the outer quantifier
`∀ row, IsSignScaleRow row →` removed. -/
structure PredictionInputsRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow) : Prop where
  q_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ Y W : Pos,
        ‖predictionQ α χ row N lval Y W‖ ≤
          C * (predictionRadius row N lval W + ‖Y‖) ^ (-α)
  q_close : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t) ≤
        C * lval ^ (1 + (row.d : ℝ))
  M_mean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
          ∂(vlasovMeasure f t) ≤ C * (N : ℝ) ^ η
  Q_time_sq : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ w' : Phase,
      ∫ w : Phase,
        (∫ u in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + u) 0 w) - position (flow.Φ (s + u) 0 w'))
              (velocity (flow.Φ (s + u) 0 w) - velocity (flow.Φ (s + u) 0 w'))‖)^2
        ∂(vlasovMeasure f 0)
      ≤ C * (N : ℝ) ^ η * signH row N
  caps_force : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ zi zk : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zk))
            (velocity (flow.Φ (s + u) s zi) - velocity (flow.Φ (s + u) s zk))‖
        ≤ C * lval ^ (-1 + (row.d : ℝ))
  caps_M : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ zi zk : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          predictionM row N lval
            (position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zk))
            (velocity (flow.Φ (s + u) s zi) - velocity (flow.Φ (s + u) s zk))
        ≤ C * lval ^ (-2 + (row.d : ℝ))

/-- The two-row interface implies the one-row interface at each sign row. -/
lemma predictionInputsRow_of_predictionInputs {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hIn : PredictionInputs α T f χ flow) {row : ScalesRow}
    (hrow : IsSignScaleRow row) :
    PredictionInputsRow α T f χ flow row := by
  rcases hIn with ⟨hq, hclose, hM, hQ2, hcapF, hcapM⟩
  exact
    { q_norm := by
        obtain ⟨C, hC0, hC⟩ := hq
        refine ⟨C, hC0, ?_⟩
        filter_upwards [hC] with N hN lval hS2 Y W
        exact hN row hrow lval hS2 Y W
      q_close := by
        obtain ⟨C, hC0, hC⟩ := hclose
        refine ⟨C, hC0, ?_⟩
        filter_upwards [hC] with N hN lval hS2 t ht ξ
        exact hN row hrow lval hS2 t ht ξ
      M_mean := by
        intro η hη
        obtain ⟨C, hC0, hC⟩ := hM η hη
        refine ⟨C, hC0, ?_⟩
        filter_upwards [hC] with N hN lval hS2 t ht ξ
        exact hN row hrow lval hS2 t ht ξ
      Q_time_sq := by
        intro η hη
        obtain ⟨C, hC0, hC⟩ := hQ2 η hη
        refine ⟨C, hC0, ?_⟩
        filter_upwards [hC] with N hN lval hS2 s hs hsadd w'
        exact hN row hrow lval hS2 s hs hsadd w'
      caps_force := by
        obtain ⟨C, hC0, hC⟩ := hcapF
        refine ⟨C, hC0, ?_⟩
        filter_upwards [hC] with N hN lval hS2 s hs hsadd zi zk
        exact hN row hrow lval hS2 s hs hsadd zi zk
      caps_M := by
        obtain ⟨C, hC0, hC⟩ := hcapM
        refine ⟨C, hC0, ?_⟩
        filter_upwards [hC] with N hN lval hS2 s hs hsadd zi zk
        exact hN row hrow lval hS2 s hs hsadd zi zk }

end RieszChaos
