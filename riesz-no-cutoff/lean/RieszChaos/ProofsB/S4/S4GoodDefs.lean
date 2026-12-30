module

public import RieszChaos.Estimates.SignDefs
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.C2Profile
public import RieszChaos.Setting.Linearised
public import RieszChaos.Infra.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The good event `G` and `eq:good` of Section 3

Definitions for job S3 of `harness/PLAN-MICRO.md`: the majorant `M^l`,
the row quantity `H^l_{ik}`, the centered force process of `eq:good`, the
two scale rows and the event `G` (called `PredictionGood`) consisting of
the `eq:good` inequalities simultaneously for both rows, both radii and
after omitting up to two other labels.  The definitions `predictionM` and
`IsS2Radius` coincide with those of the running S2 job.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

/-- The majorant `M^l_{ik} = 1 + (B_l(W) + |Y|)^{-3+d}` of TeX 1329. -/
noncomputable def predictionM (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Y W : Pos) : ℝ :=
  1 + (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ))

/-- `l` is one of the two prediction radii `b` or `b'` of `eq:scales`. -/
def IsS2Radius (row : ScalesRow) (N : ℕ) (lval : ℝ) : Prop :=
  lval = signB row N ∨ lval = signBPrime row N

/-- The two rows of `eq:scales`, indexed by `Fin 2`. -/
noncomputable def signRowOf (j : Fin 2) : ScalesRow :=
  if j = 0 then scalesRowSubcritical else scalesRowCoulomb

lemma signRowOf_zero : signRowOf 0 = scalesRowSubcritical := by
  simp [signRowOf]

lemma signRowOf_one : signRowOf 1 = scalesRowCoulomb := by
  simp [signRowOf]

lemma isSignScaleRow_iff_exists {row : ScalesRow} :
    IsSignScaleRow row ↔ ∃ j : Fin 2, signRowOf j = row := by
  unfold IsSignScaleRow
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, signRowOf_zero⟩
    · exact ⟨1, signRowOf_one⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; exact signRowOf_zero
    · right; exact signRowOf_one

/-- The two prediction radii of `eq:scales`, indexed by `Fin 2`
(`0` for `b`, `1` for `b'`). -/
noncomputable def predictionRadii (row : ScalesRow) (N : ℕ) (j : Fin 2) : ℝ :=
  if j = 0 then signB row N else signBPrime row N

lemma predictionRadii_zero (row : ScalesRow) (N : ℕ) :
    predictionRadii row N 0 = signB row N := by
  simp [predictionRadii]

lemma predictionRadii_one (row : ScalesRow) (N : ℕ) :
    predictionRadii row N 1 = signBPrime row N := by
  simp [predictionRadii]

lemma isS2Radius_iff_exists_fin2 (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    IsS2Radius row N lval ↔ ∃ j : Fin 2, lval = predictionRadii row N j := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, (predictionRadii_zero row N).symm⟩
    · exact ⟨1, (predictionRadii_one row N).symm⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; exact predictionRadii_zero row N
    · right; exact predictionRadii_one row N

/-- `a_0 = 1 + x - (2-d)y` of TeX 1364. -/
noncomputable def predictionA0 (row : ScalesRow) : ℝ :=
  1 + (row.h : ℝ) - (2 - (row.d : ℝ)) * (row.b : ℝ)

/-- `a_1 = (2-d)y' - 1 - x` of TeX 1364. -/
noncomputable def predictionA1 (row : ScalesRow) : ℝ :=
  (2 - (row.d : ℝ)) * (row.bPrime : ℝ) - 1 - (row.h : ℝ)

/-- The fixed exponent margin `κ = 10^{-5}` of TeX 1372. -/
noncomputable def predictionKappa : ℝ := 1 / 100000

lemma predictionKappa_pos : 0 < predictionKappa := by
  unfold predictionKappa; norm_num

/-- The right hand side of `eq:good` (without the implicit constant). -/
noncomputable def predictionTarget (row : ScalesRow) (N : ℕ) (j : Fin 2) : ℝ :=
  if j = 0 then (N : ℝ) ^ (-predictionA0 row + predictionKappa)
  else (N : ℝ) ^ (predictionA1 row + predictionKappa)

/-- The independent relative phase at offset `u` from time `s`. -/
noncomputable def independentRel (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ)
    (z z' : Phase) : Phase :=
  Φ (s + u) s z - Φ (s + u) s z'

/-- `M^l` evaluated on the independent relative path at offset `u`. -/
noncomputable def predictionMAt (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ) (z z' : Phase) : ℝ :=
  predictionM row N lval
    (position (independentRel Φ s u z z'))
    (velocity (independentRel Φ s u z z'))

/-- `H^l_{ik} = (h/N) ∫_0^h M^l_{ik} du` of TeX 1329. -/
noncomputable def predictionH (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) : ℝ :=
  (signH row N / (N : ℝ)) *
    ∫ u in (0 : ℝ)..(signH row N),
      predictionMAt row N lval Φ s u (Z i) (Z k)

/-- The index set after omitting `i` and up to two further labels `j`, `k`. -/
def predictionOmitIndex {N : ℕ} (i j k : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j ∧ l ≠ k)

@[simp] lemma mem_predictionOmitIndex {N : ℕ} {i j k l : Fin N} :
    l ∈ predictionOmitIndex i j k ↔ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  simp [predictionOmitIndex]

/-- The row sum `∑_k H^l_{ik}` after omitting `j`, `k` (and `i`). -/
noncomputable def predictionHSum (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j k : Fin N) (Z : Config N) : ℝ :=
  ∑ l ∈ predictionOmitIndex i j k, predictionH row N lval Φ s i l Z

/-- The empirical regularised force average `(1/N) ∑_k Q_l` after omitting. -/
noncomputable def predictionForceSum (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (i j k : Fin N) (u : ℝ) (Z : Config N) : Pos :=
  (1 / (N : ℝ)) • ∑ l ∈ predictionOmitIndex i j k,
    predictionQ α χ row N lval
      (position (independentRel Φ s u (Z i) (Z l)))
      (velocity (independentRel Φ s u (Z i) (Z l)))

/-- The Riesz field extended by zero off the profile time interval. -/
noncomputable def profileRieszField (α T : ℝ) (f : ℝ → Phase → ℝ) (p : ℝ × Pos) : Pos := by
  classical
  exact if p.1 ∈ profileTimeInterval T then rieszField α f p.1 p.2 else 0

/-- The centered integrand of `eq:good`: empirical force minus the field
`E_{s+u}(X_i^0)`.  It is set to zero outside the profile time interval. -/
noncomputable def predictionForceIntegrand (α T : ℝ) (χ : ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ) (lval : ℝ)
    (i j k : Fin N) (u : ℝ) (Z : Config N) : Pos := by
  classical
  exact if s + u ∈ profileTimeInterval T then
    predictionForceSum α χ row N lval flow.Φ s i j k u Z
      - profileRieszField α T f (s + u, position (independentPath flow.Φ s u (Z i)))
  else 0

/-- The integrated centered force process of `eq:good`. -/
noncomputable def predictionForceProcess (α T : ℝ) (χ : ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ) (lval : ℝ)
    (i j k : Fin N) (u : ℝ) (Z : Config N) : Pos :=
  ∫ r in (0 : ℝ)..u,
    predictionForceIntegrand α T χ f row flow s N lval i j k r Z

/-- The `eq:good` inequality for one row, one radius, one centre and one
omitted pair, at a configuration `Z`.  The supremum over `u ∈ [0,h]` is
written as a universal bound over `u`. -/
def PredictionRowGoodAt (C : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ)
    (j : Fin 2) (i j₁ j₂ : Fin N) (Z : Config N) : Prop :=
  let lval := predictionRadii row N j
  ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    predictionHSum row N lval flow.Φ s i j₁ j₂ Z
        + (signH row N / lval) *
            ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖
      ≤ C * predictionTarget row N j

/-- The good event `G` of TeX 1394: `eq:good` holds simultaneously for
both rows, both radii, and after omitting up to two other particles. -/
def PredictionGood (C : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ) (Z : Config N) : Prop :=
  ∀ (r : Fin 2) (j : Fin 2) (i j₁ j₂ : Fin N),
    PredictionRowGoodAt C α T f χ (signRowOf r) flow s N j i j₁ j₂ Z

end RieszChaos
