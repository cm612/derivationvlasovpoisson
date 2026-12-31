module

public import RieszChaos.ProofsB.S10.S10Defs
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoStrong
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDatum
public import RieszChaos.Estimates.SignFacts

/-!
# `PredictionGood` with `Delta = 0` and prescribed velocity

At `N = 1` the row sums of `PredictionGood` are empty and its centred-force
inhomogeneity is bounded by the profile field bound, so `PredictionGood`
holds with a constant independent of the configuration and velocity.  Using
the Coulomb (`alpha = 2`) strong profile with even initial datum `spExpDatum`
we obtain an actual `StrongProfile` and `IndependentVlasovFlow` for which, at
`s = 0`, the initial acceleration discrepancy vanishes at the origin for every
velocity.  This shows that the current `PredictionGood` predicate does not
imply any lower bound on the velocity or on `|Delta|`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal BigOperators

namespace RieszChaos.ProofsB.S10

open RieszChaos
open RieszChaos.I1
open RieszChaos.I1.AlphaTwo

/-! ## `N = 1` simplification of the row quantities -/

lemma newtonAccel_one_eq_zero (α : ℝ) (Z : Config 1) (k : Fin 1) :
    newtonAccel α 1 Z k = 0 := by
  unfold newtonAccel
  have hsum : (∑ j ∈ Finset.univ.erase k,
      rieszKernel α (position (Z k) - position (Z j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact absurd (Subsingleton.elim j k) (Finset.mem_erase.mp hj).1
  rw [hsum]
  simp

lemma predictionOmitIndex_one_eq_empty (i j k : Fin 1) :
    predictionOmitIndex i j k = ∅ := by
  ext l
  constructor
  · intro h
    exact False.elim ((mem_predictionOmitIndex.mp h).1 (Subsingleton.elim l i))
  · intro h
    exact absurd h (Finset.notMem_empty l)

lemma predictionHSum_one_eq_zero (row : ScalesRow)
    (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (i j k : Fin 1) (Z : Config 1) :
    predictionHSum row 1 lval Φ s i j k Z = 0 := by
  simp [predictionHSum, predictionOmitIndex_one_eq_empty]

lemma predictionForceSum_one_eq_zero (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (i j k : Fin 1) (u : ℝ) (Z : Config 1) :
    predictionForceSum α χ row 1 lval Φ s i j k u Z = 0 := by
  simp [predictionForceSum, predictionOmitIndex_one_eq_empty]

lemma lengthScale_one_eq_one (p : ℝ) : lengthScale p 1 = 1 := by
  simp [lengthScale]

lemma signH_one_eq_one' (row : ScalesRow) : signH row 1 = 1 := by
  simp [signH, lengthScale]

lemma predictionRadii_one_eq_one (row : ScalesRow) (j : Fin 2) :
    predictionRadii row 1 j = 1 := by
  unfold predictionRadii
  fin_cases j
  · simp [signB, lengthScale]
  · simp [signBPrime, lengthScale]

lemma predictionTarget_one_eq_one (row : ScalesRow) (j : Fin 2) :
    predictionTarget row 1 j = 1 := by
  unfold predictionTarget
  fin_cases j
  · simp [Real.one_rpow]
  · simp [Real.one_rpow]

/-! ## The even datum `spExpDatum` and its field at the origin -/

lemma spExpDatum_neg_pos (x v : Pos) :
    spExpDatum ((-x), v) = spExpDatum (x, v) := by
  unfold spExpDatum spExpRaw japaneseBracket phaseNormSq
  simp [norm_neg]

/-- The spatial marginal of the even datum `spExpDatum`. -/
noncomputable def spExpSpatial (x : Pos) : ℝ :=
  ∫ v : Pos, spExpDatum (x, v)

lemma spExpSpatial_neg (x : Pos) : spExpSpatial (-x) = spExpSpatial x := by
  unfold spExpSpatial
  have hfun : (fun v : Pos => spExpDatum ((-x), v)) =
      fun v : Pos => spExpDatum (x, v) := by
    funext v
    exact spExpDatum_neg_pos x v
  rw [hfun]

/-- The Riesz field of the even datum at the origin vanishes. -/
lemma rieszField_spExpSpatial_zero_zero (α : ℝ) :
    (∫ y : Pos, spExpSpatial y • rieszKernel α ((0 : Pos) - y)) = 0 := by
  let I : Pos := ∫ y : Pos, spExpSpatial y • rieszKernel α y
  have hneg : I = -I := by
    have h1 : I = ∫ y : Pos, spExpSpatial (-y) • rieszKernel α (-y) :=
      (MeasureTheory.integral_neg_eq_self
        (fun y : Pos => spExpSpatial y • rieszKernel α y)
        (volume : Measure Pos)).symm
    have h2 : (∫ y : Pos, spExpSpatial (-y) • rieszKernel α (-y)) = -I := by
      have hfun : (fun y : Pos => spExpSpatial (-y) • rieszKernel α (-y)) =
          fun y : Pos => -(spExpSpatial y • rieszKernel α y) := by
        funext y
        rw [spExpSpatial_neg, rieszKernel_neg, smul_neg]
      rw [hfun, integral_neg]
    exact h1.trans h2
  have hI : I = 0 := by
    have hsm : (2 : ℝ) • I = 0 := by
      rw [two_smul]
      have h := congrArg (fun x : Pos => x + I) hneg
      rw [neg_add_cancel] at h
      exact h
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp hsm).resolve_left h2ne
  have hfun : (fun y : Pos => spExpSpatial y •
      rieszKernel α ((0 : Pos) - y)) =
      fun y : Pos => -(spExpSpatial y • rieszKernel α y) := by
    funext y
    have hsub : (0 : Pos) - y = -y := zero_sub y
    rw [hsub, rieszKernel_neg, smul_neg]
  have hII : (∫ y : Pos, spExpSpatial y • rieszKernel α y) = 0 := hI
  rw [hfun, integral_neg, hII, neg_zero]

/-! ## `PredictionGood` at `N = 1` -/

lemma norm_predictionForceIntegrand_one_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (flow : IndependentVlasovFlow α T f)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField α f t (position z)‖ ≤ CE)
    (row : ScalesRow) (lval : ℝ) (i j k : Fin 1) (Z : Config 1) (r : ℝ) :
    ‖predictionForceIntegrand α T χ f row flow 0 1 lval i j k r Z‖ ≤ CE := by
  unfold predictionForceIntegrand
  by_cases hmem : (0 : ℝ) + r ∈ profileTimeInterval T
  · have hmem' : r ∈ profileTimeInterval T := by simpa using hmem
    simp only [hmem, ite_true]
    have hsum := predictionForceSum_one_eq_zero α χ row lval flow.Φ 0 i j k r Z
    rw [hsum, zero_sub]
    have hprof : profileRieszField α T f
        ((0 : ℝ) + r, position (independentPath flow.Φ 0 r (Z i))) =
        rieszField α f r (position (independentPath flow.Φ 0 r (Z i))) := by
      unfold profileRieszField
      simp only [zero_add, hmem', ite_true]
    rw [hprof]
    have hbound := hCE r hmem' (independentPath flow.Φ 0 r (Z i))
    simpa using hbound
  · simp only [hmem, ite_false]
    simpa using hCE0

lemma predictionRowGoodAt_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (flow : IndependentVlasovFlow α T f)
    {CE C : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField α f t (position z)‖ ≤ CE)
    (hC : CE ≤ C) (row : ScalesRow) (j : Fin 2) (i j₁ j₂ : Fin 1)
    (Z : Config 1) :
    PredictionRowGoodAt C α T f χ row flow 0 1 j i j₁ j₂ Z := by
  intro u hu
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := by
    have hH := signH_one_eq_one' row
    simpa [hH] using hu.2
  have hH := signH_one_eq_one' row
  have hl := predictionRadii_one_eq_one row j
  have hHsum := predictionHSum_one_eq_zero row (predictionRadii row 1 j) flow.Φ 0
    i j₁ j₂ Z
  have hproc : ‖predictionForceProcess α T χ f row flow 0 1
      (predictionRadii row 1 j) i j₁ j₂ u Z‖ ≤ CE * u := by
    unfold predictionForceProcess
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := CE)
      (f := fun r : ℝ => predictionForceIntegrand α T χ f row flow 0 1
        (predictionRadii row 1 j) i j₁ j₂ r Z)
      (fun x hx => by
        rw [Set.uIoc_of_le hu0] at hx
        exact norm_predictionForceIntegrand_one_le flow hCE0 hCE row
          (predictionRadii row 1 j) i j₁ j₂ Z x)
    rw [sub_zero, abs_of_nonneg hu0] at hle
    exact hle
  have hHsum' : predictionHSum row 1 (predictionRadii row 1 j) flow.Φ 0
      i j₁ j₂ Z = 0 := hHsum
  have htarget := predictionTarget_one_eq_one row j
  calc predictionHSum row 1 (predictionRadii row 1 j) flow.Φ 0 i j₁ j₂ Z
        + (signH row 1 / predictionRadii row 1 j) *
          ‖predictionForceProcess α T χ f row flow 0 1 (predictionRadii row 1 j)
            i j₁ j₂ u Z‖
      = (1 : ℝ) * ‖predictionForceProcess α T χ f row flow 0 1
          (predictionRadii row 1 j) i j₁ j₂ u Z‖ := by
        rw [hHsum', hH, hl]
        norm_num
    _ = ‖predictionForceProcess α T χ f row flow 0 1
          (predictionRadii row 1 j) i j₁ j₂ u Z‖ := one_mul _
    _ ≤ CE * u := hproc
    _ ≤ CE * 1 := by gcongr
    _ ≤ C * 1 := by gcongr
    _ = C * predictionTarget row 1 j := by rw [htarget]

lemma predictionGood_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (flow : IndependentVlasovFlow α T f)
    {CE C : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField α f t (position z)‖ ≤ CE)
    (hC : CE ≤ C) (Z : Config 1) :
    PredictionGood C α T f χ flow 0 1 Z := by
  intro r j i j₁ j₂
  exact predictionRowGoodAt_one flow hCE0 hCE hC (signRowOf r) j i j₁ j₂ Z

/-! ## The model with `Delta = 0` and prescribed velocity -/

/-- There exist a genuine `StrongProfile` (at `alpha = 2`), a measurable
`IndependentVlasovFlow`, and a constant `C` independent of the configuration
such that at `N = 1, s = 0` the predicate `PredictionGood C` holds for every
configuration, while at the origin the initial discrepancy
`predictionDelta` vanishes for every prescribed velocity. -/
theorem exists_predictionGood_delta_zero_prescribed_velocity :
    ∃ (f : ℝ → Phase → ℝ) (flow : IndependentVlasovFlow 2 1 f) (C : ℝ),
      StrongProfile 2 1 f ∧
      (∀ C' : ℝ, C ≤ C' → ∀ Z : Config 1,
        PredictionGood C' 2 1 f (fun _ => (0 : ℝ)) flow 0 1 Z) ∧
      (∀ V : Pos, ∃ Z : Config 1,
        velocity (Z 0) = V ∧
        predictionDelta 2 f 0 1 Z 0 = 0) := by
  obtain ⟨f, hf0, hf⟩ := exists_strongProfile_two_with_datum
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  obtain ⟨flow⟩ := RieszChaos.exists_independentVlasovFlow (α := 2) (T := 1) hα hf
  obtain ⟨CE, hCE0, hCE⟩ := hf.toBaseProfile.field_boundedLipschitz.bounded
  refine ⟨f, flow, CE, hf, ?_, ?_⟩
  · intro C' hC' Z
    exact predictionGood_one (χ := fun _ => (0 : ℝ))
      (T := 1) flow hCE0 hCE hC' Z
  · intro V
    let Z : Config 1 := fun _ => ((0 : Pos), V)
    refine ⟨Z, rfl, ?_⟩
    unfold predictionDelta
    have hacc := newtonAccel_one_eq_zero 2 Z 0
    have hfield : rieszField 2 f 0 (position (Z 0)) = 0 := by
      have hpos : position (Z 0) = (0 : Pos) := rfl
      rw [hpos]
      have hsp : spatialDensity f 0 = spExpSpatial := by
        funext x
        simp [spatialDensity, spExpSpatial, hf0]
      unfold rieszField
      simp only [hsp]
      exact rieszField_spExpSpatial_zero_zero 2
    rw [hacc, hfield]
    simp


/-- Explicit non-implication form: there is a genuine `StrongProfile` and
`IndependentVlasovFlow` and a threshold `C₀` such that for every good-event
constant `C ≥ C₀` and every prescribed velocity `V`, some configuration
satisfies `PredictionGood C`, has zero initial discrepancy, and has velocity
`V`.  Thus `PredictionGood` alone forces neither a velocity bound nor a
positive lower bound on `|Delta|`. -/
theorem no_predictionGood_lower_bound_on_velocity_or_delta :
    ∃ (f : ℝ → Phase → ℝ) (flow : IndependentVlasovFlow 2 1 f) (C₀ : ℝ),
      StrongProfile 2 1 f ∧
      ∀ (C : ℝ), C₀ ≤ C → ∀ V : Pos, ∃ Z : Config 1,
        PredictionGood C 2 1 f (fun _ => (0 : ℝ)) flow 0 1 Z ∧
        predictionDelta 2 f 0 1 Z 0 = 0 ∧
        velocity (Z 0) = V := by
  obtain ⟨f, flow, C₀, hf, hgood, hvel⟩ :=
    exists_predictionGood_delta_zero_prescribed_velocity
  refine ⟨f, flow, C₀, hf, ?_⟩
  intro C hC V
  obtain ⟨Z, hZvel, hZΔ⟩ := hvel V
  exact ⟨Z, hgood C hC Z, hZΔ, hZvel⟩

end RieszChaos.ProofsB.S10
