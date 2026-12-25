module

public import RieszChaos.ProofsB.S3.GoodMeasure
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S7.S7Core
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurability of the good event `PredictionGood`

This file proves the measurability of `PredictionRowGoodAt`, of its finite
intersection `PredictionGood`, and of the fibre preimage `fiberGood`.

The only analytic input is the continuity in the offset `u` of the integrated
force `predictionForceProcess`, proved here from the joint `C¹` hypothesis in
`IsVlasovCharacteristicFamily` and `C2Profile` for the Riesz field.  The
`∀ u ∈ [0,h]` clause is then reduced to rational `u` by density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Rational-density reduction -/

/-- Between any two distinct reals there is a rational number in a given
open interval around `u`, inside `Icc a b`, whenever `a < b` and `u ∈ Icc a b`. -/
lemma exists_rat_mem_Icc_dist_lt
    {a b u δ : ℝ} (hab : a < b) (hu : u ∈ Set.Icc a b) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Icc a b ∧ |(q : ℝ) - u| < δ := by
  rcases hu with ⟨hua, hub⟩
  rcases lt_or_eq_of_le hua with hlt | heq
  · -- interior/right-endpoint case: choose `q` just below `u`
    let L : ℝ := max a (u - δ)
    have hL_lt : L < u := max_lt hlt (sub_lt_self u hδ)
    obtain ⟨q, hLq, hqu⟩ := exists_rat_btwn hL_lt
    refine ⟨q, ?_, ?_⟩
    · constructor
      · exact le_trans (le_max_left a (u - δ)) hLq.le
      · exact le_trans hqu.le hub
    · have hq_gt : u - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right a (u - δ)) hLq
      have hq_lt : (q : ℝ) < u := hqu
      rw [abs_of_neg (sub_neg.mpr hq_lt)]
      linarith
  · -- left endpoint case: choose `q` just above `a = u`
    have hu_eq : u = a := heq.symm
    let R : ℝ := min b (a + δ)
    have hR_gt : a < R := lt_min hab (lt_add_of_pos_right a hδ)
    obtain ⟨q, haq, hqR⟩ := exists_rat_btwn hR_gt
    refine ⟨q, ?_, ?_⟩
    · constructor
      · exact haq.le
      · exact le_trans hqR.le (min_le_left b (a + δ))
    · have hq_lt : (q : ℝ) < a + δ := lt_of_lt_of_le hqR (min_le_right b (a + δ))
      have hq_gt : a < (q : ℝ) := haq
      have hq_nonneg : 0 ≤ (q : ℝ) - u := by
        rw [hu_eq]
        linarith
      have hq_sub : (q : ℝ) - u < δ := by
        rw [hu_eq]
        linarith
      rwa [abs_of_nonneg hq_nonneg]

/-- Rational-density reduction for a family of scalar functions continuous in
the parameter `u` on `Icc a b`: the universal inequality on `Icc a b` is
equivalent to the same inequality on the rational parameters. -/
lemma measurableSet_forall_Icc_of_continuousOn
    {X : Type*} [MeasurableSpace X] {a b c : ℝ} {F : ℝ → X → ℝ}
    (hab : a < b)
    (hcont : ∀ x : X, ContinuousOn (fun u : ℝ => F u x) (Set.Icc a b))
    (hmeas : ∀ q : ℚ, MeasurableSet {x : X | F (q : ℝ) x ≤ c}) :
    MeasurableSet {x : X | ∀ u ∈ Set.Icc a b, F u x ≤ c} := by
  let S : ℚ → Set X := fun q =>
    {x : X | (q : ℝ) ∈ Set.Icc a b → F (q : ℝ) x ≤ c}
  have hS : ∀ q : ℚ, MeasurableSet (S q) := by
    intro q
    by_cases hq : (q : ℝ) ∈ Set.Icc a b
    · have hEq : S q = {x : X | F (q : ℝ) x ≤ c} := by
        ext x
        simp only [S, Set.mem_ofPred_eq, hq, true_implies]
      rw [hEq]
      exact hmeas q
    · have hEq : S q = Set.univ := by
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun h => (hq h).elim
      rw [hEq]
      exact MeasurableSet.univ
  have hInter : MeasurableSet (⋂ q : ℚ, S q) :=
    MeasurableSet.iInter hS
  have hEq : {x : X | ∀ u ∈ Set.Icc a b, F u x ≤ c} = ⋂ q : ℚ, S q := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, S]
    constructor
    · intro h q hq
      exact h (q : ℝ) hq
    · intro h u hu
      by_contra hgt
      push Not at hgt
      have hε : 0 < F u x - c := sub_pos.mpr hgt
      have hcu : ContinuousWithinAt (fun v : ℝ => F v x) (Set.Icc a b) u :=
        hcont x u hu
      obtain ⟨δ, hδ, hnear⟩ :=
        (Metric.continuousWithinAt_iff.mp hcu) (F u x - c) hε
      obtain ⟨q, hqmem, hqdist⟩ :=
        exists_rat_mem_Icc_dist_lt hab hu hδ
      have hdist := hnear hqmem hqdist
      rw [Real.dist_eq] at hdist
      have hlt : |F (q : ℝ) x - F u x| < F u x - c := hdist
      have hle := (abs_lt.mp hlt).1
      have hqle := h q hqmem
      linarith
  rw [hEq]
  exact hInter

/-! ## Continuity of the integrated force in the offset -/

/-- For fixed configuration, the force integrand is continuous in the offset
on `[0, signH row N]`, provided `s ∈ [0,T]`. -/
lemma continuousOn_predictionForceIntegrand_fixed
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hhle : signH row N ≤ 1 := signH_le_one hrow hN
  have hsub : Set.Icc (0 : ℝ) (signH row N) ⊆
      (fun u : ℝ => s + u) ⁻¹' profileTimeInterval T := by
    intro r hr
    exact s_add_mem_profileTimeInterval hs ⟨hr.1, hr.2.trans hhle⟩
  have hsum : ContinuousOn (fun u : ℝ =>
      predictionForceSum α χ row N lval flow.Φ s i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hterm : ∀ l ∈ predictionOmitIndex (N := N) i j k,
        ContinuousOn (fun u : ℝ =>
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s u (Z i) (Z l)))
            (velocity (independentRel flow.Φ s u (Z i) (Z l))))
          (Set.Icc (0 : ℝ) (signH row N)) := by
      intro l _
      have hrel := (continuousOn_independentRel_u flow.characteristic hf.hT
        (profileTimeInterval_subset hs) (Z i) (Z l)).mono hsub
      have hpair : ContinuousOn (fun u : ℝ =>
          (position (independentRel flow.Φ s u (Z i) (Z l)),
           velocity (independentRel flow.Φ s u (Z i) (Z l))))
          (Set.Icc (0 : ℝ) (signH row N)) :=
        (continuous_fst.comp_continuousOn hrel).prodMk
          (continuous_snd.comp_continuousOn hrel)
      exact (continuous_predictionQ (α := α) hχ row N lval).comp_continuousOn hpair
    have hsum0 : ContinuousOn (fun u : ℝ =>
        ∑ l ∈ predictionOmitIndex (N := N) i j k,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s u (Z i) (Z l)))
            (velocity (independentRel flow.Φ s u (Z i) (Z l))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      continuousOn_finsetSum (predictionOmitIndex (N := N) i j k) hterm
    have hsm : ContinuousOn (fun u : ℝ => (1 / (N : ℝ)) •
        ∑ l ∈ predictionOmitIndex (N := N) i j k,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s u (Z i) (Z l)))
            (velocity (independentRel flow.Φ s u (Z i) (Z l))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      hsum0.const_smul (1 / (N : ℝ))
    simpa only [predictionForceSum] using hsm
  have hfield : ContinuousOn (fun u : ℝ =>
      profileRieszField α T f
        (s + u, position (independentPath flow.Φ s u (Z i))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hpath := (continuousOn_independentPath_u flow.characteristic hf.hT
      (profileTimeInterval_subset hs) (Z i)).mono hsub
    have hpos : ContinuousOn (fun u : ℝ =>
        (s + u, position (independentPath flow.Φ s u (Z i))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      ((continuous_const.add continuous_id).continuousOn).prodMk
        (continuous_fst.comp_continuousOn hpath)
    have hfield0 : ContinuousOn (fun u : ℝ =>
        rieszField α f (s + u)
          (position (independentPath flow.Φ s u (Z i))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      (rieszField_continuousOn hα hf).comp hpos
        (fun u hu => ⟨hsub hu, Set.mem_univ _⟩)
    refine hfield0.congr ?_
    intro u hu
    classical
    have hmem : s + u ∈ profileTimeInterval T := hsub hu
    simp only [profileRieszField]
    exact ite_eq_left hmem
  have hsubf := hsum.sub hfield
  refine hsubf.congr ?_
  intro u hu
  have hmem : s + u ∈ profileTimeInterval T := hsub hu
  simp [predictionForceIntegrand, hmem]

/-- For fixed configuration and `s ∈ [0,T]`, the integrated force process is
continuous in the offset `u` on `[0, signH row N]`. -/
lemma continuousOn_predictionForceProcess_fixed
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u : ℝ =>
      predictionForceProcess α T χ f row flow s N lval i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hcont := continuousOn_predictionForceIntegrand_fixed hα hf hχ row hrow
    flow hN hs lval i j k Z
  have hInt : IntegrableOn (fun r : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) volume :=
    hcont.integrableOn_Icc
  have huIcc : Set.uIcc (0 : ℝ) (signH row N) =
      Set.Icc (0 : ℝ) (signH row N) :=
    Set.uIcc_of_le (signH_pos row hN).le
  have hIntU : IntegrableOn (fun r : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z)
      (Set.uIcc (0 : ℝ) (signH row N)) volume := by
    rwa [huIcc]
  have hprim := intervalIntegral.continuousOn_primitive_interval hIntU
  rw [huIcc] at hprim
  simpa [predictionForceProcess] using hprim

/-! ## Measurability of the one-row good event -/

/-- `PredictionRowGoodAt` is a measurable event for every fixed row, radius,
centre and omitted pair.  The universal bound over `u ∈ [0, signH]` is reduced
to rational `u` using `continuousOn_predictionForceProcess_fixed`. -/
lemma measurableSet_predictionRowGoodAt
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin 2) (i j₁ j₂ : Fin N) :
    MeasurableSet {Z : Config N |
      PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z} := by
  let lval : ℝ := predictionRadii row N j
  let target : ℝ := C * predictionTarget row N j
  let F : ℝ → Config N → ℝ := fun u Z =>
    predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
      (signH row N / lval) *
        ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖
  have hpos : 0 < signH row N := signH_pos row hN
  have hcont : ∀ Z : Config N, ContinuousOn (fun u : ℝ => F u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
    intro Z
    have hproc := continuousOn_predictionForceProcess_fixed
      (α := α) (T := T) (f := f) hα hf hχ row hrow flow hN hs lval i j₁ j₂ Z
    have hnorm : ContinuousOn (fun u : ℝ =>
        ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖)
        (Set.Icc (0 : ℝ) (signH row N)) :=
      hproc.norm
    have hmul : ContinuousOn (fun u : ℝ =>
        (signH row N / lval) *
          ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖)
        (Set.Icc (0 : ℝ) (signH row N)) :=
      continuousOn_const.mul hnorm
    exact continuousOn_const.add hmul
  have hmeas : ∀ q : ℚ, MeasurableSet {Z : Config N | F (q : ℝ) Z ≤ target} := by
    intro q
    have hH : Measurable (fun Z : Config N =>
        predictionHSum row N lval flow.Φ s i j₁ j₂ Z) :=
      measurable_predictionHSum row N lval flow s i j₁ j₂
    have hPjoint : Measurable (fun p : ℝ × Config N =>
        predictionForceProcess α T χ f row flow s N lval i j₁ j₂ p.1 p.2) :=
      measurable_predictionForceProcess hα hf hχ row flow s N lval i j₁ j₂
    let G : ℝ × Config N → Pos := fun p =>
      predictionForceProcess α T χ f row flow s N lval i j₁ j₂ p.1 p.2
    have hG : Measurable G := hPjoint
    have hPq : Measurable (fun Z : Config N =>
        predictionForceProcess α T χ f row flow s N lval i j₁ j₂ (q : ℝ) Z) := by
      have hconst : Measurable (fun _ : Config N => (q : ℝ)) := measurable_const
      have hmap : Measurable (fun Z : Config N => ((q : ℝ), Z)) :=
        hconst.prodMk measurable_id
      have hGq : Measurable (G ∘ fun Z : Config N => ((q : ℝ), Z)) :=
        hG.comp hmap
      simpa only [Function.comp_def, G] using hGq
    have hFq : Measurable (fun Z : Config N => F (q : ℝ) Z) := by
      change Measurable (fun Z : Config N =>
        predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
          (signH row N / lval) *
            ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ (q : ℝ) Z‖)
      have hscale : Measurable (fun _ : Config N => signH row N / lval) :=
        measurable_const
      exact hH.add (hscale.mul hPq.norm)
    have htarget : Measurable (fun _ : Config N => target) := measurable_const
    exact measurableSet_le hFq htarget
  have hset := measurableSet_forall_Icc_of_continuousOn
    (a := (0 : ℝ)) (b := signH row N) (c := target) (F := F)
    hpos hcont hmeas
  have hEq : {Z : Config N |
        PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z} =
      {Z : Config N | ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), F u Z ≤ target} := by
    ext Z
    simp [PredictionRowGoodAt, F, lval, target]
  rw [hEq]
  exact hset

/-! ## Measurability of the full good event -/

/-- `PredictionGood` is the finite intersection over both rows, both radii and
all omitted pairs of the row events. -/
lemma measurableSet_predictionGood
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    MeasurableSet {Z : Config N | PredictionGood C α T f χ flow s N Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hEq : {Z : Config 0 | PredictionGood C α T f χ flow s 0 Z} = Set.univ := by
      ext Z
      simp [PredictionGood]
    rw [hEq]
    exact MeasurableSet.univ
  · have hrow_meas : ∀ (r j : Fin 2) (i j₁ j₂ : Fin N),
        MeasurableSet {Z : Config N |
          PredictionRowGoodAt C α T f χ (signRowOf r) flow s N j i j₁ j₂ Z} := by
      intro r j i j₁ j₂
      have hrow : IsSignScaleRow (signRowOf r) :=
        isSignScaleRow_iff_exists.mpr ⟨r, rfl⟩
      exact measurableSet_predictionRowGoodAt C hα hf hχ (signRowOf r) hrow
        flow hs hN j i j₁ j₂
    let Tset : (r : Fin 2) → (j : Fin 2) → (i : Fin N) → (j₁ : Fin N) →
        (j₂ : Fin N) → Set (Config N) := fun r j i j₁ j₂ =>
      {Z : Config N |
        PredictionRowGoodAt C α T f χ (signRowOf r) flow s N j i j₁ j₂ Z}
    have hInter : MeasurableSet
        (⋂ (r : Fin 2), ⋂ (j : Fin 2), ⋂ (i : Fin N), ⋂ (j₁ : Fin N),
          ⋂ (j₂ : Fin N), Tset r j i j₁ j₂) := by
      refine MeasurableSet.iInter ?_
      intro r
      refine MeasurableSet.iInter ?_
      intro j
      refine MeasurableSet.iInter ?_
      intro i
      refine MeasurableSet.iInter ?_
      intro j₁
      refine MeasurableSet.iInter ?_
      intro j₂
      exact hrow_meas r j i j₁ j₂
    have hEq : {Z : Config N | PredictionGood C α T f χ flow s N Z} =
        ⋂ (r : Fin 2), ⋂ (j : Fin 2), ⋂ (i : Fin N), ⋂ (j₁ : Fin N),
          ⋂ (j₂ : Fin N), Tset r j i j₁ j₂ := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, PredictionGood, Tset]
    rw [hEq]
    exact hInter

/-! ## Measurability of the fibre preimage `fiberGood` -/

/-- `fiberGood` is the preimage of `PredictionGood` under the measurable map
`z ↦ Function.update Z j z`. -/
lemma measurableSet_fiberGood
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (Z : Config N)
    (hgood : MeasurableSet {W : Config N |
      PredictionGood 1 α T f χ flow s N W}) :
    MeasurableSet {z : Phase |
      S7.fiberGood α T f χ row flow n s N i j Z z} := by
  have hEq : {z : Phase | S7.fiberGood α T f χ row flow n s N i j Z z} =
      (Function.update Z j) ⁻¹'
        {W : Config N | PredictionGood 1 α T f χ flow s N W} := rfl
  rw [hEq]
  exact hgood.preimage (measurable_update Z)

/-- The `S5FiberInput.measurable_good` field under the profile hypotheses
already used for the global good event. -/
lemma measurableSet_fiberGood_of_profile
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {n : ℕ} {N : ℕ}
    {i j : Fin N} (Z : Config N) :
    MeasurableSet {z : Phase |
      S7.fiberGood α T f χ row flow n s N i j Z z} :=
  measurableSet_fiberGood Z
    (measurableSet_predictionGood 1 hα hf hχ flow hs N)

end RieszChaos.ProofsB
