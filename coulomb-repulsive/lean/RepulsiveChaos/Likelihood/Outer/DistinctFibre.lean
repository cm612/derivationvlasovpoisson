module
public import RepulsiveChaos.Likelihood.Outer.DistinctAlgebra
public import RepulsiveChaos.Infra.Product

/-! A07: the conditional signed Bernstein test for a fixed colouring. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

def outerSourceGood {N : ℕ} (I : Finset (Fin N)) (μ : Measure Phase)
    (g U : Phase → Phase → Pos) (D K : ℝ) (Z : Config N) : Prop :=
  ∀ i ∈ I, ‖outerDelta I U Z i‖ ≤ D ∧
    (∑ j ∈ I, outerGram μ g N (Z i) (Z j)) ≤ K

def outerColumnGood {N : ℕ} (g : Phase → Phase → Pos) (R : ℝ) (Z : Config N) : Prop :=
  ∀ j, (∑ i ∈ Finset.univ.erase j, ‖g (Z i) (Z j)‖) ≤ R

theorem outer_sourceGood_measurable {N : ℕ} (I : Finset (Fin N)) (μ : Measure Phase)
    (g U : Phase → Phase → Pos) (D K : ℝ)
    (hU : Measurable (Function.uncurry U)) (hGram : Measurable (Function.uncurry (outerGram μ g N))) :
    MeasurableSet {Z | outerSourceGood I μ g U D K Z} := by
  have he : {Z | outerSourceGood I μ g U D K Z} =
      ⋂ i ∈ I, ({Z : Config N | ‖outerDelta I U Z i‖ ≤ D} ∩
        {Z | (∑ j ∈ I, outerGram μ g N (Z i) (Z j)) ≤ K}) := by
    ext Z; simp [outerSourceGood]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro hi
  have h1 : Measurable (fun Z : Config N => outerDelta I U Z i) := by
    unfold outerDelta
    apply Finset.measurable_sum
    intro j _
    exact hU.comp (show Measurable (fun Z : Config N => (Z i,Z j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have h2 : Measurable (fun Z : Config N => ∑ j ∈ I, outerGram μ g N (Z i) (Z j)) := by
    apply Finset.measurable_sum
    intro j _
    change Measurable ((Function.uncurry (outerGram μ g N)) ∘ fun Z : Config N => (Z i,Z j))
    exact hGram.comp (show Measurable (fun Z : Config N => (Z i,Z j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact (measurableSet_le h1.norm measurable_const).inter (measurableSet_le h2 measurable_const)

theorem outer_columnGood_measurable {N : ℕ} (g : Phase → Phase → Pos) (R : ℝ)
    (hg : Measurable (Function.uncurry g)) :
    MeasurableSet {Z : Config N | outerColumnGood g R Z} := by
  have he : {Z : Config N | outerColumnGood g R Z} =
    ⋂ j, {Z : Config N | (∑ i ∈ Finset.univ.erase j, ‖g (Z i) (Z j)‖) ≤ R} := by ext Z; simp [outerColumnGood]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (Finset.measurable_sum _ fun i _ =>
      (hg.comp (show Measurable (fun Z : Config N => (Z i,Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)) :
        Measurable (fun Z : Config N => g (Z i) (Z j))).norm) measurable_const

theorem outer_sourceGood_mix {N : ℕ} (σ : Fin N → Bool) (μ : Measure Phase)
    (g U : Phase → Phase → Pos) (D K : ℝ) (X Y : Config N) :
    outerSourceGood (outerSource σ) μ g U D K (outerMix σ X Y) ↔
      outerSourceGood (outerSource σ) μ g U D K X := by
  unfold outerSourceGood
  constructor <;> intro h i hi
  · have hI : σ i = false := by simpa [outerSource] using hi
    have hh := h i hi
    rw [outer_delta_mix σ U X Y hI,outer_gram_source_mix σ (outerGram μ g N) X Y hI] at hh
    exact hh
  · have hI : σ i = false := by simpa [outerSource] using hi
    rw [outer_delta_mix σ U X Y hI,outer_gram_source_mix σ (outerGram μ g N) X Y hI]
    exact h i hi

theorem outer_colourSum_measurable {N : ℕ} (σ : Fin N → Bool) (g U : Phase → Phase → Pos)
    (hg : Measurable (Function.uncurry g)) (hU : Measurable (Function.uncurry U)) :
    Measurable (fun Z : Config N => outerColourSum (outerDistinctKernel g U Z) σ) := by
  unfold outerColourSum
  apply Finset.measurable_sum _
  intro i _
  apply Finset.measurable_sum _
  intro j _
  apply Finset.measurable_sum _
  intro k _
  by_cases hc : σ j=true ∧ σ i=false ∧ σ k=false
  · simp only [if_pos hc]
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [outerDistinctKernel,if_pos hd]
      exact (hg.comp (show Measurable (fun Z : Config N => (Z i,Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j))).inner
        (hU.comp (show Measurable (fun Z : Config N => (Z i,Z k)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)))
    · simp only [outerDistinctKernel,if_neg hd]; exact measurable_const
  · simp only [if_neg hc]; exact measurable_const

/-- Transfer the fixed-fibre signed test to a single product sample.
The source-good condition is deliberately required only of the source
marks; the cap condition for the fresh marks is imposed on the tested
sample and does not alter their centering or variance. -/
theorem outer_distinct_fibre_tail {N : ℕ} (hN : 0 < N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] (σ : Fin N → Bool) (g U : Phase → Phase → Pos)
    (hg : Measurable (Function.uncurry g)) (hU : Measurable (Function.uncurry U))
    (hGram : Measurable (Function.uncurry (outerGram μ g N)))
    {b D K R v cap threshold prob : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hcap : ∀ x z, ‖g x z‖ ≤ b) (hzero : ∀ x, ∫ z, g x z ∂μ = 0)
    (hvariance : D^2*((N:ℝ)*K) ≤ v) (hsize : D*R ≤ cap)
    (htail : ∀ F : Fin N → Phase → ℝ,
      (∀ j, Measurable (F j) ∧ Integrable (F j) μ ∧
        Integrable (fun x => (F j x)^2) μ ∧ (∫ x, F j x ∂μ) = 0) →
      (∑ j, ∫ x, (F j x)^2 ∂μ) ≤ v →
      (Measure.pi fun _ : Fin N => μ) {Z | (∀ j, |F j (Z j)| ≤ cap) ∧
        threshold ≤ |∑ j, F j (Z j)|} ≤ ENNReal.ofReal prob) :
    (Measure.pi fun _ : Fin N => μ)
      {Z | outerSourceGood (outerSource σ) μ g U D K Z ∧ outerColumnGood g R Z ∧
        threshold ≤ |outerColourSum (outerDistinctKernel g U Z) σ|} ≤ ENNReal.ofReal prob := by
  let I := outerSource σ
  let Bad : Set (Config N) := {Z | outerSourceGood I μ g U D K Z ∧ outerColumnGood g R Z ∧
        threshold ≤ |outerColourSum (outerDistinctKernel g U Z) σ|}
  have hCm := outer_colourSum_measurable σ g U hg hU
  have hBm : MeasurableSet Bad :=
    (outer_sourceGood_measurable I μ g U D K hU hGram).inter
      ((outer_columnGood_measurable g R hg).inter (measurableSet_le measurable_const hCm.abs))
  change (Measure.pi fun _ : Fin N => μ) Bad ≤ _
  apply outer_colour_fibre_bound μ σ Bad hBm prob
  intro X
  by_cases hX : outerSourceGood I μ g U D K X
  · let d := outerDelta I U X
    have hd (i : Fin N) (hi : i ∈ I) : ‖d i‖ ≤ D := (hX i hi).1
    let xi := outerXi I X g d
    obtain ⟨hxim,hxii,hxiz,hxib⟩ := outer_xi_bounds μ I X g d hg hb hD hcap hzero hd
    have hxii2 : Integrable (fun z => (xi z)^2) μ := by
      have hB (z : Phase) : |xi z| ≤ D*((N:ℝ)*b) := (hxib z).trans
        (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun i _ => hcap (X i) z)).trans
          (by simp only [Finset.sum_const,nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show I.card ≤ N from by simpa using Finset.card_le_univ I)) hb)) hD)
      refine Integrable.of_bound (hxim.pow_const 2).aestronglyMeasurable ((D*((N:ℝ)*b))^2)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (xi z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
    let F : Fin N → Phase → ℝ := fun j z => if σ j then xi z else 0
    have hFi (j : Fin N) : Measurable (F j) ∧ Integrable (F j) μ ∧
        Integrable (fun z => (F j z)^2) μ ∧ (∫ z, F j z ∂μ) = 0 := by
      by_cases hj : σ j = true
      · simp only [F,hj,if_true]; exact ⟨hxim,hxii,hxii2,hxiz⟩
      · simp [F,hj]
    have hvar : (∑ j, ∫ z, (F j z)^2 ∂μ) ≤ v := by
      have hnonneg : 0 ≤ ∫ z, (xi z)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hGsum : (∑ i ∈ I, ∑ j ∈ I, outerGram μ g N (X i) (X j)) ≤ (N:ℝ)*K := by
        calc
          _ ≤ ∑ _i ∈ I, K := Finset.sum_le_sum fun i hi => (hX i hi).2
          _ ≤ _ := by
            simp only [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show I.card ≤ N from by simpa using Finset.card_le_univ I)) hK
      calc
        _ ≤ ∑ _j : Fin N, ∫ z, (xi z)^2 ∂μ := Finset.sum_le_sum fun j _ => by
          by_cases hj : σ j=true <;> simp [F,hj,hnonneg]
        _ = (N:ℝ)*(∫ z, (xi z)^2 ∂μ) := by simp
        _ ≤ D^2*(∑ i ∈ I, ∑ j ∈ I, outerGram μ g N (X i) (X j)) :=
          outer_xi_variance μ I X g d hg hb hD hcap hzero hd hN
        _ ≤ _ := (mul_le_mul_of_nonneg_left hGsum (sq_nonneg _)).trans hvariance
    refine (measure_mono ?_).trans (htail F hFi hvar)
    intro Y hY
    have hY' : outerSourceGood I μ g U D K (outerMix σ X Y) ∧
        outerColumnGood g R (outerMix σ X Y) ∧
        threshold ≤ |outerColourSum (outerDistinctKernel g U (outerMix σ X Y)) σ| := hY
    rw [outer_colourSum_eq_fibre] at hY'
    refine ⟨?_,hY'.2.2⟩
    intro j
    by_cases hj : σ j = true
    · rw [show F j (Y j) = xi (Y j) from by simp [F,hj]]
      refine (hxib _).trans ?_
      have hrows : (∑ i ∈ I, ‖g (X i) (Y j)‖) ≤ R := by
        have hh := hY'.2.1 j
        calc
          _ = ∑ i ∈ I, ‖g (outerMix σ X Y i) (outerMix σ X Y j)‖ := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' : σ i=false := by simpa [I,outerSource] using hi
            simp [outerMix,hi',hj]
          _ ≤ ∑ i ∈ Finset.univ.erase j, ‖g (outerMix σ X Y i) (outerMix σ X Y j)‖ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              have hi' : σ i=false := by simpa [I,outerSource] using hi
              exact Finset.mem_erase.mpr ⟨by intro he; subst he; simp [hj] at hi',Finset.mem_univ _⟩
            · intro i hi hni
              exact norm_nonneg _
          _ ≤ R := hh
      exact (mul_le_mul_of_nonneg_left hrows hD).trans hsize
    · have hnonneg : 0 ≤ cap := by
        -- If there are no sources the cap is still assumed through the
        -- nonnegative row bound on the tested sample.
        have hr : 0 ≤ R := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans (hY'.2.1 j)
        exact (mul_nonneg hD hr).trans hsize
      simp [F,hj,hnonneg]
  · have hempty : {Y : Config N | outerMix σ X Y ∈ Bad} = ∅ := by
      ext Y
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro hY
      exact hX ((outer_sourceGood_mix σ μ g U D K X Y).mp hY.1)
    rw [hempty,measure_empty]
    positivity

end RepulsiveChaos
