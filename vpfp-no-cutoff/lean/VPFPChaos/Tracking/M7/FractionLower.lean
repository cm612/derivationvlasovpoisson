module

public import VPFPChaos.Tracking.M7.FractionBasic

/-!
# Block L (m7): symmetrisation over labels and the fraction argument

The tag-`0` lower bound is transported to every label by permutation invariance of the
product measure, and then converted by a Markov/first-moment argument into a positive
probability that a fixed fraction of labels has large force error.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal

/-- **Fraction lower bound.** A positive fraction of labels has tagged force error at
least `t` with probability at least `D/2`, where `D = (n+1)/2 · (1/(500 R³)) r³`. -/
theorem trkM7_fraction_lower {T C₀ m κ ν : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    {n : ℕ} {R r t A₁ A₂ pmax : ℝ}
    (hR : 1 ≤ R)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcube : ENNReal.ofReal (1 / 2) ≤ (trkL_spatialMeasure fIn) (trkL_cube R))
    (hA₁def : A₁ = trkL_spatialConst C₀ κ * (8 * Real.pi * r))
    (hA₂def : A₂ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r))
    (hpmax_def : pmax = trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3)
    (hpmax1 : pmax ≤ 1)
    (ht : 0 < t)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C₀ ≤ r ^ (-2 : ℝ))
    (hgap : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁))
    (hsmall : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C₀ ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁)) ^ 2) ≤ 1 / 2) :
    ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) ≤
      (Measure.pi fun _ : Fin (n + 2) => trkL_spatialMeasure fIn)
        {c | (((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) * t ≤
          (((n + 2 : ℕ) : ℝ)⁻¹) * ∑ i : Fin (n + 2),
            ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
              (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
                kC (c i - c j)) - E 0 (c i)‖} := by
  classical
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμdef
  set E0 : Pos → Pos := fun x => E 0 x with hE0def
  have hE0meas : Measurable E0 := trkM7_E0_measurable hT hdata
  set N : ℕ := n + 2 with hNdef
  set NN : ℝ := ((n + 2 : ℕ) : ℝ) with hNNdef
  have hNNpos : 0 < NN := by rw [hNNdef]; positivity
  set νN : Measure (Fin (n + 2) → Pos) := Measure.pi fun _ : Fin (n + 2) => μ with hνNdef
  have : IsProbabilityMeasure νN := by rw [hνNdef]; infer_instance
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 2 * ((1 / (500 * R ^ 3)) * r ^ 3) with hDdef
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hDt : 0 < D := by rw [hDdef]; positivity
  set q : ℝ := D / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  set qe : ℝ := q * t with hqedef
  -- tag-0 lower bound and symmetry to every label
  have htag0 : ENNReal.ofReal D ≤ νN (trkM7_tag0Set (n := n) R r t E0) := by
    have h := trkM7_tag0Set_lower (T := T) (C₀ := C₀) (m := m) (κ := κ) (ν := ν) hT hC₀ hm
      hκ hdata hR hr0 hr1 hcube hA₁def hA₂def hpmax_def hpmax1 ht hnum hgap hsmall
    simpa [D, hDdef, μ, E0] using h
  have htag_i : ∀ i : Fin (n + 2),
      ENNReal.ofReal D ≤ νN (trkM7_tagSet (n := n) R r t E0 i) := by
    intro i
    have h1 : νN (trkM7_tagSet (n := n) R r t E0 i)
        = νN (trkM7_tag0Set (n := n) R r t E0) := by
      rw [trkM7_tagSet_measure_eq (μ := μ) hE0meas i,
        trkM7_tagSet_zero_eq (n := n) R r t E0]
    rw [h1]
    exact htag0
  have hmeas_tag : ∀ i : Fin (n + 2),
      MeasurableSet (trkM7_tagSet (n := n) R r t E0 i) := fun i =>
    trkM7_tagSet_measurable hE0meas i
  -- the fraction function
  let f : (Fin (n + 2) → Pos) → ℝ := fun c =>
    NN⁻¹ * ∑ i : Fin (n + 2),
      if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0
  have hf_meas : Measurable f := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    exact Measurable.ite (hmeas_tag i) measurable_const measurable_const
  have hf_nonneg : ∀ c, 0 ≤ f c := by
    intro c
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    by_cases h : c ∈ trkM7_tagSet (n := n) R r t E0 i <;> simp [h]
  have hf_le_one : ∀ c, f c ≤ 1 := by
    intro c
    have hsum : ∑ i : Fin (n + 2),
        (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0) ≤ (n + 2 : ℕ) := by
      calc ∑ i : Fin (n + 2),
            (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin (n + 2), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = ((n + 2 : ℕ) : ℝ) := by simp
    calc f c = NN⁻¹ * ∑ i : Fin (n + 2),
            (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0) := rfl
      _ ≤ NN⁻¹ * NN := by
          rw [hNNdef]
          exact mul_le_mul_of_nonneg_left (by simpa using hsum) (by positivity)
      _ = 1 := by field_simp
  have hf_int : Integrable f νN := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards with c
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg c)]
    exact hf_le_one c
  -- mean of the fraction
  have hind_int : ∀ i : Fin (n + 2),
      Integrable (fun c : Fin (n + 2) → Pos =>
        if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0) νN := by
    intro i
    have h_eq : (fun c : Fin (n + 2) → Pos =>
        if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0)
        = (trkM7_tagSet (n := n) R r t E0 i).indicator (fun _ => (1 : ℝ)) := by
      funext c; simp [Set.indicator]
    rw [h_eq]
    exact Integrable.indicator (integrable_const (1 : ℝ)) (hmeas_tag i)
  have hf_mean : D ≤ ∫ c, f c ∂νN := by
    have hf_eq : ∫ c, f c ∂νN
        = NN⁻¹ * ∑ i : Fin (n + 2),
            νN.real (trkM7_tagSet (n := n) R r t E0 i) := by
      simp only [f]
      rw [integral_const_mul]
      congr 1
      rw [integral_finsetSum _ (fun i _ => hind_int i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h_eq : (fun c : Fin (n + 2) → Pos =>
          if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0)
          = (trkM7_tagSet (n := n) R r t E0 i).indicator (fun _ => (1 : ℝ)) := by
        funext c; simp [Set.indicator]
      rw [h_eq, integral_indicator (hmeas_tag i), setIntegral_const, smul_eq_mul, mul_one]
    rw [hf_eq]
    have hsum_lower : ∑ i : Fin (n + 2),
        νN.real (trkM7_tagSet (n := n) R r t E0 i) ≥ ∑ _i : Fin (n + 2), D := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle := ENNReal.toReal_mono (measure_ne_top νN _) (htag_i i)
      simpa [measureReal_def, ENNReal.toReal_ofReal hD0] using hle
    have hsum_eq : ∑ _i : Fin (n + 2), D = ((n + 2 : ℕ) : ℝ) * D := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc D = NN⁻¹ * (((n + 2 : ℕ) : ℝ) * D) := by
          rw [hNNdef]; field_simp
      _ = NN⁻¹ * ∑ _i : Fin (n + 2), D := by rw [hsum_eq]
      _ ≤ NN⁻¹ * ∑ i : Fin (n + 2),
            νN.real (trkM7_tagSet (n := n) R r t E0 i) := by
          refine mul_le_mul_of_nonneg_left hsum_lower (by positivity)
  -- rough tail bound from the first moment
  let S : Set (Fin (n + 2) → Pos) := {c | q ≤ f c}
  have hS_meas : MeasurableSet S := hf_meas measurableSet_Ici
  have hS_lower : ENNReal.ofReal q ≤ νN S := by
    -- split the integral at `S`
    have hsplit : ∫ c, f c ∂νN = ∫ c in S, f c ∂νN + ∫ c in Sᶜ, f c ∂νN := by
      rw [← integral_add_compl hS_meas hf_int]
    have hSint : ∫ c in S, f c ∂νN ≤ νN.real S := by
      calc ∫ c in S, f c ∂νN ≤ ∫ c in S, (1 : ℝ) ∂νN := by
            refine integral_mono_ae (hf_int.integrableOn)
              (integrableOn_const (by simp [measure_ne_top νN S])) ?_
            filter_upwards with c
            exact hf_le_one c
        _ = νN.real S := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hSc_nonpos : ∫ c in Sᶜ, f c ∂νN ≤ q := by
      calc ∫ c in Sᶜ, f c ∂νN ≤ ∫ c in Sᶜ, q ∂νN := by
            refine integral_mono_ae (hf_int.integrableOn)
              (integrableOn_const (by simp [measure_ne_top νN Sᶜ])) ?_
            filter_upwards [ae_restrict_mem hS_meas.compl] with c hcS
            have hc : c ∉ S := hcS
            have : f c < q := by simpa [S] using hc
            exact le_of_lt this
        _ = q * νN.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ q * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hq0.le
            exact measureReal_le_one
        _ = q := mul_one q
    have hreal : q ≤ νN.real S := by
      rw [hsplit] at hf_mean
      have : D - q ≤ νN.real S := by linarith
      rw [hqdef] at this ⊢
      linarith
    have hfin : νN S ≠ ⊤ := measure_ne_top νN S
    calc ENNReal.ofReal q ≤ ENNReal.ofReal (νN.real S) := ENNReal.ofReal_le_ofReal hreal
      _ = νN S := by rw [measureReal_def, ENNReal.ofReal_toReal hfin]
  -- from a fraction to the average error
  have hsub : S ⊆ {c : Fin (n + 2) → Pos |
      qe ≤ NN⁻¹ * ∑ i : Fin (n + 2),
        ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
          kC (c i - c j)) - E0 (c i)‖} := by
    intro c hc
    have hfc : q ≤ f c := hc
    have hpt : ∀ i : Fin (n + 2),
        (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0)
          ≤ ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
              kC (c i - c j)) - E0 (c i)‖ / t := by
      intro i
      by_cases hmem : c ∈ trkM7_tagSet (n := n) R r t E0 i
      · rw [if_pos hmem, le_div_iff₀ ht, one_mul]
        have herr := hmem.2.2
        simpa [NN, hNNdef] using herr
      · rw [if_neg hmem]
        exact div_nonneg (norm_nonneg _) ht.le
    have hsum_le : ∑ i : Fin (n + 2),
        (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0)
        ≤ (∑ i : Fin (n + 2),
          ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
            kC (c i - c j)) - E0 (c i)‖) / t := by
      calc ∑ i : Fin (n + 2),
            (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0)
          ≤ ∑ i : Fin (n + 2),
              ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
                kC (c i - c j)) - E0 (c i)‖ / t :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : Fin (n + 2),
              ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
                kC (c i - c j)) - E0 (c i)‖) / t := by
            rw [Finset.sum_div]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ NN⁻¹)
    have hfc' : q ≤ NN⁻¹ * (∑ i : Fin (n + 2),
          ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
            kC (c i - c j)) - E0 (c i)‖) / t := by
      calc q ≤ f c := hfc
        _ = NN⁻¹ * ∑ i : Fin (n + 2),
              (if c ∈ trkM7_tagSet (n := n) R r t E0 i then (1 : ℝ) else 0) := rfl
        _ ≤ NN⁻¹ * ((∑ i : Fin (n + 2),
              ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
                kC (c i - c j)) - E0 (c i)‖) / t) := hmul
        _ = NN⁻¹ * (∑ i : Fin (n + 2),
              ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
                kC (c i - c j)) - E0 (c i)‖) / t := by ring
    have := (le_div_iff₀ ht).mp hfc'
    simpa [qe, hqedef] using this
  calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3))
      = ENNReal.ofReal q := by rw [hqdef, hDdef]; congr 1; ring
    _ ≤ νN S := hS_lower
    _ ≤ νN {c : Fin (n + 2) → Pos |
          (((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) * t ≤
            NN⁻¹ * ∑ i : Fin (n + 2),
              ‖NN⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
                kC (c i - c j)) - E 0 (c i)‖} := by
        refine measure_mono ?_
        intro c hc
        rw [show (((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) * t
            = qe by rw [hqedef, hqdef, hDdef]; ring]
        simpa [E0] using hsub hc

end VPFPChaos.Tracking.M7
