module

public import VPFPChaos.Tracking.H1Time.Measurability

/-!
# H1 with a time-dependent drift: uniform bounds over `u ∈ [0, T]`

Uniform bounds on `Tfield (b u)` and on `F_δ` for the time-dependent drift, and a
uniform commutator bound.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Time

open VPFPChaos.Hierarchy VPFPChaos.Tracking.H1 VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- Uniform bound on `Tfield (b u)` over a compact phase set and `u ∈ [0, T]`. -/
theorem trkH1_Tfield_time_norm_bound {T : ℝ}
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbd : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) :
    ∃ MT : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ y ∈ 𝒦, ‖Tfield (b u) y‖ ≤ MT := by
  obtain ⟨Mb, hMb⟩ := hbd 𝒦 h𝒦
  obtain ⟨M, hM⟩ := h𝒦.exists_bound_of_continuousOn continuous_norm.continuousOn
  refine ⟨max (max M 0) (max Mb 0), fun u hu y hy => ?_⟩
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hMb0 : 0 ≤ max Mb 0 := le_max_right _ _
  have hM' : ‖y‖ ≤ max M 0 := by
    have h := hM y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] at h
    exact h.trans (le_max_left _ _)
  have hMb' : ‖b u y‖ ≤ max Mb 0 := (hMb u hu y hy).trans (le_max_left _ _)
  refine (pi_norm_le_iff_of_nonneg (le_trans hM0 (le_max_left _ _))).mpr fun i => ?_
  have hTi : Tfield (b u) y i = ((y i).2, b u y i) := rfl
  rw [hTi, Prod.norm_def]
  have h1 : ‖(y i).2‖ ≤ max M 0 := by
    have h2 : ‖(y i).2‖ ≤ ‖y i‖ := norm_snd_le (y i)
    have h3 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
    linarith
  have h2 : ‖b u y i‖ ≤ max Mb 0 := by
    have h3 : ‖b u y i‖ ≤ ‖b u y‖ := norm_le_pi_norm (b u y) i
    linarith
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

/-- Uniform bound for the first term of `F_δ` over all centres `z`, all times
`u ∈ [0, T]`, and all killing rates bounded by `CW0` in absolute value, for the
time-dependent drift. -/
theorem trkH1_exists_bound_first_term_unif_time {T : ℝ} (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbd : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb)
    {CW0 : ℝ} (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ) :
    ∃ C1 : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ (Wf : (Fin k → Phase) → ℝ), (∀ y, |Wf y| ≤ CW0) →
      ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
      (∀ y, y ∉ 𝒦 → f y = 0) →
      |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
          - Wf y * mollifier δ hδ (z - y)) * f y| ≤ C1 := by
  obtain ⟨MT, hMT⟩ := trkH1_Tfield_time_norm_bound (T := T) b hbd h𝒦
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  obtain ⟨K0, hK0⟩ := exists_bound_mollifier (E := Fin k → Phase) δ hδ
  have hD : ∀ i : Fin k, ∀ j : Fin 3, ∃ K : ℝ, ∀ w : Fin k → Phase,
      ‖fderiv ℝ (fun w' => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w'
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ≤ K :=
    fun i j => exists_bound_second_mollifier δ hδ _ _
  choose KD hKD using hD
  set M2 : ℝ := ∑ i : Fin k, ∑ j : Fin 3, KD i j with hM2
  have hM2' : ∀ w : Fin k → Phase, ‖∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w' => fderiv ℝ
      (mollifier (E := Fin k → Phase) δ hδ) w' (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ≤ M2 := by
    intro w
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Real.norm_eq_abs]
    exact hKD i j w
  have hK1nn : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = K1 * MT + |σ| * M2 + CW0 * K0 := ⟨_, rfl⟩
  refine ⟨volume.real 𝒦 * (K * max Cg 0), fun u hu Wf hWb z f hfm hfb hfs => ?_⟩
  have hpt : ∀ y : Fin k → Phase,
      ‖(genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
          - Wf y * mollifier δ hδ (z - y)) * f y‖
        ≤ 𝒦.indicator (fun _ => K * max Cg 0) y := by
    intro y
    by_cases hy : y ∈ 𝒦
    · rw [Set.indicator_of_mem hy, norm_mul]
      have hgen := genK_shift σ (mollifier_contDiff (E := Fin k → Phase) 2 δ hδ) z y (b u y)
      have ha : ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)
          (fun i => ((y i).2, b u y i))‖ ≤ K1 * MT := by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y))
          (fun i => ((y i).2, b u y i))
        have h2 : ‖(fun i => ((y i).2, b u y i))‖ ≤ MT := hMT u hu y hy
        exact h1.trans (mul_le_mul (hK1 (z - y)) h2 (norm_nonneg _) hK1nn)
      have hb2 : ‖Wf y * mollifier δ hδ (z - y)‖ ≤ CW0 * K0 := by
        rw [norm_mul, Real.norm_eq_abs (Wf y)]
        exact mul_le_mul (hWb y) (hK0 (z - y)) (norm_nonneg _) ((abs_nonneg _).trans (hWb y))
      have hX : ‖(genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
          - Wf y * mollifier δ hδ (z - y))‖ ≤ K := by
        rw [hgen]
        have hS := hM2' (z - y)
        calc ‖(-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)
              (fun i => ((y i).2, b u y i))
              + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) - Wf y * mollifier δ hδ (z - y)‖
            ≤ ‖-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)
              (fun i => ((y i).2, b u y i))
              + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ + ‖Wf y * mollifier δ hδ (z - y)‖ :=
              norm_sub_le _ _
          _ ≤ (‖-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)
              (fun i => ((y i).2, b u y i))‖
              + ‖σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖) + ‖Wf y * mollifier δ hδ (z - y)‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ (K1 * MT + |σ| * M2) + CW0 * K0 := by
              rw [norm_neg, norm_mul, Real.norm_eq_abs σ]
              have hσ := mul_le_mul_of_nonneg_left hS (abs_nonneg σ)
              linarith [ha, hσ, hb2]
          _ = K := hKdef.symm
      have hf' : ‖f y‖ ≤ max Cg 0 := by
        rw [Real.norm_eq_abs]
        exact (hfb y).trans (le_max_left _ _)
      exact mul_le_mul hX hf' (norm_nonneg _) ((norm_nonneg _).trans hX)
    · simp only [hfs y hy, mul_zero, norm_zero, Set.indicator_of_notMem hy, le_refl]
  calc |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
          - Wf y * mollifier δ hδ (z - y)) * f y|
      = ‖∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
          - Wf y * mollifier δ hδ (z - y)) * f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, 𝒦.indicator (fun _ => K * max Cg 0) y :=
        norm_integral_le_of_norm_le (integrable_indicator_const_of_isCompact h𝒦 _)
          (Eventually.of_forall hpt)
    _ = volume.real 𝒦 * (K * max Cg 0) := by
        rw [integral_indicator_const _ h𝒦.measurableSet, smul_eq_mul]

/-- Uniform bound on `F_δ` over all centres `z`, all times `u ∈ [0, T]`, all killing
rates bounded by `CW0`, and all slices `J` with an `L^q` bound (`q ≥ 1`), for the
time-dependent drift. -/
theorem trkH1_exists_bound_Fdel_unif_q_time {q : ℕ} (hq : 1 ≤ q) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos) {T : ℝ}
    (hbd : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb)
    {CW0 : ℝ} (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ)
    (CJ : Fin k → ℝ) (hCJ0 : ∀ i, 0 ≤ CJ i) :
    ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ (Wf : (Fin k → Phase) → ℝ), (∀ y, |Wf y| ≤ CW0) →
      ∀ (J : Fin k → (Fin k → Phase) → Pos),
      (∀ i, ∫⁻ y, (‖J i y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal (CJ i)) →
      ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
        (∀ y, y ∉ 𝒦 → f y = 0) → |Fdel σ (b u) Wf δ hδ f J z| ≤ C := by
  obtain ⟨C1, hC1⟩ := trkH1_exists_bound_first_term_unif_time (k := k) (T := T) σ b hbd
    (CW0 := CW0) δ hδ h𝒦 Cg
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  have hK1' : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  set CL : ℝ := ∑ i : Fin k, ‖linV (k := k) i‖ with hCLdef
  have hCL0 : 0 ≤ CL := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hL : ∀ i : Fin k, ‖linV (k := k) i‖ ≤ CL := fun i =>
    Finset.single_le_sum (f := fun i => ‖linV (k := k) i‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  refine ⟨C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i),
    fun u hu Wf hWb J hJ z f hfm hfb hfs => ?_⟩
  unfold Fdel
  have hA := hC1 u hu Wf hWb z f hfm hfb hfs
  have hB : |∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Real.norm_eq_abs]
    exact trkH1_norm_flux_integral_le hq δ hδ hK1 hK1' hL hCL0 z i (hCJ0 i) (hJ i)
  calc |(∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
            - Wf y * mollifier δ hδ (z - y)) * f y)
          + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b u y)
            - Wf y * mollifier δ hδ (z - y)) * f y|
        + |∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)| :=
          abs_add_le _ _
    _ ≤ C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) :=
          add_le_add hA hB

/-- Uniform bound for the commutator term with the time-dependent transport field,
over all `u` and all data supported in `𝒦`. -/
theorem trkH1_comm_bound_time (δ : ℝ) (hδ : 0 < δ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos) {L : ℝ} (hL : 0 ≤ L)
    (hTL : ∀ u y z, ‖Tfield (b u) y - Tfield (b u) z‖ ≤ L * ‖y - z‖)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {Cg : ℝ} :
    ∃ C : ℝ, ∀ u : ℝ, ∀ (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
      (∀ y, y ∉ 𝒦 → f y = 0) → ∀ z, |commK δ hδ (Tfield (b u)) f z| ≤ C := by
  obtain ⟨Mφ, hMφ⟩ : ∃ Mφ : ℝ, ∀ w, ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w‖ ≤ Mφ := by
    obtain ⟨C, hC⟩ := ((mollifier_contDiff (E := Fin k → Phase) 1 δ hδ).continuous_fderiv
      (by norm_num)).bounded_above_of_compact_support
      ((mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).fderiv ℝ)
    exact ⟨C, fun w => hC w⟩
  refine ⟨volume.real 𝒦 * (Cg * (Mφ * L * δ)), fun u f hfm hfb hfs z => ?_⟩
  have hC0 : 0 ≤ Cg := (abs_nonneg _).trans (hfb 0)
  have hpt : ∀ y, ‖f y * fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)
      (Tfield (b u) y - Tfield (b u) z)‖
      ≤ 𝒦.indicator (fun _ => Cg * (Mφ * L * δ)) y := by
    intro y
    by_cases hy : y ∈ 𝒦
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs]
      have hK := norm_commKernel_le δ hδ hL (hTL u) hMφ z y
      exact mul_le_mul (hfb y) (by simpa using hK) (norm_nonneg _) hC0
    · rw [hfs y hy, indicator_of_notMem hy]
      simp
  have hint : Integrable (𝒦.indicator (fun _ => Cg * (Mφ * L * δ))) volume :=
    (integrableOn_const (μ := volume) (s := 𝒦) h𝒦.measure_lt_top.ne).integrable_indicator
      h𝒦.measurableSet
  unfold commK
  rw [← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
  rw [integral_indicator_const _ h𝒦.measurableSet, smul_eq_mul] at hb
  exact hb

end VPFPChaos.Tracking.H1Time
