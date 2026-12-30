module

public import RieszChaos.ProofsB.SoftReverse.SofMod
public import RieszChaos.ProofsB.SoftReverse.SofSlut
public import RieszChaos.ProofsB.SoftReverse.SofInput
public import RieszChaos.ProofsB.SoftReverse.SofPath
public import RieszChaos.Soft.Conclusion
public import RieszChaos.ProofsB.Lead.PthMain
public import RieszChaos.ProofsB.Lead.GauFdd

/-! # `sof_process_limit`: joint limit of the scaled log-likelihood and the initial layer

Assembly: the two exact paths are split into pair average, mean and remainder; the
fluctuations converge finite-dimensionally (`sof_fdd`), the remainder is small in
probability (`sof_slutsky`), and the moduli come from `sof_mod_gen`; the joint limit is
`pth_joint_process`. -/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

/-- Division of the kernel by a constant commutes with the pair average. -/
lemma sof_pka_div {N : ℕ} (P : Phase → Phase → ℝ) (c : ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => P x y / c) Z = pairKernelAverage P Z / c := by
  unfold pairKernelAverage
  have h : ∀ i j : Fin N, (if i < j then P (Z i) (Z j) / c else 0)
      = (if i < j then P (Z i) (Z j) else 0) / c := by
    intro i j
    split_ifs <;> simp
  simp only [h, ← Finset.sum_div]
  ring

/-- A deterministic term bounded by `c √ℓ` gives `x/√ℓ` bounded by `c`. -/
lemma sof_sh_small {x c ℓ : ℝ} (hℓ : 0 < ℓ) (h : |x| ≤ c * Real.sqrt ℓ) :
    |x / Real.sqrt ℓ| ≤ c := by
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓ
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  linarith

/-- **Joint limit of the scaled log-likelihood and the initial-layer likelihood.** -/
theorem sof_process_limit {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (T : ℝ) (hT : 0 < T) (hTT0 : T ≤ T0)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N))
    (hin : SofForwardInput h T S) (M : ℝ) (hM : 0 < M)
    (L : SoftGaussianLimit (softBeta f) (softKappa f) T M) :
    SoftProcessLimitConclusion h T M S hS L := by
  unfold SoftProcessLimitConclusion
  obtain ⟨C, hC1, N₀, hN₀, A, a, hmeas, hsymm, hcent, -, -, hbound, hrow, hcov, hquart,
    hmean, hcA, hca, hfour, hrem⟩ := hin.bounds
  have hC0 : 0 ≤ C := by linarith
  have hσ0 : 0 < σ := h.hσ0
  have hσ2 : σ < 1 / 2 := by linarith [h.hσ]
  have hT0 : 0 < T0 := h.hT0
  have hf : SoftProfileCoulomb T0 f := h.limitingLegacy
  have hβ : ContinuousOn (softBeta f) (softTimeInterval T0) := continuousOn_softBeta hf
  have hℓ := tendsto_softLogScale_atTop hσ0
  have hpos : ∀ n, N₀ ≤ n → 0 < softLogScale σ n := fun n hn => softLogScale_pos hσ0 (by omega)
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < softLogScale σ n :=
    (eventually_ge_atTop N₀).mono fun n hn => hpos n hn
  have hMT : ∀ᶠ n : ℕ in atTop, M / softLogScale σ n ≤ T :=
    ((tendsto_order.1 (tendsto_const_nhds.div_atTop hℓ)).2 T hT).mono fun n hn => hn.le
  have hgoodEv : ∀ᶠ n : ℕ in atTop, 0 < softLogScale σ n ∧ M / softLogScale σ n ≤ T0 :=
    (hpos_ev.and hMT).mono fun n hn => ⟨hn.1, hn.2.trans hTT0⟩
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  letI hP : ∀ n : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => softInitialProductLaw_isProbability h n
  -- log-regularity and measurability of the exact paths
  have hfinC : Continuous (fun z : Phase => Real.log (f 0 z)) :=
    sof_log_cont (contDiffOn_log_limiting h (le_refl T0)) ⟨le_rfl, hT0.le⟩
  have hfdC : ∀ n, ∀ t ∈ softTimeInterval T0, Continuous (fun z : Phase => Real.log (fd n t z)) :=
    fun n t ht => sof_log_cont (contDiffOn_log_regularised h (le_refl T0) n) ht
  have hmeasS : ∀ n (t : ℝ), t ∈ softTimeInterval T0 →
      Measurable (fun Z : Config n => softScaledLikelihoodAt σ (softBeta f) (S n) (fd n) (f 0) t Z) := by
    intro n t ht
    unfold softScaledLikelihoodAt
    exact ((sof_pathLogRatio_meas (hS n).measurable hfinC (hfdC n) ht).sub_const _).div_const _
  have hmeasL : ∀ n (u : ℝ), 0 < softLogScale σ n → M / softLogScale σ n ≤ T0 →
      0 ≤ u → u ≤ M →
      Measurable (fun Z : Config n => softInitialLayerLikelihoodAt σ (S n) (fd n) (f 0) u Z) := by
    intro n u hℓn hMT0 hu0 huM
    unfold softInitialLayerLikelihoodAt
    exact sof_pathLogRatio_meas (T0 := T0) (hS n).measurable hfinC (hfdC n)
      ⟨div_nonneg hu0 hℓn.le, (div_le_div_of_nonneg_right huM hℓn.le).trans hMT0⟩
  -- identification of the paths
  have hfirst : ∀ n (z : Config n) (t : softTimeInterval T),
      softFirstPath σ (softBeta f) (S n) (fd n) (f 0) z t
        = softScaledLikelihoodAt σ (softBeta f) (S n) (fd n) (f 0) t.1 z := by
    intro n z t
    rw [softFirstPath_eq_regularised h hTT0 hβ (hS n) z]
    rfl
  have hsec_good : ∀ n (z : Config n) (u : softTimeInterval M),
      (0 < softLogScale σ n ∧ M / softLogScale σ n ≤ T0) →
      softSecondPathWithin h (S n) (hS n) z u
        = softInitialLayerLikelihoodAt σ (S n) (fd n) (f 0) u.1 z := by
    intro n z u hg
    rw [softSecondPathWithin_eq h (hS n) z hg]
    rfl
  have hsec_bad : ∀ n (z : Config n) (u : softTimeInterval M),
      ¬(0 < softLogScale σ n ∧ M / softLogScale σ n ≤ T0) →
      softSecondPathWithin h (S n) (hS n) z u = 0 := by
    intro n z u hg
    unfold softSecondPathWithin
    rw [dif_neg hg]
    rfl
  have hX1meas : ∀ n, Measurable (fun Z : Config n =>
      softFirstPath (T := T) σ (softBeta f) (S n) (fd n) (f 0) Z) := by
    intro n
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have e : (fun Z : Config n => softFirstPath σ (softBeta f) (S n) (fd n) (f 0) Z t)
        = fun Z => softScaledLikelihoodAt σ (softBeta f) (S n) (fd n) (f 0) t.1 Z :=
      funext fun Z => hfirst n Z t
    rw [e]
    exact hmeasS n t.1 ⟨t.2.1, t.2.2.trans hTT0⟩
  have hX2meas : ∀ n, Measurable (fun Z : Config n =>
      softSecondPathWithin (M := M) h (S n) (hS n) Z) := by
    intro n
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    by_cases hg : 0 < softLogScale σ n ∧ M / softLogScale σ n ≤ T0
    · have e : (fun Z : Config n => softSecondPathWithin h (S n) (hS n) Z u)
          = fun Z => softInitialLayerLikelihoodAt σ (S n) (fd n) (f 0) u.1 Z :=
        funext fun Z => hsec_good n Z u hg
      rw [e]
      exact hmeasL n u.1 hg.1 hg.2 u.2.1 u.2.2
    · have e : (fun Z : Config n => softSecondPathWithin h (S n) (hS n) Z u) = fun _ => 0 :=
        funext fun Z => hsec_bad n Z u hg
      rw [e]
      exact measurable_const
  have hsqrt_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.sqrt (softLogScale σ n) :=
    (hℓ.eventually_ge_atTop 1).mono fun n hn => by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hn
  -- modulus of the scaled first path
  have hfourS : ∀ n, N₀ ≤ n → 1 ≤ Real.sqrt (softLogScale σ n) → ∀ u ∈ Icc (0:ℝ) T,
      ∀ v ∈ Icc (0:ℝ) T,
      ∫ z, ((pairKernelAverage (A n u) z - pairKernelAverage (A n v) z)
          / Real.sqrt (softLogScale σ n)) ^ 4 ∂(initialProductLaw (f 0) n)
        ≤ C * dist u v ^ 2 := by
    intro n hn _ u hu v hv
    have hℓn := hpos n hn
    have key := hfour n hn v hv u hu
    have hsq : Real.sqrt (softLogScale σ n) ^ 4 = softLogScale σ n ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hℓn.le]
    have e : (fun z : Config n => ((pairKernelAverage (A n u) z - pairKernelAverage (A n v) z)
          / Real.sqrt (softLogScale σ n)) ^ 4)
        = fun z : Config n => (pairKernelAverage (A n u) z - pairKernelAverage (A n v) z) ^ 4
            / softLogScale σ n ^ 2 := by
      funext z
      rw [div_pow, hsq]
    rw [e, integral_div]
    calc (∫ z, (pairKernelAverage (A n u) z - pairKernelAverage (A n v) z) ^ 4
            ∂(initialProductLaw (f 0) n)) / softLogScale σ n ^ 2
        ≤ (C * (softLogScale σ n * |u - v|) ^ 2) / softLogScale σ n ^ 2 :=
          div_le_div_of_nonneg_right key (by positivity)
      _ = C * dist u v ^ 2 := by
          rw [Real.dist_eq]
          field_simp
  have hshS : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      ∀ u ∈ Icc (0:ℝ) T, dist t u < r →
      |(a n t - softLogScale σ n * softBeta f t) / Real.sqrt (softLogScale σ n)
        - (a n u - softLogScale σ n * softBeta f u) / Real.sqrt (softLogScale σ n)| ≤ ε := by
    intro ε hε
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [sof_mass_scaled hσ0 hC0 hmean (ε / 2) (by positivity), hpos_ev] with n hn hℓn t ht u hu _
    have h1 := sof_sh_small hℓn (hn t ht)
    have h2 := sof_sh_small hℓn (hn u hu)
    refine (abs_sub _ _).trans ?_
    linarith
  have hXS : ∀ᶠ n : ℕ in atTop, ∀ z : Config n, ∀ t ∈ Icc (0:ℝ) T,
      softScaledLikelihoodAt σ (softBeta f) (S n) (fd n) (f 0) t z
        = pairKernelAverage (A n t) z / Real.sqrt (softLogScale σ n)
          + (a n t - softLogScale σ n * softBeta f t) / Real.sqrt (softLogScale σ n)
          + (pathLogRatio (S n) (fd n) (f 0) t z - pairKernelAverage (A n t) z - a n t)
            / Real.sqrt (softLogScale σ n) :=
    Filter.Eventually.of_forall fun n z t _ => sof_scaled_decomp t z
  have hmodS := sof_mod_gen (μ := fun n => initialProductLaw (f 0) n) (Ok := fun n => N₀ ≤ n)
    (A := A) (τ := fun _ t => t)
    (s := fun n => Real.sqrt (softLogScale σ n))
    (sh := fun n t => (a n t - softLogScale σ n * softBeta f t) / Real.sqrt (softLogScale σ n))
    (R := fun n t z => pathLogRatio (S n) (fd n) (f 0) t z - pairKernelAverage (A n t) z - a n t)
    (X := fun n z t => softScaledLikelihoodAt σ (softBeta f) (S n) (fd n) (f 0) t z)
    hT hT hC0 (eventually_ge_atTop N₀) (fun n => continuousOn_id) (fun n _ t ht => ht)
    (fun n hn => hmeas n hn) (fun n hn => ⟨C * (n : ℝ) ^ σ, fun t ht x y => hbound n hn t ht x y⟩)
    (fun n hn x y => hcA n hn x y) hsqrt_ev
    (fun n hn hs1 u hu v hv => hfourS n hn hs1 u hu v hv) hshS hXS hrem
  have hℓ1 : ∀ᶠ n : ℕ in atTop, 1 ≤ softLogScale σ n := hℓ.eventually_ge_atTop 1
  -- first path: transfer the modulus from `hmodS`
  have hmod₁ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      initialProductLaw (f 0) n {z | ∃ s t : softTimeInterval T, s ≤ t ∧ dist s t < r ∧
        ε < |softFirstPath σ (softBeta f) (S n) (fd n) (f 0) z t
          - softFirstPath σ (softBeta f) (S n) (fd n) (f 0) z s|} ≤ δ := by
    intro ε hε δ hδ
    obtain ⟨r, hr, hev⟩ := hmodS ε hε δ hδ
    refine ⟨r, hr, ?_⟩
    filter_upwards [hev] with n hn
    refine le_trans (measure_mono ?_) hn
    rintro z ⟨s, t, hst, hd, hlt⟩
    refine ⟨s, t, hst, hd, ?_⟩
    rw [hfirst, hfirst] at hlt
    rw [abs_sub_comm]
    exact hlt
  -- second path: transfer the modulus from the layer instance of `sof_mod_gen`
  have hτ : ∀ n : ℕ, ∀ u : ℝ, (fun (n : ℕ) (u : ℝ) => u / softLogScale σ n) n u = u / softLogScale σ n :=
    fun _ _ => rfl
  have hOk : ∀ᶠ n : ℕ in atTop, N₀ ≤ n ∧ M / softLogScale σ n ≤ T :=
    (eventually_ge_atTop N₀).and hMT
  have hτm : ∀ n, N₀ ≤ n ∧ M / softLogScale σ n ≤ T → ∀ t ∈ Icc (0:ℝ) M,
      t / softLogScale σ n ∈ Icc (0:ℝ) T := fun n hn t ht =>
    ⟨div_nonneg ht.1 (hpos n hn.1).le,
      (div_le_div_of_nonneg_right ht.2 (hpos n hn.1).le).trans hn.2⟩
  have hfourL : ∀ n, N₀ ≤ n ∧ M / softLogScale σ n ≤ T → ∀ u ∈ Icc (0:ℝ) M, ∀ v ∈ Icc (0:ℝ) M,
      ∫ z, ((pairKernelAverage (A n (u / softLogScale σ n)) z
          - pairKernelAverage (A n (v / softLogScale σ n)) z) / 1) ^ 4
        ∂(initialProductLaw (f 0) n) ≤ C * dist u v ^ 2 := by
    intro n hn u hu v hv
    have hℓn := hpos n hn.1
    have key := hfour n hn.1 (v / softLogScale σ n) (hτm n hn v hv) (u / softLogScale σ n)
      (hτm n hn u hu)
    have e : softLogScale σ n * |u / softLogScale σ n - v / softLogScale σ n| = |u - v| := by
      rw [show u / softLogScale σ n - v / softLogScale σ n = (u - v) / softLogScale σ n by ring,
        abs_div, abs_of_pos hℓn]
      field_simp
    simp only [div_one]
    calc _ ≤ C * (softLogScale σ n * |u / softLogScale σ n - v / softLogScale σ n|) ^ 2 := key
      _ = C * dist u v ^ 2 := by rw [e, Real.dist_eq]
  have hshL : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) M,
      ∀ u ∈ Icc (0:ℝ) M, dist t u < r →
      |a n (t / softLogScale σ n) - a n (u / softLogScale σ n)| ≤ ε := by
    intro ε hε
    refine ⟨ε / (3 * (|softKappa f| + 1)), by positivity, ?_⟩
    filter_upwards [sof_mass_layer hf hT0 hσ0 hM hMT hC0 hmean (ε / 3) (by positivity)] with n hn
      t ht u hu hdist
    rw [Real.dist_eq] at hdist
    have h1 := hn t ht
    have h2 := hn u hu
    have hk : |softKappa f| * |t - u| ≤ |softKappa f| * (ε / (3 * (|softKappa f| + 1))) :=
      mul_le_mul_of_nonneg_left hdist.le (abs_nonneg _)
    have hk1 : |softKappa f| * (ε / (3 * (|softKappa f| + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg (softKappa f)]
    have e : a n (t / softLogScale σ n) - a n (u / softLogScale σ n)
        = (a n (t / softLogScale σ n) - softKappa f * t)
          + softKappa f * (t - u) + -(a n (u / softLogScale σ n) - softKappa f * u) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_mul]
    linarith
  have hXL : ∀ᶠ n : ℕ in atTop, ∀ z : Config n, ∀ u ∈ Icc (0:ℝ) M,
      softInitialLayerLikelihoodAt σ (S n) (fd n) (f 0) u z
        = pairKernelAverage (A n (u / softLogScale σ n)) z / 1 + a n (u / softLogScale σ n)
          + (pathLogRatio (S n) (fd n) (f 0) (u / softLogScale σ n) z
            - pairKernelAverage (A n (u / softLogScale σ n)) z - a n (u / softLogScale σ n)) / 1 :=
    Filter.Eventually.of_forall fun n z u _ => by rw [sof_layer_decomp]; ring
  have hmodL := sof_mod_gen (μ := fun n => initialProductLaw (f 0) n)
    (Ok := fun n => N₀ ≤ n ∧ M / softLogScale σ n ≤ T) (A := A)
    (τ := fun n u => u / softLogScale σ n) (s := fun _ => (1:ℝ))
    (sh := fun n u => a n (u / softLogScale σ n))
    (R := fun n t z => pathLogRatio (S n) (fd n) (f 0) t z
        - pairKernelAverage (A n t) z - a n t)
    (X := fun n z u => softInitialLayerLikelihoodAt σ (S n) (fd n) (f 0) u z)
    hM hT hC0 hOk
    (fun n => (continuous_id.div_const _).continuousOn)
    (fun n hn t ht => hτm n hn t ht)
    (fun n hn => hmeas n hn.1) (fun n hn => ⟨C * (n : ℝ) ^ σ, fun t ht x y => hbound n hn.1 t ht x y⟩)
    (fun n hn => hcA n hn.1) (Filter.Eventually.of_forall fun n => le_rfl)
    (fun n hn _ u hu v hv => hfourL n hn u hu v hv) hshL hXL
    hrem
  have hmod₂ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      initialProductLaw (f 0) n {z | ∃ s t : softTimeInterval M, s ≤ t ∧ dist s t < r ∧
        ε < |softSecondPathWithin (M := M) h (S n) (hS n) z t
          - softSecondPathWithin (M := M) h (S n) (hS n) z s|} ≤ δ := by
    intro ε hε δ hδ
    obtain ⟨r, hr, hev⟩ := hmodL ε hε δ hδ
    refine ⟨r, hr, ?_⟩
    filter_upwards [hev, hgoodEv] with n hn hg
    refine le_trans (measure_mono ?_) hn
    rintro z ⟨s, t, hst, hd, hlt⟩
    refine ⟨s, t, hst, hd, ?_⟩
    rw [hsec_good n z s hg, hsec_good n z t hg] at hlt
    rw [abs_sub_comm]
    exact hlt
  -- finite-dimensional limits of the joint vector
  have hfdd : ∀ (d k : ℕ) (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M),
      TendstoInDistribution
        (fun n z => ((fun i => softFirstPath (T := T) σ (softBeta f) (S n) (fd n) (f 0) z (g i)),
          (fun j => softSecondPathWithin (M := M) h (S n) (hS n) z (g' j))))
        atTop
        (fun ω => ((fun i => L.pathFirst ω (g i)), (fun j => L.pathSecond ω (g' j))))
        (fun n => initialProductLaw (f 0) n) L.μ := by
    intro d k g g'
    have hfd := sof_fdd (σ := σ) (T := T) (M := M) (T0 := T0) (f := f) (N₀ := N₀) (C := C)
      hf hT0 hTT0 hT hσ0 hσ2 hM hC0 hMT hmeas hsymm hcent hbound hrow hcov hquart
      (sof_mass_scaled hσ0 hC0 hmean) (sof_mass_layer hf hT0 hσ0 hM hMT hC0 hmean) g g' L
    have hψ : Continuous (fun p : (Fin d → ℝ) × (Fin k → ℝ) =>
        (Sum.elim p.1 p.2 : Fin d ⊕ Fin k → ℝ)) := by
      apply continuous_pi
      intro ι
      rcases ι with i | j
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hφ : Continuous (fun v : Fin d ⊕ Fin k → ℝ =>
        ((fun i => v (Sum.inl i)), (fun j => v (Sum.inr j)))) := by
      fun_prop
    have hsumX := TendstoInDistribution.continuous_comp hψ hfd
    have hXd : TendstoInDistribution
        (fun n z (ι : Fin d ⊕ Fin k) => sofFluc σ A N₀ T M g g' n z ι + sofShift σ f a T M g g' n ι)
        atTop
        (fun ω (ι : Fin d ⊕ Fin k) => Sum.elim (fun i => L.pathFirst ω (g i))
          (fun j => L.pathSecond ω (g' j)) ι)
        (fun n => initialProductLaw (f 0) n) L.μ := by
      have e : (fun n z (ι : Fin d ⊕ Fin k) => sofFluc σ A N₀ T M g g' n z ι
            + sofShift σ f a T M g g' n ι)
          = fun n z => (fun p : (Fin d → ℝ) × (Fin k → ℝ) => (Sum.elim p.1 p.2 : Fin d ⊕ Fin k → ℝ))
              ((fun i => sofFluc σ A N₀ T M g g' n z (Sum.inl i) + sofShift σ f a T M g g' n (Sum.inl i)),
                (fun j => sofFluc σ A N₀ T M g g' n z (Sum.inr j)
                  + sofShift σ f a T M g g' n (Sum.inr j))) := by
        funext n z ι
        rcases ι with i | j <;> rfl
      rw [e]
      exact hsumX
    have hm : ∀ n, AEMeasurable (fun z => (Sum.elim
        (fun i => softFirstPath (T := T) σ (softBeta f) (S n) (fd n) (f 0) z (g i))
        (fun j => softSecondPathWithin (M := M) h (S n) (hS n) z (g' j)) : Fin d ⊕ Fin k → ℝ))
        (initialProductLaw (f 0) n) := by
      intro n
      refine (measurable_pi_iff.2 fun ι => ?_).aemeasurable
      rcases ι with i | j
      · exact ContinuousMap.measurable_iff_eval.1 (hX1meas n) (g i)
      · exact ContinuousMap.measurable_iff_eval.1 (hX2meas n) (g' j)
    have hd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => initialProductLaw (f 0) n
        {ω | ∃ ι : Fin d ⊕ Fin k, ε < |(Sum.elim
          (fun i => softFirstPath (T := T) σ (softBeta f) (S n) (fd n) (f 0) ω (g i))
          (fun j => softSecondPathWithin (M := M) h (S n) (hS n) ω (g' j)) :
            Fin d ⊕ Fin k → ℝ) ι
          - (sofFluc σ A N₀ T M g g' n ω ι + sofShift σ f a T M g g' n ι)|}) atTop (𝓝 (0 : ℝ≥0∞)) := by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrem ε hε)
        (Eventually.of_forall fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) ?_
      filter_upwards [eventually_ge_atTop N₀, hMT, hℓ1, hsqrt_ev, hgoodEv, hXS] with n hn hMTn
        hℓ1n hsq hgood hXn
      have hcut : sofCut σ N₀ T M n := ⟨hn, hℓ1n, hMTn⟩
      have hℓn : 0 < softLogScale σ n := hpos n hn
      refine measure_mono ?_
      rintro ω ⟨ι, hι⟩
      rcases ι with i | j
      · have hfl : sofFluc σ A N₀ T M g g' n ω (Sum.inl i)
            = pairKernelAverage (A n (g i).1) ω / Real.sqrt (softLogScale σ n) := by
          unfold sofFluc
          rw [show sofFamily σ A N₀ T M g g' (Sum.inl i) n
              = fun x y => A n (g i).1 x y / Real.sqrt (softLogScale σ n) from
            funext fun x => funext fun y => sof_fam_inl_pt hcut i x y]
          exact sof_pka_div _ _ _
        have hsh : sofShift σ f a T M g g' n (Sum.inl i)
            = (a n (g i).1 - softLogScale σ n * softBeta f (g i).1) / Real.sqrt (softLogScale σ n) :=
          rfl
        simp only [Sum.elim_inl] at hι
        rw [hfirst n ω (g i), hXn ω (g i).1 (g i).2, hfl, hsh] at hι
        have hR : (pairKernelAverage (A n (g i).1) ω / Real.sqrt (softLogScale σ n)
            + (a n (g i).1 - softLogScale σ n * softBeta f (g i).1) / Real.sqrt (softLogScale σ n)
            + (pathLogRatio (S n) (fd n) (f 0) (g i).1 ω - pairKernelAverage (A n (g i).1) ω
              - a n (g i).1) / Real.sqrt (softLogScale σ n))
            - (pairKernelAverage (A n (g i).1) ω / Real.sqrt (softLogScale σ n)
              + (a n (g i).1 - softLogScale σ n * softBeta f (g i).1) / Real.sqrt (softLogScale σ n))
            = (pathLogRatio (S n) (fd n) (f 0) (g i).1 ω - pairKernelAverage (A n (g i).1) ω
              - a n (g i).1) / Real.sqrt (softLogScale σ n) := by ring
        rw [hR, abs_div, abs_of_pos (Real.sqrt_pos.2 hℓn)] at hι
        have hle : |pathLogRatio (S n) (fd n) (f 0) (g i).1 ω - pairKernelAverage (A n (g i).1) ω
              - a n (g i).1| / Real.sqrt (softLogScale σ n)
            ≤ |pathLogRatio (S n) (fd n) (f 0) (g i).1 ω - pairKernelAverage (A n (g i).1) ω
              - a n (g i).1| := div_le_self (abs_nonneg _) hsq
        exact ⟨(g i).1, (g i).2, lt_of_lt_of_le hι hle⟩
      · have hu : (g' j).1 / softLogScale σ n ∈ Icc (0:ℝ) T := hτm n ⟨hn, hMTn⟩ (g' j).1 (g' j).2
        have hfl : sofFluc σ A N₀ T M g g' n ω (Sum.inr j)
            = pairKernelAverage (A n ((g' j).1 / softLogScale σ n)) ω := by
          unfold sofFluc
          rw [show sofFamily σ A N₀ T M g g' (Sum.inr j) n
              = fun x y => A n ((g' j).1 / softLogScale σ n) x y from
            funext fun x => funext fun y => sof_fam_inr_pt hcut j x y]
        have hsh : sofShift σ f a T M g g' n (Sum.inr j)
            = a n ((g' j).1 / softLogScale σ n) := rfl
        have hR : softInitialLayerLikelihoodAt σ (S n) (fd n) (f 0) (g' j).1 ω
            - (pairKernelAverage (A n ((g' j).1 / softLogScale σ n)) ω
              + a n ((g' j).1 / softLogScale σ n))
            = pathLogRatio (S n) (fd n) (f 0) ((g' j).1 / softLogScale σ n) ω
              - pairKernelAverage (A n ((g' j).1 / softLogScale σ n)) ω
              - a n ((g' j).1 / softLogScale σ n) := by
          rw [sof_layer_decomp]
          ring
        simp only [Sum.elim_inr] at hι
        rw [hsec_good n ω (g' j) hgood, hfl, hsh, hR] at hι
        exact ⟨(g' j).1 / softLogScale σ n, hu, hι⟩
    have hV := sof_slutsky (ι := Fin d ⊕ Fin k)
      (X := fun n z (ι : Fin d ⊕ Fin k) => sofFluc σ A N₀ T M g g' n z ι
        + sofShift σ f a T M g g' n ι)
      (X' := fun n z => (Sum.elim
        (fun i => softFirstPath (T := T) σ (softBeta f) (S n) (fd n) (f 0) z (g i))
        (fun j => softSecondPathWithin (M := M) h (S n) (hS n) z (g' j)) : Fin d ⊕ Fin k → ℝ))
      (Y := fun ω (ι : Fin d ⊕ Fin k) => Sum.elim (fun i => L.pathFirst ω (g i))
          (fun j => L.pathSecond ω (g' j)) ι)
      hXd hm hd
    exact TendstoInDistribution.continuous_comp hφ hV
  exact pth_joint_process hT hM (μ := fun n => initialProductLaw (f 0) n) (ν := L.μ)
    (fun n z => softFirstPath (T := T) σ (softBeta f) (S n) (fd n) (f 0) z)
    (fun n z => softSecondPathWithin (M := M) h (S n) (hS n) z)
    (fun ω => softGaussianPair L ω)
    (fun n => (hX1meas n).aemeasurable) (fun n => (hX2meas n).aemeasurable)
    L.measurable_pair.aemeasurable hmod₁ hmod₂ hfdd

end RieszChaos.ProofsB
