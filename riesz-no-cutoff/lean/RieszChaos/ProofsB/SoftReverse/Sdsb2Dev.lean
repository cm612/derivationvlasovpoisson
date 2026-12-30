module

public import RieszChaos.ProofsB.SoftReverse.Sdsb1Small

/-! # Item (6), step B2: the deviation bound `sdsb_dev` (prefix `sdsb_`)

On the event that `Λ_u ≤ L` for all `u ∈ [0,t]` and `η < |Λ_t - B_t - m(A_t)|` (with `B_t` the pair statistic
of `-O.P 0 t` and `A_t = A_t_R O.U t`), the expansion `sde3_expansion'` bounds `η` by the time integral over
`[0,T]` of the path-restricted integrand `sdsb_G`; Markov's inequality and `sdsb_small` then give the claim.
The step from interval integrals to lower integrals uses no measurability. Explicit hypotheses: those of
`sdsb_small` (`hSup`, measurability premises). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Interval integrals of nonnegative functions are dominated by lower integrals (no measurability needed). -/
lemma sdsb_ofReal_integral_le {a b : ℝ} (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ g s) :
    ENNReal.ofReal (∫ s in Ioc a b, g s) ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal (g s) := by
  by_cases hi : Integrable g (volume.restrict (Ioc a b))
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- The pointwise domination of the time integrand by the sup term, for `s ≤ t ≤ T`. -/
lemma sdsb_pt_sup {d T s t : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (P : ℝ → ℝ → Phase → Phase → ℝ) {N : ℕ} (ξ : Config N) (hst : s ≤ t) (htT : t ≤ T) :
    ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (P s t) ξ|
      ≤ sdsb_k χ d g Φ P T s ξ :=
  le_iSup (fun t' : Icc s T => ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
    (P s t') ξ|) ⟨t, hst, htT⟩

/-- **Item (6), step B2.** Deviation of the path log-likelihood from its pair-statistic expansion. -/
theorem sdsb_dev (C C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hSup : ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T,
        ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
      (N : ℕ) (S : ℝ → Config N → Config N) (γ η : ℝ), IsRegularisedParticleFlow χ d S → 2 ≤ N → 0 < η →
      (∀ s ∈ softTimeInterval T,
        MeasurableSet {Z : Config N | pathLogRatio S g (g 0) s Z ≤ γ * Real.log N}) →
      (∀ s ∈ softTimeInterval T, Measurable (sdsb_k χ d g Φ O.P T s (N := N))) →
      Measurable (fun p : ℝ × Config N => (softTimeInterval T).indicator
        (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s p.2) p.1) →
      initialProductLaw (g 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T,
            (∀ u ∈ Icc 0 t, pathLogRatio S g (g 0) u Z ≤ γ * Real.log N) ∧
            η < |pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
                - RieszChaos.m (A_t_R O.U t)|}
        ≤ ENNReal.ofReal (η⁻¹ * (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ)))))) := by
  obtain ⟨K, hK0, hsmall⟩ := sdsb_small C C₁ hC₁ hSup
  refine ⟨K, hK0, fun d T χ g Φ h O N S γ η hS hN2 hη hA hK hJ => ?_⟩
  have hB1 := hsmall d T χ g Φ h O N S γ hS hN2 hA hK hJ
  have hT0 : 0 ≤ T := h.T_pos.le
  -- pointwise: on the event, `ofReal η ≤ ∫⁻ s ∈ [0,T], G s Z`
  have hpt : ∀ Z : Config N, ∀ t ∈ softTimeInterval T,
      (∀ u ∈ Icc 0 t, pathLogRatio S g (g 0) u Z ≤ γ * Real.log N) →
      η < |pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
          - RieszChaos.m (A_t_R O.U t)| →
      ENNReal.ofReal η ≤ ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z := by
    intro Z t ht hLe hdev
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have htT : t ≤ T := ht.2
    have hexp0 := sde3_expansion' h hS hN2 O Z ht
    have hexp : pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
        - RieszChaos.m (A_t_R O.U t)
        = -(∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z)) + ∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z) := hexp0
    have hX : |pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
          - RieszChaos.m (A_t_R O.U t)| ≤
        |∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z)| +
        |∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)| := by
      rw [hexp]
      calc |-(∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z)) + ∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)|
          ≤ |-(∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z))| + |∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)| :=
            abs_add_le _ _
        _ = _ := by rw [abs_neg]
    -- interval integrals become integrals over `Ioc 0 t`
    have hI1 : |∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z)| ≤ ∫ s in Ioc 0 t, |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) (sdeξ Φ S s Z)| := by
      rw [← intervalIntegral.integral_of_le ht0]
      exact intervalIntegral.abs_integral_le_integral_abs ht0
    have hI2 : |∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)| ≤
        ∫ s in Ioc 0 t, |sdsa_F χ d g s N (S s Z)| := by
      rw [← intervalIntegral.integral_of_le ht0]
      exact intervalIntegral.abs_integral_le_integral_abs ht0
    -- the two pieces in `[0,∞]`
    have hL1 : ENNReal.ofReal |∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
          (O.P s t) (sdeξ Φ S s Z)| ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0)
          (sdyW χ d g Φ) s (O.P s t) (sdeξ Φ S s Z)| :=
      (ENNReal.ofReal_le_ofReal hI1).trans
        (sdsb_ofReal_integral_le (fun s => |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
          (O.P s t) (sdeξ Φ S s Z)|) (fun s => abs_nonneg _))
    have hL2 : ENNReal.ofReal |∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)| ≤
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdsa_F χ d g s N (S s Z)| :=
      (ENNReal.ofReal_le_ofReal hI2).trans
        (sdsb_ofReal_integral_le (fun s => |sdsa_F χ d g s N (S s Z)|)
          (fun s => abs_nonneg _))
    -- pointwise domination on `(0, t]` by the sup term and the score term
    have hK1 : ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
          (O.P s t) (sdeξ Φ S s Z)| ≤
        ∫⁻ s in Ioc 0 t, sdsb_k χ d g Φ O.P T s (sdeξ Φ S s Z) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      exact sdsb_pt_sup O.P (sdeξ Φ S s Z) hs.2 htT
    have hQ2 : ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdsa_F χ d g s N (S s Z)| ≤
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdsa_F χ d g s N (S s Z)| := by
      apply le_of_eq
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro s _
      rfl
    -- on `(0, t]` the level is not crossed, so the indicator in `sdsb_G` is the full integrand
    have hEq : ∫⁻ s in Ioc 0 t, (sdsb_k χ d g Φ O.P T s (sdeξ Φ S s Z)
          + ENNReal.ofReal |sdsa_F χ d g s N (S s Z)|) =
        ∫⁻ s in Ioc 0 t, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hmem : Z ∈ {Z : Config N | pathLogRatio S g (g 0) s Z ≤ γ * Real.log N} :=
        hLe s ⟨hs.1.le, hs.2⟩
      dsimp only
      unfold sdsb_G
      rw [Set.indicator_of_mem hmem]
      rfl
    have hsubs : ∫⁻ s in Ioc 0 t, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ≤
        ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z :=
      lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl htT))
    have hsum : (∫⁻ s in Ioc 0 t, sdsb_k χ d g Φ O.P T s (sdeξ Φ S s Z))
        + (∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdsa_F χ d g s N (S s Z)|) ≤
        ∫⁻ s in Ioc 0 t, (sdsb_k χ d g Φ O.P T s (sdeξ Φ S s Z)
          + ENNReal.ofReal |sdsa_F χ d g s N (S s Z)|) :=
      le_lintegral_add _ _
    calc ENNReal.ofReal η
        ≤ ENNReal.ofReal (|∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z)| + |∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)|) :=
          ENNReal.ofReal_le_ofReal (le_trans (le_of_lt hdev) hX)
      _ ≤ ENNReal.ofReal |∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
            (sdeξ Φ S s Z)| + ENNReal.ofReal |∫ s in (0 : ℝ)..t, sdsa_F χ d g s N (S s Z)| :=
          ENNReal.ofReal_add_le
      _ ≤ (∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) (sdeξ Φ S s Z)|) + ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdsa_F χ d g s N (S s Z)| :=
          add_le_add hL1 hL2
      _ ≤ (∫⁻ s in Ioc 0 t, sdsb_k χ d g Φ O.P T s (sdeξ Φ S s Z))
            + ∫⁻ s in Ioc 0 t, ENNReal.ofReal |sdsa_F χ d g s N (S s Z)| :=
          add_le_add hK1 hQ2
      _ ≤ ∫⁻ s in Ioc 0 t, (sdsb_k χ d g Φ O.P T s (sdeξ Φ S s Z)
          + ENNReal.ofReal |sdsa_F χ d g s N (S s Z)|) := hsum
      _ = ∫⁻ s in Ioc 0 t, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z := hEq
      _ ≤ ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z := hsubs
  -- Markov's inequality for the lower integral over `[0,T]`
  have hmeasF : Measurable (fun Z : Config N =>
      ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) := by
    have h1 : Measurable (fun Z : Config N => ∫⁻ s in Icc 0 T, (softTimeInterval T).indicator
        (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) s) :=
      hJ.lintegral_prod_left' (μ := volume.restrict (Icc (0 : ℝ) T))
    have e : (fun Z : Config N => ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z)
        = fun Z : Config N => ∫⁻ s in Icc 0 T, (softTimeInterval T).indicator
          (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) s :=
      funext fun Z => setLIntegral_congr_fun measurableSet_Icc fun s hs =>
        (Set.indicator_of_mem (show s ∈ softTimeInterval T from hs)
          (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z)).symm
    rw [e]
    exact h1
  have hε : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  have hε' : ENNReal.ofReal η ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMk := meas_ge_le_lintegral_div (μ := initialProductLaw (g 0) N)
    (hmeasF.aemeasurable (μ := initialProductLaw (g 0) N)) hε hε'
  have hsub : {Z : Config N | ∃ t ∈ softTimeInterval T,
      (∀ u ∈ Icc 0 t, pathLogRatio S g (g 0) u Z ≤ γ * Real.log N) ∧
      η < |pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
          - RieszChaos.m (A_t_R O.U t)|}
      ⊆ {Z : Config N | ENNReal.ofReal η ≤ ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z} := by
    rintro Z ⟨t, ht, hLe, hdev⟩
    exact hpt Z t ht hLe hdev
  calc initialProductLaw (g 0) N {Z : Config N | ∃ t ∈ softTimeInterval T,
        (∀ u ∈ Icc 0 t, pathLogRatio S g (g 0) u Z ≤ γ * Real.log N) ∧
        η < |pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
            - RieszChaos.m (A_t_R O.U t)|}
      ≤ initialProductLaw (g 0) N {Z : Config N | ENNReal.ofReal η ≤
          ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z} := measure_mono hsub
    _ ≤ (∫⁻ Z, (∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) ∂(initialProductLaw (g 0) N))
          / ENNReal.ofReal η := hMk
    _ ≤ ENNReal.ofReal (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ))))) / ENNReal.ofReal η :=
          ENNReal.div_le_div_right hB1 _
    _ = ENNReal.ofReal ((T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ))))) / η) := (ENNReal.ofReal_div_of_pos hη).symm
    _ = ENNReal.ofReal (η⁻¹ * (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ)))))) := by
        rw [div_eq_inv_mul]

end RieszChaos.ProofsB
