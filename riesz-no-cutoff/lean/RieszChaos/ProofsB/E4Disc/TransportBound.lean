module

public import RieszChaos.ProofsB.E4Disc.TransportSupport
public import RieszChaos.ProofsB.E4Disc.TransportChaining
public import RieszChaos.ProofsB.E4Disc.TransportRepeated
public import RieszChaos.ProofsB.E4Disc.DyadSum
public import RieszChaos.ProofsB.E4DiscSup.E4DiscQuadraticBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]
variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}


set_option maxHeartbeats 750000 in
/-- **Transport half of the discarded non-pairing bound.** The terminal
supremum of the difference between the exact-flow transport derivative and
the explicit truncated transport operator is bounded in `L¹(G_s)` by
`C (1 + log N)^k (a d⁻³ + √N a d⁻¹)`. -/
theorem exactCoulombDiscTransportBound_proved
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombDiscTransportBound D T := by
  classical
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  obtain ⟨MP, hMP0, hMP⟩ := physKernel_beG_norm_le D
  obtain ⟨Cinc, hCinc0, hCinc⟩ := physKernel_beG_increment_l2_bound D hTpos hT
  obtain ⟨Cρ, hCρ0, hCρ⟩ := soft_exists_spatialDensity_bound D.base.limiting
  obtain ⟨CDyad, hCDyad0, hCDyad⟩ := dyad_weight_sum_le (T := T) hTpos.le
  let Ctail : ℝ := ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖
  have hCtail0 : 0 ≤ Ctail :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ => norm_nonneg _)
  let Cbase : ℝ := max (MP * (Cρ * Ctail)) (Cρ * Ctail * Cinc * CDyad)
  have hCbase0 : 0 ≤ Cbase := by
    have h1 : 0 ≤ MP * (Cρ * Ctail) := by positivity
    have h2 : 0 ≤ Cρ * Ctail * Cinc * CDyad := by positivity
    dsimp [Cbase]
    rcases le_total (MP * (Cρ * Ctail)) (Cρ * Ctail * Cinc * CDyad) with hle | hle
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hle]; exact h1
  refine ⟨Cbase, 1, hCbase0, ?_⟩
  filter_upwards [hCinc, eventually_ge_atTop 3] with N hNinc hN3
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hσ1 : σ ≤ 1 := by linarith [D.base.hσ]
  let a : ℝ := exactTruncationScale N
  let d : ℝ := softCutoffScale σ N
  have ha0 : 0 < a := exactTruncationScale_pos hNpos
  have hd0 : 0 < d := softCutoffScale_pos hNpos
  have hd1 : d ≤ 1 := softCutoffScale_le_one D.base.hσ0 hN1
  have htail : tailBallR a = a * Ctail := by
    have h := tailBallR_eq a ha0
    simpa [Ctail] using h
  let Mg : ℝ := MP / d ^ 3
  have hMg0 : 0 ≤ Mg := by positivity
  let Ainc : ℝ := Cinc * (1 / d)
  have hAinc0 : 0 ≤ Ainc := mul_nonneg hCinc0 (by positivity)
  let Ddyad : ℝ := CDyad * (1 + Real.log (1 / d))
  let AL : ℝ := Cρ * tailBallR a
  have hAL0 : 0 ≤ AL := mul_nonneg hCρ0 (tailBallR_nonneg a)
  have habsorb : Mg * AL + Real.sqrt (N : ℝ) * AL * (Ainc * Ddyad) ≤
      Cbase * exactCoulombDiscardFactorLog σ N 1 := by
    have h := transport_factor_absorb (σ := σ) (N := N) hN1 D.base.hσ0 hσ1
      (MP := MP) (Cρ := Cρ) (Ctail := Ctail) (Cinc := Cinc) (CDyad := CDyad)
      hMP0 hCρ0 hCtail0 hCinc0 hCDyad0 (by simpa [a] using htail)
    simpa [a, d, Mg, Ainc, Ddyad, AL, Cbase] using h
  intro s hs
  by_cases hsT : s = T
  · subst s
    have hinner_zero : ∀ᵐ Z ∂(productLaw f T N),
        exactCoulombDiscTransportInnerSup D T N T Z = 0 :=
      exactCoulombDiscTransportInnerSup_self_zero D hN3 hTpos hT
    calc (∫⁻ Z : Config N,
          exactCoulombDiscTransportInnerSup D T N T Z ∂(productLaw f T N))
        = ∫⁻ Z : Config N, (0 : ℝ≥0∞) ∂(productLaw f T N) :=
          lintegral_congr_ae hinner_zero
      _ = 0 := by simp
      _ ≤ ENNReal.ofReal (Cbase * exactCoulombDiscardFactorLog σ N 1) := bot_le
  · have hsTlt : s < T := lt_of_le_of_ne hs.2 hsT
    have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
    haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
      soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs0
    have hρint : ∫ x : Pos, spatialDensity f s x = 1 :=
      soft_spatialDensity_integral_eq_one D.base.limiting D.base.hT0 D.frame hs0
    have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hCρ s hs0 x
    let μ : Measure Phase := vlasovMeasure f s
    haveI hprobμ : IsProbabilityMeasure μ := hprobs
    let L0 : ℝ := T - s
    have hL0 : 0 < L0 := by dsimp [L0]; linarith
    have hsumLT : s + L0 = T := by dsimp [L0]; ring
    have hL0le : L0 ≤ T := by dsimp [L0]; linarith [hs.1]
    have hdyadD : ∀ K : ℕ,
        (∑ n ∈ Finset.range K,
          Real.sqrt (2 * (2 : ℝ) ^ n) *
            min (Real.sqrt (dyadLen L0 n)) (dyadLen L0 n / Real.sqrt d)) ≤ Ddyad :=
      fun K => hCDyad hd0 hd1 L0 hL0 hL0le K
    let Lk : Phase → Phase → Pos := discardedForceKernel χ (exactTruncationScale N)
    let h : Phase → Phase → ℝ := fun x y => ‖Lk x y‖
    have hh : Measurable (Function.uncurry h) := by
      have hfun : Function.uncurry h = fun p : Phase × Phase => ‖Lk p.1 p.2‖ := rfl
      rw [hfun]
      exact continuous_norm.measurable.comp
        (discardedForceKernel_measurable D.base.cutoff ha0)
    have hh_nonneg : ∀ x y : Phase, 0 ≤ h x y := fun x y => norm_nonneg _
    have hslice_int : ∀ x : Phase, Integrable (fun y => h x y) μ := by
      intro x
      have h1 := discardedForceKernel_slice_integrable D hs0 ha0 hCρ0 hρs hρint x
      simpa [h, Lk, μ, a] using h1.norm
    have hrow : ∀ x : Phase, ∫ y : Phase, h x y ∂μ ≤ AL := by
      intro x
      have h1 := discardedForceKernel_row_real_le D hs0 ha0 hCρ0 hρs hρint x
      simpa [h, Lk, μ, AL, a] using h1
    let g : ℝ → Phase → Phase → Pos := fun t =>
      if t ∈ Set.Icc s T then
        fun x y => beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y
      else fun _ _ => (0 : Pos)
    have hg_fun : ∀ t ∈ Set.Icc s T, g t =
        fun x y : Phase => beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y := by
      intro t ht
      dsimp [g]
      rw [ite_eq_left ht]
    have hg_eq : ∀ t ∈ Set.Icc s T, ∀ x y : Phase,
        g t x y = beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y := by
      intro t ht x y
      rw [hg_fun t ht]
    have hg_meas : ∀ t : ℝ, Measurable (Function.uncurry (g t)) := by
      intro t
      by_cases ht : t ∈ Set.Icc s T
      · have ht0 : t ∈ softTimeInterval T0 :=
          ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
        have hfun : Function.uncurry (g t) =
            fun p : Phase × Phase =>
              beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') p.1 p.2 := by
          funext p
          exact hg_eq t ht p.1 p.2
        rw [hfun]
        exact physKernel_beG_measurable D hs0 ht0
      · have hgt0 : g t = fun _ _ => (0 : Pos) := by
          dsimp [g]
          rw [ite_eq_right ht]
        have hfun : Function.uncurry (g t) = fun _ : Phase × Phase => (0 : Pos) := by
          rw [hgt0]
          rfl
        rw [hfun]
        exact measurable_const
    have hg_cont : ∀ x y : Phase,
        ContinuousOn (fun t => g t x y) (Set.Icc s (s + L0)) := by
      intro x y
      rw [hsumLT]
      have hcont0 : ContinuousOn
          (fun t => beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y)
          (Set.Icc s T) := by
        refine (physKernel_beG_cont_t D hN1 hs0 x y).mono ?_
        intro u hu
        exact ⟨le_trans hs.1 hu.1, hu.2.trans hT⟩
      exact hcont0.congr (fun t ht => hg_eq t ht x y)
    have hg_zero : ∀ x y : Phase, g s x y = 0 := by
      intro x y
      rw [hg_eq s ⟨le_rfl, hs.2⟩ x y]
      exact physKernel_beG_zero_at_s D hN1 hs0 x y
    have hg_bd : ∀ (t : ℝ) (x y : Phase), ‖g t x y‖ ≤ Mg := by
      intro t x y
      by_cases ht : t ∈ Set.Icc s T
      · have ht0 : t ∈ softTimeInterval T0 :=
          ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
        rw [hg_eq t ht x y]
        have h1 := hMP N hN1 s hs0 t ht0 x y
        simpa [Mg, d] using h1
      · have hgt0 : g t = fun _ _ => (0 : Pos) := by
          dsimp [g]
          rw [ite_eq_right ht]
        have hzero : g t x y = 0 := by rw [hgt0]
        rw [hzero, norm_zero]
        exact hMg0
    have hcent : ∀ (t : ℝ) (x : Phase), ∫ y : Phase, g t x y ∂μ = 0 := by
      intro t x
      by_cases ht : t ∈ Set.Icc s T
      · have ht0 : t ∈ softTimeInterval T0 :=
          ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
        have hfun : (fun y : Phase => g t x y) =
            fun y : Phase => beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y := by
          funext y
          exact hg_eq t ht x y
        rw [hfun]
        simpa [μ] using physKernel_beG_centred D hN1 hs0 ht0 x
      · have hgt0 : g t = fun _ _ => (0 : Pos) := by
          dsimp [g]
          rw [ite_eq_right ht]
        have hfun : (fun y : Phase => g t x y) = fun _ : Phase => (0 : Pos) := by
          funext y
          rw [hgt0]
        rw [hfun]
        simp
    have hinc : ∀ t t' : ℝ, s ≤ t → t ≤ t' → t' ≤ s + L0 →
        ∫ x : Phase, ∫ y : Phase, ‖g t' x y - g t x y‖ ^ 2 ∂μ ∂μ ≤
          (Ainc * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2 := by
      intro t t' hst htt' ht'le
      have ht'T : t' ≤ T := by
        rw [← hsumLT]
        exact ht'le
      have htT : t ≤ T := le_trans htt' ht'T
      have htI : t ∈ Set.Icc s T := ⟨hst, htT⟩
      have ht'I : t' ∈ Set.Icc s T := ⟨le_trans hst htt', ht'T⟩
      have hdiff : ∀ x y : Phase, g t' x y - g t x y =
          beG (fun z z' => exactCoulombPhysicalKernel D N t' s z z') x y -
            beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y := by
        intro x y
        rw [hg_eq t' ht'I x y, hg_eq t htI x y]
      simp_rw [hdiff]
      have hbound := hNinc s hs t htI t' ⟨htt', ht'T⟩
      simpa [Ainc, d, μ] using hbound
    have htriple := lintegral_triple_sup_le (N := N) hN3 (μ := μ)
      (L := L0) (s := s) (A := Ainc) (d := d) (AL := AL) (Dd := Ddyad) (Mg := Mg)
      hL0 hd0 hAinc0 g hg_meas hg_cont hg_zero hMg0 hg_bd hcent hinc h hh hh_nonneg
      hAL0 hslice_int hrow hdyadD
    rw [hsumLT] at htriple
    let Rreal : Config N → ℝ := fun W =>
      Mg * ((N : ℝ)⁻¹) ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then h (W i) (W j) else 0
    let Rsup : Config N → ℝ≥0∞ := fun W => ENNReal.ofReal (Rreal W)
    let Bsup : Config N → ℝ≥0∞ := fun W =>
      ∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then
          ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            (sSup (Set.range fun t : Set.Icc s T =>
              ENNReal.ofReal
                ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖)) *
            ENNReal.ofReal (h (W i) (W k))
        else 0
    have hg_mg : ∀ t ∈ Set.Icc s T, ∀ x y : Phase, ‖g t x y‖ ≤ Mg := by
      intro t ht x y
      have ht0 : t ∈ softTimeInterval T0 :=
        ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
      rw [hg_eq t ht x y]
      have h1 := hMP N hN1 s hs0 t ht0 x y
      simpa [Mg, d] using h1
    have hae : ∀ᵐ W ∂(productLaw f s N),
        exactCoulombDiscTransportInnerSup D T N s W ≤ Rsup W + Bsup W := by
      filter_upwards [ae_isCollisionFree_productLaw D hs0 N] with W hW
      refine sSup_le ?_
      rintro y ⟨t, rfl⟩
      have ht0 : t.1 ∈ softTimeInterval T0 :=
        ⟨le_trans hs.1 t.2.1, t.2.2.trans hT⟩
      have hdecomp := exactCoulombDiscTransportTerm_eq_repeated_add_triple
        D hN2 hTpos hT hs ht0 hW
      have hpair_fun : (beG (fun z z' =>
          exactCoulombPhysicalKernel D N t.1 s z z')) = g t.1 := by
        funext x y
        exact (hg_eq t.1 t.2 x y).symm
      have hdecomp' : exactCoulombDiscTransportTerm D T N s t.1 W =
          forceRepeatedPairSum (g t.1) Lk N W + tripleDotSum (g t.1) Lk N W := by
        rw [hdecomp]
        rw [hpair_fun]
      have hrep_le : ENNReal.ofReal |forceRepeatedPairSum (g t.1) Lk N W| ≤ Rsup W := by
        have h1 := ofReal_forceRepeatedPairSum_le W (g t.1) Lk hMg0 (hg_mg t.1 t.2)
        simpa [Rsup, Rreal, h] using h1
      have htri_le : ENNReal.ofReal |tripleDotSum (g t.1) Lk N W| ≤ Bsup W := by
        have h1 := ofReal_tripleDotSum_le_sup_sum (s := s) (T := T) g Lk W t
        simpa [Bsup, h] using h1
      calc ENNReal.ofReal |exactCoulombDiscTransportTerm D T N s t.1 W|
          = ENNReal.ofReal
              |forceRepeatedPairSum (g t.1) Lk N W + tripleDotSum (g t.1) Lk N W| := by
            rw [hdecomp']
        _ ≤ ENNReal.ofReal |forceRepeatedPairSum (g t.1) Lk N W| +
              ENNReal.ofReal |tripleDotSum (g t.1) Lk N W| := by
            have h1 := ENNReal.ofReal_le_ofReal
              (abs_add_le (forceRepeatedPairSum (g t.1) Lk N W)
                (tripleDotSum (g t.1) Lk N W))
            rwa [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h1
        _ ≤ Rsup W + Bsup W := add_le_add hrep_le htri_le
    have hRmeas : Measurable Rsup := by
      have h1 := measurable_ofReal_weighted_pair_sum (N := N) (q := h) hh
        (Mg * ((N : ℝ)⁻¹) ^ 2) 1
      simpa [Rsup, Rreal] using h1
    have hDdyad0 : 0 ≤ Ddyad :=
      mul_nonneg hCDyad0 (log_one_div_add_one_nonneg hd0 hd1)
    have hsplit : (∫⁻ W : Config N, (Rsup W + Bsup W) ∂(productLaw f s N)) =
        (∫⁻ W : Config N, Rsup W ∂(productLaw f s N)) +
          (∫⁻ W : Config N, Bsup W ∂(productLaw f s N)) := by
      rw [lintegral_add_left hRmeas]
    have hrep_bound : (∫⁻ W : Config N, Rsup W ∂(productLaw f s N)) ≤
        ENNReal.ofReal (Mg * AL) := by
      have h1 := lintegral_repeated_kernel_sup_le (D := D) (N := N) hN3 (s := s) hs0
        (Mg := Mg) (Cρ := Cρ) hMg0 hCρ0 hρs hρint
      simpa [Rsup, Rreal, h, Lk, a, AL] using h1
    have htri_bound : (∫⁻ W : Config N, Bsup W ∂(productLaw f s N)) ≤
        ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (Ainc * Ddyad)) := by
      have hpi : productLaw f s N = Measure.pi (fun _ : Fin N => μ) := rfl
      rw [hpi]
      simpa [Bsup, Ddyad] using htriple
    have hR0 : 0 ≤ Mg * AL := mul_nonneg hMg0 hAL0
    have hTri0 : 0 ≤ Real.sqrt (N : ℝ) * AL * (Ainc * Ddyad) := by
      positivity
    calc (∫⁻ W : Config N,
          exactCoulombDiscTransportInnerSup D T N s W ∂(productLaw f s N))
        ≤ ∫⁻ W : Config N, (Rsup W + Bsup W) ∂(productLaw f s N) :=
          lintegral_mono_ae hae
      _ = (∫⁻ W : Config N, Rsup W ∂(productLaw f s N)) +
            (∫⁻ W : Config N, Bsup W ∂(productLaw f s N)) := hsplit
      _ ≤ ENNReal.ofReal (Mg * AL) +
            ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (Ainc * Ddyad)) :=
          add_le_add hrep_bound htri_bound
      _ = ENNReal.ofReal (Mg * AL +
            Real.sqrt (N : ℝ) * AL * (Ainc * Ddyad)) := by
          rw [ENNReal.ofReal_add hR0 hTri0]
      _ ≤ ENNReal.ofReal (Cbase * exactCoulombDiscardFactorLog σ N 1) :=
          ENNReal.ofReal_le_ofReal habsorb


/-- The combined discarded non-pairing estimate follows from the transport
bound and the production discarded quadratic bound.-/
theorem exactCoulombDiscNonPairingBound_proved
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombDiscNonPairingBound D T :=
  nonPairingBound_of_separate_closed D hT
    (exactCoulombDiscTransportBound_proved D hTpos hT)
    (exactCoulombDiscQuadraticBound_proved D hTpos hT)

end RieszChaos.ProofsB.E4Disc
