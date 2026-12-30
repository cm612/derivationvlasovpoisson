module

public import RieszChaos.ProofsB.SoftReverse.Sdvd0Stmt

/-! # V2 `sdvd_rem`: the remainder clause of `RvsSoftInput` from V1 and `sdsb_nostop` (prefix `sdvd_`)

For `t ∈ (0,T]` the log-density deviation at `Z = S t Z₀` equals `-R̃(S t Z₀)`. The event
`{ε < |R̃(S t Z₀)|}` splits into the non-stopping event `E` of `sdsb_nostop` and the good event
`G ∩ {ε < |R̃|}`, and Markov's inequality on `G` with the V1 bound `δ_N` gives the bound.
For `t = 0` the deviation vanishes identically (`Rt N 0 = 0`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- **V2 `sdvd_rem`.** `SdvRemStmt` from the V1 bound `SdvDevStmt` and `SdvNoStopStmt`. -/
theorem sdvd_rem (hDev : SdvDevStmt) (hNo : SdvNoStopStmt) : SdvRemStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T₁a, hT₁a, hNo'⟩ := hNo σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T₁b, hT₁b, hDev'⟩ := hDev σ T0 χ B hσ0 hσ hT0 hχ
  refine ⟨min T₁a T₁b, lt_min hT₁a hT₁b, ?_⟩
  intro T hTpos hTT₁ hTT0 f fd h S C Φ hF C₂ K Rt hRt ε hε η hη
  have hTa : T ≤ T₁a := le_trans hTT₁ (min_le_left _ _)
  have hTb : T ≤ T₁b := le_trans hTT₁ (min_le_right _ _)
  obtain ⟨δ, hδ, hδb⟩ := hDev' T hTpos hTb hTT0 f fd h S C Φ hF C₂
  have hEN := hNo' T hTpos hTa hTT0 f fd h S hF.1 (η / 2) (by positivity)
  have hδev := hδ.eventually (gt_mem_nhds (show (0 : ℝ) < ε * η / 2 by positivity))
  filter_upwards [hEN, hδev, eventually_ge_atTop 2] with N hEN' hδN hN2
  intro t ht r hr
  have hN1 : 1 ≤ N := by omega
  have hD : SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N) := hF.2 N hN1
  have hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N) := hF.1 N
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hTpos.le⟩
  have hρm : Measurable (sdvaRho (S N) (fd N) t) := (sdva_density hD hS ht).1
  have hid := hRt.1 N t r hr
  have hProb : IsProbabilityMeasure (oneParticleMeasure (f 0)) := by
    have := hD.prob 0 h0
    rw [← h.same_initial N]
    exact this
  haveI : IsFiniteMeasure (initialProductLaw (f 0) N) := by
    unfold initialProductLaw productMeasure
    infer_instance
  have hSt : Measurable (S N t) := hS.measurable t
  -- measurability of the pair statistic
  have hpk : Measurable (fun Z : Config N => pairKernelAverage r.H Z) := by
    unfold pairKernelAverage
    refine measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, if_true]
      have hp : Measurable (fun Z : Config N => (Z i, Z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have hc : Measurable (fun Z : Config N => Function.uncurry r.H (Z i, Z j)) :=
        r.meas.comp hp
      exact hc
    · simp only [hij, ite_false]
      exact measurable_const
  have hf : Measurable (fun Z : Config N => |Real.log (sdvaRho (S N) (fd N) t Z)
      + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|) :=
    continuous_abs.measurable.comp ((hρm.log.add_const _).add hpk)
  have hA : MeasurableSet {Z : Config N | ε < |Real.log (sdvaRho (S N) (fd N) t Z)
      + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|} :=
    measurableSet_lt measurable_const hf
  have hmap : particleLaw (S N) (f 0) t {Z : Config N | ε < |Real.log (sdvaRho (S N) (fd N) t Z)
      + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|}
      = initialProductLaw (f 0) N ((S N t) ⁻¹' {Z : Config N | ε < |Real.log
          (sdvaRho (S N) (fd N) t Z) + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|}) := by
    unfold particleLaw pushforwardLaw
    exact Measure.map_apply hSt hA
  rw [hmap]
  rcases eq_or_lt_of_le ht.1 with h00 | htpos
  · -- `t = 0`: the deviation vanishes, the event is empty
    subst h00
    have hempty : (S N 0) ⁻¹' {Z : Config N | ε < |Real.log (sdvaRho (S N) (fd N) 0 Z)
        + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|} = ∅ := by
      ext Z₀
      simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      have hz := hid (S N 0 Z₀)
      rw [hRt.2.1 N (S N 0 Z₀)] at hz
      have : Real.log (sdvaRho (S N) (fd N) 0 (S N 0 Z₀)) + RieszChaos.m r.𝒞
          + pairKernelAverage r.H (S N 0 Z₀) = 0 := by
        rw [hz]; ring
      rw [this, abs_zero]
      exact hε.le
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    exact hη.le
  · -- `0 < t ≤ T`
    obtain ⟨Ot, hOt⟩ := hRt.2.2 N t ⟨htpos, ht.2⟩
    set G := sdvdGood (S N) (fd N) (f 0) T (sdvdGamma σ * Real.log N) with hGdef
    set E := {Z₀ : Config N | ∃ t' ∈ softTimeInterval T,
        sdvdGamma σ * Real.log N ≤ pathLogRatio (S N) (fd N) (f 0) t' Z₀} with hEdef
    set R : Config N → ℝ := fun Z₀ => sdvdRem (S N) Ot (S N t Z₀) with hRdef
    set S' := G ∩ {Z₀ : Config N | ε < |R Z₀|} with hS'def
    have hsub : (S N t) ⁻¹' {Z : Config N | ε < |Real.log (sdvaRho (S N) (fd N) t Z)
        + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|} ⊆ E ∪ S' := by
      intro Z₀ hZ
      have hZ' : ε < |Real.log (sdvaRho (S N) (fd N) t (S N t Z₀))
          + RieszChaos.m r.𝒞 + pairKernelAverage r.H (S N t Z₀)| := hZ
      have hval : Real.log (sdvaRho (S N) (fd N) t (S N t Z₀))
          + RieszChaos.m r.𝒞 + pairKernelAverage r.H (S N t Z₀) = -R Z₀ := by
        rw [hid (S N t Z₀), hRdef]
        simp only
        rw [hOt (S N t Z₀)]
        ring
      rw [hval, abs_neg] at hZ'
      by_cases hE : Z₀ ∈ E
      · exact Or.inl hE
      · right
        refine ⟨?_, hZ'⟩
        intro u hu
        by_contra hc
        push_neg at hc
        exact hE ⟨u, hu, hc.le⟩
    -- Markov inequality on the good event
    have hmeasR : Measurable (fun Z₀ : Config N => ENNReal.ofReal |R Z₀|) := by
      have hM := (hδb N hN2 t ⟨htpos, ht.2⟩ Ot).1
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hM)
    have hmarkov : ENNReal.ofReal ε * (initialProductLaw (f 0) N) S'
        ≤ ∫⁻ Z₀ in S', ENNReal.ofReal |R Z₀| ∂(initialProductLaw (f 0) N) := by
      rw [← setLIntegral_const]
      apply setLIntegral_mono hmeasR
      intro Z₀ hZ
      exact ENNReal.ofReal_le_ofReal (le_of_lt hZ.2)
    have hbig := (hδb N hN2 t ⟨htpos, ht.2⟩ Ot).2
    have hGmono : ∫⁻ Z₀ in S', ENNReal.ofReal |R Z₀| ∂(initialProductLaw (f 0) N)
        ≤ ∫⁻ Z₀ in G, ENNReal.ofReal |R Z₀| ∂(initialProductLaw (f 0) N) :=
      lintegral_mono_set Set.inter_subset_left
    have hkey : ENNReal.ofReal ε * (initialProductLaw (f 0) N) S' ≤ ENNReal.ofReal (δ N) :=
      hmarkov.trans (hGmono.trans hbig)
    have hx : ((initialProductLaw (f 0) N) S').toReal < η / 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkey
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
        ENNReal.toReal_ofReal' ] at h1
      have hmax : max (δ N) 0 < ε * η / 2 := max_lt hδN (by positivity)
      have h2 : ε * ((initialProductLaw (f 0) N) S').toReal < ε * (η / 2) := by
        linarith [show ε * η / 2 = ε * (η / 2) by ring]
      exact lt_of_mul_lt_mul_left h2 hε.le
    have hunion : (initialProductLaw (f 0) N) ((S N t) ⁻¹' {Z : Config N | ε < |Real.log
          (sdvaRho (S N) (fd N) t Z) + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|})
        ≤ (initialProductLaw (f 0) N) E + (initialProductLaw (f 0) N) S' :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hfin : (initialProductLaw (f 0) N) E + (initialProductLaw (f 0) N) S' ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    calc ((initialProductLaw (f 0) N) ((S N t) ⁻¹' {Z : Config N | ε < |Real.log
          (sdvaRho (S N) (fd N) t Z) + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|})).toReal
        ≤ ((initialProductLaw (f 0) N) E + (initialProductLaw (f 0) N) S').toReal :=
          ENNReal.toReal_mono hfin hunion
      _ = ((initialProductLaw (f 0) N) E).toReal + ((initialProductLaw (f 0) N) S').toReal :=
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      _ ≤ η := by linarith [hEN']

end RieszChaos.ProofsB
