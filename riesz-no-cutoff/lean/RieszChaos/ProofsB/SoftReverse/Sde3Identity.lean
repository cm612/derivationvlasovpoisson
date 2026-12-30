module

public import RieszChaos.ProofsB.SoftReverse.Sde3Bound
public import RieszChaos.ProofsB.SoftReverse.Sde2Expansion
public import RieszChaos.ProofsB.SoftReverse.Sde4C
public import RieszChaos.ProofsB.SoftReverse.SdeLogD
public import RieszChaos.ProofsB.SoftReverse.SdkWk1
public import RieszChaos.ProofsB.SoftReverse.SdkWk2
public import RieszChaos.ProofsB.SoftReverse.Sde3Cont

/-! # The second order identity `hid` and the expansion `sde3_expansion` (prefix `sde3_`, T7)

`sde3_identity` proves the hypothesis `hid` of `sde2_expansion` as a theorem: the FTC for
`s ↦ pKA(P_{s,t})(ξ_s)` with integrand `sde3B`, bounded by `sde3_B_bound` and continuous by
`sde3_pKA_contOn`. `sde3_expansion` is `sde2_expansion` with `hid` and all integrability
hypotheses discharged; `htr` stays a hypothesis. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The identity `hid` of `sde2_expansion`, proved from the derivative and bound of `sde3B`. -/
theorem sde3_identity {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (hL : ∃ L : ℝ, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P s t p.1 p.2) (z, z')‖ ≤ L) :
    pairKernelAverage (O.P t t) (sdeξ Φ S t Z) - pairKernelAverage (O.P 0 t) Z
      = ∫ s in (0 : ℝ)..t, sde3B S O t Z s := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hsubI : Icc 0 t ⊆ softTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans htT⟩
  have hG : ContinuousOn (fun p : ℝ × (Phase × Phase) => O.P p.1 t p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × (Phase × Phase) => ((p.1, t), p.2))
        (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      Continuous.continuousOn (by fun_prop)
    have hmap : MapsTo (fun p : ℝ × (Phase × Phase) => ((p.1, t), p.2))
        (softTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
        ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))) :=
      fun p hp => ⟨⟨hp.1, ht⟩, mem_univ _⟩
    exact O.P_cont.comp hc hmap
  have hFc : ContinuousOn (fun s => pairKernelAverage (O.P s t) (sdeξ Φ S s Z))
      (softTimeInterval T) :=
    sde3_pKA_contOn (G := fun s a b => O.P s t a b) (fun s => sdeξ Φ S s Z) hG
      (sde3_xi_continuousOn hD hS Z)
  have hderiv : ∀ r ∈ Ioo 0 t, HasDerivAt (fun s => pairKernelAverage (O.P s t) (sdeξ Φ S s Z))
      (sde3B S O t Z r) r :=
    fun r hr => sde3_F_hasDeriv_B hD hS O Z ht ⟨hr.1, hr.2.trans_le htT⟩
  obtain ⟨M, hM⟩ := sde3_B_bound (S := S) hD O Z ht hL
  have hbd : ∀ r ∈ Ioo 0 t, |sde3B S O t Z r| ≤ M :=
    fun r hr => hM r ⟨hr.1, hr.2.trans_le htT⟩
  have hftc := sde_ftc_of_hasDeriv (F := fun s => pairKernelAverage (O.P s t) (sdeξ Φ S s Z))
    (f := sde3B S O t Z) (M := M) ht0 (hFc.mono hsubI) hderiv hbd
  rw [hftc]
  simp only [sde3_xi_zero hD hS Z]

/-- Interval integrability of a function continuous on the time interval. -/
lemma sde3_int_of_contOn {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {u : ℝ → ℝ}
    (hu : ContinuousOn u (softTimeInterval T)) : IntervalIntegrable u volume 0 t :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le ht0]
    exact hu.mono (fun r hr => ⟨hr.1, hr.2.trans htT⟩))

/-- **The second order expansion with `hid` and the integrability hypotheses discharged.**
`htr` (the trace identity) stays a hypothesis. -/
theorem sde3_expansion {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S) (hN : 2 ≤ N)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (hL : ∃ L : ℝ, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P s t p.1 p.2) (z, z')‖ ≤ L)
    (htr : ∫ s in (0 : ℝ)..t, ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z'
        ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0) = RieszChaos.m (A_t_R O.U t)) :
    pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
        - RieszChaos.m (A_t_R O.U t)
      = -(∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
          (sdeξ Φ S s Z))
        + ∫ s in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  obtain ⟨C1, hC1, hW⟩ := sdk_W_bound C
  have hdpos := hD.d_pos
  have hBw : 0 ≤ C1 / d ^ 2 := by positivity
  have hCp : 0 ≤ C₁ / d := (abs_nonneg _).trans (O.P_sup 0 h0 t ht 0 0)
  have hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |sdyW χ d g Φ s a b| ≤ C1 / d ^ 2 :=
    fun s hs a b => (hW d T χ g Φ hD s hs a b).2
  have hPb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |O.P s t a b| ≤ C₁ / d :=
    fun s hs a b => O.P_sup s hs t ht a b
  -- the integrand `B` and its integrability
  have hderiv : ∀ r ∈ Ioo 0 t, HasDerivAt (fun s => pairKernelAverage (O.P s t) (sdeξ Φ S s Z))
      (sde3B S O t Z r) r :=
    fun r hr => sde3_F_hasDeriv_B hD hS O Z ht ⟨hr.1, hr.2.trans_le htT⟩
  obtain ⟨M, hM⟩ := sde3_B_bound (S := S) hD O Z ht hL
  have hbd : ∀ r ∈ Ioo 0 t, |sde3B S O t Z r| ≤ M :=
    fun r hr => hM r ⟨hr.1, hr.2.trans_le htT⟩
  have hIB : IntervalIntegrable (fun s => sde3B S O t Z s) volume 0 t :=
    sde_intervalIntegrable_of_hasDeriv ht0 hderiv hbd
  -- continuity of the sdyB pairing, the trace integrand and the velocity term
  have hGB : ContinuousOn (fun p : ℝ × (Phase × Phase) => sdyB χ d g Φ p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h1 := sdk_W_jointCont hD
    have hc : ContinuousOn (fun p : ℝ × (Phase × Phase) => (p.1, (p.2.2, p.2.1)))
        (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      Continuous.continuousOn (by fun_prop)
    have hmap : MapsTo (fun p : ℝ × (Phase × Phase) => (p.1, (p.2.2, p.2.1)))
        (softTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
        (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × (Phase × Phase) => sdyW χ d g Φ p.1 p.2.2 p.2.1)
        (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      ContinuousOn.comp (g := fun P : ℝ × (Phase × Phase) => sdyW χ d g Φ P.1 P.2.1 P.2.2)
        (f := fun p : ℝ × (Phase × Phase) => (p.1, (p.2.2, p.2.1))) h1 hc hmap
    unfold sdyB
    exact h1.add h2
  have hpKB : ContinuousOn (fun s => pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z))
      (softTimeInterval T) :=
    sde3_pKA_contOn (G := fun s a b => sdyB χ d g Φ s a b) (fun s => sdeξ Φ S s Z) hGB
      (sde3_xi_continuousOn hD hS Z)
  have hC : ContinuousOn (fun s => ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z'
      ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)) (softTimeInterval T) :=
    sde3_C_contOn (μ := vlasovMeasure g 0) ht hBw hCp (sdk_W_jointCont hD) hWb O.P_cont hPb
  have hpos : Continuous (position : Phase → Pos) := continuous_fst
  have hcontS : Continuous (fun τ : ℝ => S τ Z) :=
    continuous_iff_continuousAt.2 (fun τ => (hS.deriv τ Z).continuousAt)
  have hinner : ∀ i : Fin N, ContinuousOn (fun s =>
      ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ)
      (softTimeInterval T) := by
    intro i
    have hSi : Continuous (fun τ : ℝ => S τ Z i) := (continuous_apply i).comp hcontS
    have hcV : Continuous (fun τ : ℝ => (τ, S τ Z i)) := continuous_id.prodMk hSi
    have hcP : Continuous (fun τ : ℝ => (τ, position (S τ Z i))) :=
      continuous_id.prodMk (hpos.comp hSi)
    have hv := (sdk_score_continuousOn hD).comp hcV.continuousOn (fun τ hτ => ⟨hτ, mem_univ _⟩)
    have hf := (sdk_field_continuousOn hD).comp hcP.continuousOn (fun τ hτ => ⟨hτ, mem_univ _⟩)
    exact hv.inner hf
  have hII_cont : ContinuousOn (fun s => (N : ℝ)⁻¹ * ∑ i : Fin N,
      ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ)
      (softTimeInterval T) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => hinner i)
  obtain ⟨hIC, -⟩ := sde4_trace O (sdk_W_jointCont hD) hWb ht
  have hIA : IntervalIntegrable (fun s => -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
      + (N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ)
      volume 0 t :=
    ((sde3_int_of_contOn ht0 htT hpKB).neg).add (sde3_int_of_contOn ht0 htT hII_cont)
  have heqE : (fun s => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
      (sdeξ Φ S s Z)) = fun s => sde3B S O t Z s
        + pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
        + ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0) := by
    funext s
    unfold sde3B
    ring
  have hIE : IntervalIntegrable (fun s => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
      (O.P s t) (sdeξ Φ S s Z)) volume 0 t := by
    rw [heqE]
    exact (hIB.add (sde3_int_of_contOn ht0 htT hpKB)).add (sde3_int_of_contOn ht0 htT hC)
  exact sde2_expansion hD hS hN O Z ht (sde3_identity hD hS O Z ht hL) htr hIA hIB hIC hIE
    (sde3_int_of_contOn ht0 htT hII_cont)

end RieszChaos.ProofsB
