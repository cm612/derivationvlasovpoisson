module

public import RieszChaos.ProofsB.SoftReverse.Sde3Identity
public import RieszChaos.ProofsB.SoftReverse.Sdu2
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.Sde4C

/-! # `sde3_expansion'`: the second order expansion with `hL` and `htr` discharged (prefix `sde3_`)

`hL` comes from `sdu_P_dbd`, applied to the clamped operator family `kpExt O.Tt 0 T` with the
constant `max C' C₁` (`C'` from `sdk2_ker`, `C₁` the constant of `O`); `htr` comes from `sde4_trace`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace
open RieszChaos RieszChaos.Proofs

namespace RieszChaos.ProofsB

/-- `SdoKer` is monotone in its constant. -/
lemma sde3_SdoKer_mono {C₁ C₂ d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (h : SdoKer C₁ d T μ W) (hle : C₁ ≤ C₂) : SdoKer C₂ d T μ W :=
  { C'_one := le_trans h.C'_one hle
    d_pos := h.d_pos
    d_le := h.d_le
    T_pos := h.T_pos
    T_le := h.T_le
    wk := h.wk
    sup := fun s hs z z' => (h.sup s hs z z').trans (div_le_div_of_nonneg_right hle (sq_nonneg d))
    row := fun s hs z => (h.row s hs z).trans hle
    col := fun s hs z' => (h.col s hs z').trans hle
    time := fun s hs t ht z z' => (h.time s hs t ht z z').trans (div_le_div_of_nonneg_right hle h.d_pos.le) }

/-- **The second order expansion with `hL` and `htr` discharged.** -/
theorem sde3_expansion' {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S) (hN : 2 ≤ N)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
        - RieszChaos.m (A_t_R O.U t)
      = -(∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
          (sdeξ Φ S s Z))
        + ∫ s in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont hD h0).measurable (hD.pos 0 h0)
  have hT : 0 ≤ T := hD.T_pos.le
  obtain ⟨C', -, hker⟩ := sdk2_ker C
  have hK : SdoKer (max C' C₁) d T (vlasovMeasure g 0) (sdyW χ d g Φ) :=
    sde3_SdoKer_mono (hker d T χ g Φ hD) (le_max_left C' C₁)
  -- hL from the uniform phase-derivative bound
  have hTc : Continuous (kpExt O.Tt 0 T) :=
    O.T_cont.comp_continuous (kpProj_continuous 0 T) (fun r => kpProj_mem hT r)
  have hM : ∀ r, ‖kpExt O.Tt 0 T r‖ ≤ max C' C₁ :=
    fun r => (O.T_norm _ (kpProj_mem hT r)).trans (le_max_right _ _)
  have hR : ∀ r, RepresentsIntegralOperator (fun z z' => sdyW χ d g Φ (kpProj 0 T r) z z')
      (kpExt O.Tt 0 T r) :=
    fun r => O.T_rep _ (kpProj_mem hT r)
  have hfix : ∀ r, kpExt O.Tt 0 T (kpProj 0 T r) = kpExt O.Tt 0 T r := by
    intro r
    unfold kpExt
    rw [kpProj_of_mem (kpProj_mem hT r)]
  obtain ⟨L, hLb⟩ := sdu_P_dbd hK hTc hM hR hfix O
  -- htr from the trace identity
  have hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase,
      |sdyW χ d g Φ s a b| ≤ (sdk_W_bound C).choose / d ^ 2 := by
    intro s hs a b
    exact ((sdk_W_bound C).choose_spec.2 d T χ g Φ hD s hs a b).2
  have htr := (sde4_trace O (sdk_W_jointCont hD) hWb ht).2
  exact sde3_expansion hD hS hN O Z ht ⟨L, fun s hs z z' => hLb s hs t ht z z'⟩ htr

end RieszChaos.ProofsB
