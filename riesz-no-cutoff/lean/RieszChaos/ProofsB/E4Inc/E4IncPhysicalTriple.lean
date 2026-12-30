module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalEstimates
public import RieszChaos.ProofsB.E4Inc.E4IncForceSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Measurability of the physical regularised force kernel. -/
lemma regularisedForceKernel_measurable
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {R : ℝ} (hR : 0 < R) :
    Measurable (Function.uncurry (fun z z' : Phase =>
      regularisedForceKernel 2 χ R f s z z')) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  let G : Pos → Pos := regularisedKernel 2 χ R
  have hGm : Measurable G := pr_regKernel_measurable hχ hR
  have hK : Measurable (fun p : Phase × Phase => G (position p.1 - position p.2)) := by
    have hpos1 : Measurable (fun p : Phase × Phase => (p.1).1) :=
      measurable_fst.comp measurable_fst
    have hpos2 : Measurable (fun p : Phase × Phase => (p.2).1) :=
      measurable_fst.comp measurable_snd
    exact hGm.comp (hpos1.sub hpos2)
  have hEm : Measurable (fun x : Pos => regularisedRieszField 2 χ R f s x) := by
    have h := ecm1_kernel_field_measurable hf hs hGm
    simpa [regularisedRieszField, G] using h
  have hE : Measurable (fun p : Phase × Phase =>
      regularisedRieszField 2 χ R f s (position p.1)) :=
    hEm.comp (measurable_fst.comp measurable_fst)
  have hsub := hK.sub hE
  change Measurable (fun p : Phase × Phase =>
    regularisedKernel 2 χ R (position p.1 - position p.2) -
      regularisedRieszField 2 χ R f s (position p.1))
  exact hsub

/-- Pointwise bound on the regularised force kernel. -/
lemma regularisedForceKernel_norm_le
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {R : ℝ} (hR : 0 < R) (z z' : Phase) :
    ‖regularisedForceKernel 2 χ R f s z z'‖ ≤ 2 * R ^ (-2 : ℝ) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ R y‖ ≤ R ^ (-2 : ℝ) :=
    fun y => pr_regKernel_bound hα hχ hR y
  have hE := ecm1_kernel_field_bound hf (ec_frameFields D) hT0 hs hKb (position z)
  have hsub := norm_sub_le
    (regularisedKernel 2 χ R (position z - position z'))
    (regularisedRieszField 2 χ R f s (position z))
  calc ‖regularisedForceKernel 2 χ R f s z z'‖
      = ‖regularisedKernel 2 χ R (position z - position z') -
          regularisedRieszField 2 χ R f s (position z)‖ := rfl
    _ ≤ ‖regularisedKernel 2 χ R (position z - position z')‖ +
          ‖regularisedRieszField 2 χ R f s (position z)‖ := hsub
    _ ≤ R ^ (-2 : ℝ) + R ^ (-2 : ℝ) := add_le_add (hKb _) hE
    _ = 2 * R ^ (-2 : ℝ) := by ring

/-- Centring of the physical regularised force kernel in its second variable
under `vlasovMeasure f s`. -/
lemma regularisedForceKernel_centred
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {R : ℝ} (hR : 0 < R) (z : Phase) :
    ∫ z' : Phase, regularisedForceKernel 2 χ R f s z z'
      ∂(vlasovMeasure f s) = 0 := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hGm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
  have hGb : ∀ y : Pos, ‖regularisedKernel 2 χ R y‖ ≤ R ^ (-2 : ℝ) :=
    fun y => pr_regKernel_bound hα hχ hR y
  have h := ecm1_mean_second_bounded hf (ec_frameFields D) hT0 hs hGm hGb (position z)
  simpa [regularisedForceKernel, regularisedRieszField, position] using h

/-- **Common-label conditioned three-particle estimate, physical form.**  For
the physical increment kernel `Q = P_{s,t'} - P_{s,t}` in time-`s` variables
and the centred regularised force kernel at cutoff `a`, if the velocity
gradient of `Q` has a uniform bound `Mg`, centred second slot, and squared
`L²` norm at most `Rg`, and the force kernel has row/column squared `L²` bounds
at most `C₀ a⁻¹`, then the normalized distinct-triple sum satisfies the
explicit `a⁻¹ Rg` bound, equivalently `L²` norm at most
`C a⁻¹ᐟ² ‖∇Q‖₂`. -/
theorem physIncrement_triple_centred_sq_le {N : ℕ} (hN : 2 ≤ N)
    (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    {Mg C0 Rg a : ℝ} (ha : 0 < a) (hC00 : 0 ≤ C0) (hRg0 : 0 ≤ Rg)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (hg_int : ∫ x : Phase, ∫ y : Phase,
        ‖beG (physIncrementKernel D N s t t') x y‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ z : Phase,
        ‖regularisedForceKernel 2 χ a f s x z‖ ^ 2 ∂(vlasovMeasure f s) ≤
      C0 * a ^ (-1 : ℝ))
    (hL_col : ∀ z : Phase, ∫ x : Phase,
        ‖regularisedForceKernel 2 χ a f s x z‖ ^ 2 ∂(vlasovMeasure f s) ≤
      C0 * a ^ (-1 : ℝ)) :
    ∫ W : Fin N → Phase,
        (tripleDotSum (beG (physIncrementKernel D N s t t'))
          (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) N W) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
      ((Real.sqrt 6 + Real.sqrt 2) ^ 2 * C0) * a ^ (-1 : ℝ) * Rg := by
  have hNpos : 0 < N := by omega
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs0).map_eq
    rw [← hmap]
    infer_instance
  have hgm : Measurable (Function.uncurry (fun x y : Phase =>
      beG (physIncrementKernel D N s t t') x y)) := by
    have h := beG_physIncrementKernel_measurable (N := N) D hs0 ht0 ht'0
    change Measurable (fun p : Phase × Phase =>
      beG (physIncrementKernel D N s t t') p.1 p.2)
    exact h
  have hLm : Measurable (Function.uncurry (fun x y : Phase =>
      regularisedForceKernel 2 χ a f s x y)) :=
    regularisedForceKernel_measurable D hs0 ha
  have hLb : ∀ x z : Phase, ‖regularisedForceKernel 2 χ a f s x z‖ ≤ 2 * a ^ (-2 : ℝ) :=
    fun x z => regularisedForceKernel_norm_le D hs0 ha x z
  have hg_cent : ∀ x : Phase,
      ∫ y : Phase, beG (physIncrementKernel D N s t t') x y
        ∂(vlasovMeasure f s) = 0 :=
    fun x => beG_physIncrementKernel_centred D (by omega) hs0 ht0 ht'0 hQg_bd x
  have hL_cent : ∀ x : Phase,
      ∫ z : Phase, regularisedForceKernel 2 χ a f s x z
        ∂(vlasovMeasure f s) = 0 :=
    fun x => regularisedForceKernel_centred D hs0 ha x
  exact tripleDotSum_conditioned_sq_le hN (μ := vlasovMeasure f s)
    (fun x y : Phase => beG (physIncrementKernel D N s t t') x y)
    (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)
    hgm hLm hC00 hQg_bd hLb hg_cent hL_cent ha hRg0 hg_int hL_row hL_col

/-- **Repeated-pair centred residual estimate, physical form.**  For the
physical increment kernel `Q = P_{s,t'} - P_{s,t}` and the truncated force
kernel `K^a`, the reconstructed repeated-pair fluctuation has squared `L²`
norm at most `80 N⁻² a⁻⁴ Rg`, i.e. `L²` norm at most
`C N⁻¹ a⁻² ‖∇Q‖₂`. -/
theorem physIncrement_forceRepeatedPair_truncated_residual_sq_le {N : ℕ} (hN : 2 ≤ N)
    (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    {a Mg Rg : ℝ} (ha : 0 < a) (hMg0 : 0 ≤ Mg)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (hg_int : Integrable (fun p : Phase × Phase =>
        ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2)
        ((vlasovMeasure f s).prod (vlasovMeasure f s)))
    (hg_le : ∫ p : Phase × Phase,
        ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Rg) :
    ∫ W : Fin N → Phase,
        (forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
            (truncatedForceKernel χ a) N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean (vlasovMeasure f s)
                  (fun x y : Phase =>
                    inner ℝ (beG (physIncrementKernel D N s t t') x y)
                      (truncatedForceKernel χ a x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean (vlasovMeasure f s)
                  (fun x y : Phase =>
                    inner ℝ (beG (physIncrementKernel D N s t t') x y)
                      (truncatedForceKernel χ a x y)) (W i) +
              pairOverallMean (vlasovMeasure f s)
                (fun x y : Phase =>
                  inner ℝ (beG (physIncrementKernel D N s t t') x y)
                    (truncatedForceKernel χ a x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * (a ^ (-2 : ℝ)) ^ 2 * Rg) := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs0).map_eq
    rw [← hmap]
    infer_instance
  have hgm : Measurable (Function.uncurry (fun x y : Phase =>
      beG (physIncrementKernel D N s t t') x y)) := by
    have h := beG_physIncrementKernel_measurable (N := N) D hs0 ht0 ht'0
    change Measurable (fun p : Phase × Phase =>
      beG (physIncrementKernel D N s t t') p.1 p.2)
    exact h
  exact forceRepeatedPairSum_truncatedForce_residual_sq_le
    (N := N) (μ := vlasovMeasure f s) hN (D.base.cutoff) ha
    (fun x y : Phase => beG (physIncrementKernel D N s t t') x y)
    hgm hMg0 hQg_bd hg_int hg_le

end RieszChaos.ProofsB.E4Inc
