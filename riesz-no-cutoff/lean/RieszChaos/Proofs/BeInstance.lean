module

public import RieszChaos.Proofs.BeTerminal
public import RieszChaos.Proofs.BeOpenPos
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.RegKernelFamily
public import RieszChaos.Proofs.KernelP3
public import RieszChaos.Estimates.BackwardDefs

/-!
# The terminal kernel of the regularised backward data

Applies `bq_terminal` to a `RegularisedBackwardData` `D`: the clamped global kernel
`r ↦ K (kpProj 0 (T+1) r)` and the clamped operator `kpExt D.TR 0 (T+1)` satisfy the
hypotheses of `bq_terminal` on the fixed initial measure `vlasovMeasure f 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- The terminal kernel `q` of the regularised backward data `D`. -/
theorem be_terminal_data {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    ∃ q : ℝ → ℝ → Phase → Phase → ℝ,
      BqFam (vlasovMeasure f 0) (fun p : ℝ × ℝ => q p.1 p.2) ∧
      (∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
        q s r z z' = q s r z' z) ∧
      (∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
        IsSeparatelyCentredKernel (vlasovMeasure f 0) (q s r)) ∧
      (∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        D.Pkernel s t z z' = ∫ r in s..t, q s r z z' ∂volume) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  haveI : (vlasovMeasure f 0).IsOpenPosMeasure :=
    be_openPos_of_pos
      ((hbase.schwartz.contDiff 0 h0).continuous.measurable) (hbase.positive 0 h0)
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  set K := regularisedPulledBackKernel α χ R f D.base.Φ with hKdef
  have hrepIcc : ∀ t ∈ Icc (0 : ℝ) (T + 1), RepresentsIntegralOperator (K t) (D.TR t) :=
    D.regularisedPropagator.represents
  have hTc' : ContinuousOn D.TR (Icc (0 : ℝ) (T + 1)) :=
    rb_regTR_continuousOn hα hbase hχ hR D.base.frame D.regularisedPropagator.represents
  have hsmooth : SmoothKernelFamily (vlasovMeasure f 0) (Icc (0 : ℝ) (T + 1)) K :=
    rk_smoothFamily hα hbase D.base.frame hχ hR
  have hK := kp_global_of_smooth hab hsmooth
  have hTc : Continuous (kpExt D.TR 0 (T + 1)) :=
    hTc'.comp_continuous (kpProj_continuous 0 (T + 1)) (fun x => kpProj_mem hab x)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hM : ∀ r, ‖kpExt D.TR 0 (T + 1) r‖ ≤ C := fun r => hC _ (kpProj_mem hab r)
  have hV := kp_isProp (K := K) hrepIcc hTc' hab
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1) (K := K) (T := D.TR)
    D.regularisedPropagator hV hTc'
  have hUR : ∀ t ∈ Icc (0 : ℝ) (T + 1), ∀ s ∈ Icc (0 : ℝ) (T + 1),
      D.UR t s = pr_U (kpExt D.TR 0 (T + 1)) t s := fun t ht s hs => hid s hs t ht
  have hR' : ∀ r, RepresentsIntegralOperator (fun z z' => K (kpProj 0 (T + 1) r) z z')
      (kpExt D.TR 0 (T + 1) r) :=
    fun r => hrepIcc (kpProj 0 (T + 1) r) (kpProj_mem hab r)
  have hPk : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ t ∈ Icc (0 : ℝ) (T + 1),
      RepresentsIntegralOperator (D.Pkernel s t) (1 - (D.UR t s)† ∘L D.UR t s) :=
    fun s hs t ht => D.represents_Pkernel s hs t ht
  have hPkc : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ t ∈ Icc (0 : ℝ) (T + 1),
      Continuous fun p : Phase × Phase => D.Pkernel s t p.1 p.2 :=
    fun s hs t ht => (D.phase_contDiff s hs t ht).continuous
  have hPkb : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ t ∈ Icc (0 : ℝ) (T + 1),
      ∃ C : ℝ, ∀ z z', |D.Pkernel s t z z'| ≤ C := by
    obtain ⟨B, _, hB⟩ := D.bounded
    exact fun s hs t ht => ⟨B, fun z z' => hB s hs t ht z z'⟩
  exact bq_terminal (a := 0) (b := T + 1) hab (Kx := fun r => K (kpProj 0 (T + 1) r))
    (Tx := kpExt D.TR 0 (T + 1)) hK hTc (M := C) hM hR' (UR := D.UR) hUR
    (Pk := D.Pkernel) hPk hPkc hPkb

end RieszChaos.Proofs
