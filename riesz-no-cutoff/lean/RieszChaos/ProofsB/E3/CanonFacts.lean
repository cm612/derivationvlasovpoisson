module

public import RieszChaos.ProofsB.E3.CanonVolterra
public import RieszChaos.ProofsB.E3.GronwallMeas
public import RieszChaos.ProofsB.E3.SourceMin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma rowL2_le_of_abs_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hQc : Continuous fun p : Phase × Phase => Q p.1 p.2)
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (z : Phase) :
    rowL2 μ Q z ≤ C := by
  unfold rowL2
  have hcont_z' : Continuous (fun z' : Phase => Q z z') :=
    hQc.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun z' : Phase => (Q z z') ^ 2) μ := by
    refine Integrable.of_bound ((hcont_z'.pow 2).aestronglyMeasurable) (C ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
  have hle : ∫ z' : Phase, (Q z z') ^ 2 ∂μ ≤ ∫ _z' : Phase, C ^ 2 ∂μ := by
    refine integral_mono_ae hint (integrable_const (C ^ 2)) (Filter.Eventually.of_forall fun z' => ?_)
    simp only []
    rw [← sq_abs (Q z z')]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
  rw [integral_const, probReal_univ, one_smul] at hle
  have hle' : ∫ z' : Phase, (Q z z') ^ 2 ∂μ ≤ C ^ 2 := by simpa using hle
  calc Real.sqrt (∫ z' : Phase, (Q z z') ^ 2 ∂μ)
      ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hle'
    _ = C := Real.sqrt_sq hC0

lemma m6CanonP_bounded_on_R
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR0 : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-R) R,
      ∀ z z' : Phase, |m6CanonP hb hΦ N s t z z'| ≤ B := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hN0 : N ≠ 0 := by omega
  have hRs : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  let Tx : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    m6TX hb hΦ N
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦfields hT0 hχ hRs
  have hTc : Continuous Tx := m6TX_cont hb hΦ hN
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  obtain ⟨B, hB0, hB⟩ := kp10_bdd_R hK hTc hM hR0
  refine ⟨B, hB0, fun s hs t ht z z' => ?_⟩
  have hcanon : m6CanonP hb hΦ N s t z z' = kp10P hK Tx s t z z' := by
    simp only [m6CanonP]
    rw [dite_eq_right hN0]
  rw [hcanon]
  exact hB s hs t ht z z'

lemma m6CanonP_continuous_joint
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) :
    Continuous (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      m6CanonP hb hΦ N p.1.1 p.1.2 p.2.1 p.2.2) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hN0 : N ≠ 0 := by omega
  have hRs : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  let Tx : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    m6TX hb hΦ N
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦfields hT0 hχ hRs
  have hTc : Continuous Tx := m6TX_cont hb hΦ hN
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  have hcont := kp10_joint_cont hK hTc hM
  have heq : (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      m6CanonP hb hΦ N p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p : (ℝ × ℝ) × (Phase × Phase) => kp10P hK Tx p.1.1 p.1.2 p.2.1 p.2.2 := by
    funext p
    simp only [m6CanonP]
    rw [dite_eq_right hN0]
  rw [heq]
  exact hcont

lemma m6CanonP_continuous_fixed_t
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (Tau : ℝ) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      m6CanonP hb hΦ N q.1 Tau q.2.1 q.2.2) := by
  have h := (m6CanonP_continuous_joint hb hΦ hN).comp
    (f := fun q : ℝ × (Phase × Phase) => ((q.1, Tau), q.2))
    (by fun_prop)
  simpa [Function.comp_def] using h

lemma m6CanonP_rowL2_continuous_s
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (Tau : ℝ) (z : Phase) :
    Continuous (fun s : ℝ => rowL2 (vlasovMeasure f 0)
      (fun z z' => m6CanonP hb hΦ N s Tau z z') z) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hPjoint := m6CanonP_continuous_joint hb hΦ hN
  have hinner_cont : Continuous (fun s : ℝ =>
      ∫ z' : Phase, (m6CanonP hb hΦ N s Tau z z') ^ 2 ∂(vlasovMeasure f 0)) := by
    rw [continuous_iff_continuousAt]
    intro s0
    set R : ℝ := |s0| + |Tau| + 1 with hRdef
    have hR0 : 0 ≤ R := by positivity
    have hs0_strict : -R < s0 ∧ s0 < R := by
      constructor <;> linarith [neg_abs_le s0, le_abs_self s0, abs_nonneg Tau]
    have hTauR : Tau ∈ Set.Icc (-R) R := by
      constructor <;> linarith [neg_abs_le Tau, le_abs_self Tau, abs_nonneg s0]
    have hmem : Set.Ioo (-R) R ∈ 𝓝 s0 := Ioo_mem_nhds hs0_strict.1 hs0_strict.2
    obtain ⟨B, hB0, hB⟩ := m6CanonP_bounded_on_R hb hΦ hN hR0
    refine continuousAt_of_dominated (μ := vlasovMeasure f 0)
      (F := fun s z' => (m6CanonP hb hΦ N s Tau z z') ^ 2)
      (bound := fun _ => B ^ 2) ?_ ?_ (integrable_const (B ^ 2)) ?_
    · filter_upwards [hmem] with s hs
      have hsI : s ∈ Set.Icc (-R) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hcont_z' : Continuous (fun z' : Phase => m6CanonP hb hΦ N s Tau z z') := by
        have h := hPjoint.comp
          (f := fun z' : Phase => (((s, Tau), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
          (by fun_prop)
        simpa [Function.comp_def] using h
      exact (hcont_z'.pow 2).aestronglyMeasurable
    · filter_upwards [hmem] with s hs
      filter_upwards with z'
      have hsI : s ∈ Set.Icc (-R) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB s hsI Tau hTauR z z') 2
    · filter_upwards with z'
      have hcont_s : Continuous (fun s : ℝ => m6CanonP hb hΦ N s Tau z z') := by
        have h := hPjoint.comp
          (f := fun s : ℝ => (((s, Tau), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
          (by fun_prop)
        simpa [Function.comp_def] using h
      exact (hcont_s.pow 2).continuousAt
  have hsqrt := hinner_cont.sqrt
  simpa [rowL2] using hsqrt

end RieszChaos.ProofsB.SoftGrad
