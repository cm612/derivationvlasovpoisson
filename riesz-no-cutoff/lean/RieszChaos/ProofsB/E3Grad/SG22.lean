module

public import RieszChaos.ProofsB.E3Grad.SG21
public import RieszChaos.ProofsB.E3.RowMain
public import RieszChaos.ProofsB.E3.SingleRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

noncomputable def Kglob (T0 : ℝ) (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (u : ℝ) (z z' : Phase) : ℝ :=
  regularisedPulledBackKernel 2 χ d f Φ (kpProj 0 T0 u) z z'

noncomputable def Pglob (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) (N : ℕ) (Tau : ℝ) (u : ℝ)
    (z z' : Phase) : ℝ :=
  m6CanonP hb hΦ N (kpProj 0 T0 u) Tau z z'

lemma Kglob_eq_on_soft (hb : ExactCoulombBase σ T0 χ f) {d : ℝ} {u : ℝ}
    (hu : u ∈ softTimeInterval T0) (z z' : Phase) :
    Kglob T0 χ d f Φ u z z' = regularisedPulledBackKernel 2 χ d f Φ u z z' := by
  unfold Kglob
  rw [kpProj_of_mem hu]

lemma Pglob_eq_on_soft (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} {Tau u : ℝ}
    (hu : u ∈ softTimeInterval T0) (z z' : Phase) :
    Pglob hb hΦ N Tau u z z' = m6CanonP hb hΦ N u Tau z z' := by
  unfold Pglob
  rw [kpProj_of_mem hu]

set_option maxHeartbeats 790000 in
lemma Kglob_continuous (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      Kglob T0 χ d f Φ q.1 q.2.1 q.2.2) := by
  have h := regPulled_clamped_continuous (hb := hb) (hΦ := hΦ)
    (d := d) hd0 (a0 := 0) (b0 := T0) le_rfl hb.hT0.le le_rfl
  simpa [Kglob] using h

set_option maxHeartbeats 790000 in
lemma Pglob_continuous (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (Tau : ℝ) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      Pglob hb hΦ N Tau q.1 q.2.1 q.2.2) := by
  have hjoint := SoftGrad.m6CanonP_continuous_joint hb hΦ hN
  have hkp : Continuous (fun u : ℝ => kpProj 0 T0 u) := kpProj_continuous 0 T0
  have hmap : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((kpProj 0 T0 q.1, Tau), q.2)) := by
    have h1 : Continuous (fun q : ℝ × (Phase × Phase) => kpProj 0 T0 q.1) :=
      hkp.comp continuous_fst
    have h2 : Continuous (fun q : ℝ × (Phase × Phase) => q.2) := continuous_snd
    exact (h1.prodMk continuous_const).prodMk h2
  have h := hjoint.comp hmap
  simpa [Pglob, Function.comp_def] using h

lemma Kglob_contDiff_phase (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (u : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => Kglob T0 χ d f Φ u p.1 p.2) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
    ⟨le_trans (by norm_num : (0 : ℝ) ≤ 0) (kpProj_mem hb.hT0.le u).1,
      (kpProj_mem hb.hT0.le u).2⟩
  simpa [Kglob] using
    (m6_family_contDiff_fixed hf hframe hb.hT0 hb.cutoff hd0 hmem)

lemma Pglob_contDiff_phase (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (Tau u : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => Pglob hb hΦ N Tau u p.1 p.2) := by
  simpa [Pglob] using
    (m6CanonP_contDiff_phase hb hΦ hN (kpProj 0 T0 u) Tau)

lemma Kglob_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ u z z',
      |Kglob T0 χ (softCutoffScale σ N) f Φ u z z'| ≤ CK := by
  obtain ⟨CK, hCK0, hCK⟩ := SoftGrad.canonK_bound hb hΦ hN
  refine ⟨CK, hCK0, fun u z z' => ?_⟩
  unfold Kglob
  exact hCK (kpProj 0 T0 u)
    ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩ z z'

lemma Pglob_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) {Tau : ℝ}
    (hTau : Tau ∈ softTimeInterval T0) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ u z z',
      |Pglob hb hΦ N Tau u z z'| ≤ CP / softCutoffScale σ N := by
  obtain ⟨CP, hCP0, hCP⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  refine ⟨CP, hCP0, fun u z z' => ?_⟩
  unfold Pglob
  exact hCP N hN (kpProj 0 T0 u)
    ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩ Tau hTau z z'

lemma Kglob_deriv_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Kglob T0 χ (softCutoffScale σ N) f Φ u q.1 q.2) p‖ ≤
        D / (softCutoffScale σ N) ^ 3 := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨Df, hDf0, hDf⟩ := m4_family_fderiv_bound_exp hf hframe hb.hT0 hb.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hb.hσ0 h)
  refine ⟨Df, hDf0, fun u p => ?_⟩
  have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
    ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
  simpa [Kglob] using hDf (softCutoffScale σ N) hd0 hd1
    (kpProj 0 T0 u) hmem p

lemma Pglob_deriv_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) {Tau : ℝ}
    (hTau : Tau ∈ softTimeInterval T0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Pglob hb hΦ N Tau u q.1 q.2) p‖ ≤
        D / (softCutoffScale σ N) ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := m2_canonP_fderiv_all hb hΦ
  refine ⟨C, hC0, fun u p => ?_⟩
  have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
    ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
  simpa [Pglob] using hC N hN (kpProj 0 T0 u) hmem Tau hTau p.1 p.2

lemma Pglob_rowSup_measurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (Tau : ℝ) :
    Measurable (fun u : ℝ => rowSupL2 (vlasovMeasure f 0)
      (fun z z' => Pglob hb hΦ N Tau u z z')) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hcont := Pglob_continuous hb hΦ hN Tau
  exact rowSupL2_measurable_param (μ := vlasovMeasure f 0) hcont

lemma Pglob_gradL2_measurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) {Tau : ℝ}
    (hTau : Tau ∈ softTimeInterval T0) :
    Measurable (fun u : ℝ => gradL2 (vlasovMeasure f 0)
      (fun z z' => Pglob hb hΦ N Tau u z z')) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hcont := Pglob_continuous hb hΦ hN Tau
  have hdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase =>
      Pglob hb hΦ N Tau u p.1 p.2) := fun u => Pglob_contDiff_phase hb hΦ hN Tau u
  obtain ⟨D, hD0, hD⟩ := Pglob_deriv_bound hb hΦ hN hTau
  have hD' : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Pglob hb hΦ N Tau u q.1 q.2) p‖ ≤
        D / (softCutoffScale σ N) ^ 3 := hD
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hDdiv0 : 0 ≤ D / (softCutoffScale σ N) ^ 3 := by positivity
  exact gradL2_measurable_param (μ := vlasovMeasure f 0) hcont hdiff hDdiv0 hD'
