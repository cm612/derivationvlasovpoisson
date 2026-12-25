module

public import RieszChaos.ProofsB.EcWDisc
public import RieszChaos.ProofsB.EcTPath
public import RieszChaos.ProofsB.EcVTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Clamp of the initial time to `[0, t]`. -/
noncomputable def ecwCl (t s : ℝ) : ℝ := min (max s 0) t

lemma ecwCl_cont (t : ℝ) : Continuous (ecwCl t) :=
  (continuous_id.max continuous_const).min continuous_const

lemma ecwCl_mem {t T0 : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0) (s : ℝ) :
    ecwCl t s ∈ softTimeInterval T0 :=
  ⟨le_min (le_max_right _ _) ht0, (min_le_right _ _).trans htT0⟩

lemma ecwCl_eq {t s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) : ecwCl t s = s := by
  unfold ecwCl
  rw [max_eq_left hs.1, min_eq_left hs.2]

/-- Continuity of the (clamped) backward characteristic. -/
lemma ecw_Phi_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0) :
    Continuous (fun q : ℝ × Phase => D.Φ 0 (ecwCl t q.1) q.2) := by
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hc : ContinuousOn (fun p : ℝ × Phase => D.Φ 0 p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := hΦ.contDiffOn_backward.continuousOn
  have hM : Continuous (fun q : ℝ × Phase => ((ecwCl t q.1, q.2) : ℝ × Phase)) :=
    ((ecwCl_cont t).comp continuous_fst).prodMk continuous_snd
  exact hc.comp_continuous hM (fun q => ⟨ecwCl_mem ht0 htT0 q.1, mem_univ _⟩)

/-- Joint continuity of the physical kernel along the clamped characteristics. -/
lemma ecw_Pk_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0) :
    Continuous (fun r : (ℝ × Phase × Phase) × Phase =>
      D.ops.Pkernel N (ecwCl t r.1.1) t (D.Φ 0 (ecwCl t r.1.1) r.1.2.1) (D.Φ 0 (ecwCl t r.1.1) r.2)) := by
  have hΦc := ecw_Phi_cont D ht0 htT0
  have hA : Continuous (fun r : (ℝ × Phase × Phase) × Phase => D.Φ 0 (ecwCl t r.1.1) r.1.2.1) :=
    hΦc.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have hB : Continuous (fun r : (ℝ × Phase × Phase) × Phase => D.Φ 0 (ecwCl t r.1.1) r.2) :=
    hΦc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hM : Continuous (fun r : (ℝ × Phase × Phase) × Phase =>
      (((ecwCl t r.1.1, t) : ℝ × ℝ), ((D.Φ 0 (ecwCl t r.1.1) r.1.2.1, D.Φ 0 (ecwCl t r.1.1) r.2) :
        Phase × Phase))) :=
    (((ecwCl_cont t).comp (continuous_fst.comp continuous_fst)).prodMk continuous_const).prodMk
      (hA.prodMk hB)
  have hj := D.ops.Pkernel_joint_continuous N
  have := hj.comp_continuous hM (fun r => ⟨⟨ecwCl_mem ht0 htT0 _, ⟨ht0, htT0⟩⟩, mem_univ _⟩)
  exact this

set_option maxHeartbeats 800000 in
/-- Joint measurability of the discarded difference kernel `T_s - T_s^a` in `(s, w, z')`
(clamped initial time). -/
lemma ecw_Qd_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0)
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0) (hNpos : 0 < N) :
    Measurable (fun r : ℝ × Phase × Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N (ecwCl t r.1) r.2.1 r.2.2) := by
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hM : Continuous (fun r : ℝ × Phase × Phase => ((ecwCl t r.1, r.2.1) : ℝ × Phase)) :=
    ((ecwCl_cont t).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hvs : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := soft_velocityScore_continuousOn hf hT0
  have hA : Measurable (fun r : ℝ × Phase × Phase => velocityScore f (ecwCl t r.1) r.2.1) :=
    (hvs.comp_continuous hM (fun r => ⟨ecwCl_mem ht0 htT0 r.1, mem_univ _⟩)).measurable
  have posA : Continuous (fun r : ℝ × Phase × Phase => position r.2.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have posB : Continuous (fun r : ℝ × Phase × Phase => position r.2.2) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hDiff : Continuous (fun r : ℝ × Phase × Phase => position r.2.1 - position r.2.2) :=
    posA.sub posB
  have hB : Measurable (fun r : ℝ × Phase × Phase => rieszKernel 2 (position r.2.1 - position r.2.2)) :=
    (ecv_measurable_rieszKernel 2).comp hDiff.measurable
  have hC : Continuous (fun r : ℝ × Phase × Phase => ((ecwCl t r.1, position r.2.1) : ℝ × Pos)) :=
    ((ecwCl_cont t).comp continuous_fst).prodMk posA
  have hCf : Measurable (fun r : ℝ × Phase × Phase => rieszField 2 f (ecwCl t r.1) (position r.2.1)) :=
    ((ecm1_field_continuousOn hf).comp_continuous hC
      (fun r => ⟨ecwCl_mem ht0 htT0 r.1, mem_univ _⟩)).measurable
  have hD : Measurable (fun r : ℝ × Phase × Phase =>
      regularisedKernel 2 χ (exactTruncationScale N) (position r.2.1 - position r.2.2)) :=
    ((pr_regKernel_continuous hα hχ ha).comp hDiff).measurable
  have hE : Measurable (fun r : ℝ × Phase × Phase =>
      regularisedRieszField 2 χ (exactTruncationScale N) f (ecwCl t r.1) (position r.2.1)) :=
    ((ecm1_regField_continuousOn hf hT0 hχ ha).comp_continuous hC
      (fun r => ⟨ecwCl_mem ht0 htT0 r.1, mem_univ _⟩)).measurable
  unfold exactCoulombBackwardQDiscarded linearisedKernel regularisedLinearisedKernel
    linearisedForceKernel regularisedForceKernel
  exact (hA.inner (hB.sub hCf)).sub (hA.inner (hD.sub hE))

/-- The second physical kernel factor `P_{s,t}(Φ_{0,s} w, Φ_{0,s} z')` along clamped times. -/
lemma ecw_Pk_cont2 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0) :
    Continuous (fun r : (ℝ × Phase × Phase) × Phase =>
      D.ops.Pkernel N (ecwCl t r.1.1) t (D.Φ 0 (ecwCl t r.1.1) r.2) (D.Φ 0 (ecwCl t r.1.1) r.1.2.2)) := by
  have hΦc := ecw_Phi_cont D ht0 htT0
  have hA : Continuous (fun r : (ℝ × Phase × Phase) × Phase => D.Φ 0 (ecwCl t r.1.1) r.2) :=
    hΦc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hB : Continuous (fun r : (ℝ × Phase × Phase) × Phase => D.Φ 0 (ecwCl t r.1.1) r.1.2.2) :=
    hΦc.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp (continuous_snd.comp (continuous_fst))))
  have hM : Continuous (fun r : (ℝ × Phase × Phase) × Phase =>
      (((ecwCl t r.1.1, t) : ℝ × ℝ), ((D.Φ 0 (ecwCl t r.1.1) r.2, D.Φ 0 (ecwCl t r.1.1) r.1.2.2) :
        Phase × Phase))) :=
    (((ecwCl_cont t).comp (continuous_fst.comp continuous_fst)).prodMk continuous_const).prodMk
      (hA.prodMk hB)
  have hj := D.ops.Pkernel_joint_continuous N
  exact hj.comp_continuous hM (fun r => ⟨⟨ecwCl_mem ht0 htT0 _, ⟨ht0, htT0⟩⟩, mem_univ _⟩)

/-- Density `f_{s} (w)` at the clamped time (as a real number). -/
noncomputable def ecwDens (f : ℝ → Phase → ℝ) (t : ℝ) (q : ℝ × Phase × Phase) (w : Phase) : ℝ :=
  (ENNReal.ofReal (f (ecwCl t q.1) w)).toReal

/-- Integrand of the first discarded-kernel term (Lebesgue form). -/
noncomputable def ecwG1 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (q : ℝ × Phase × Phase) (w : Phase) : ℝ :=
  ecwDens f t q w * (D.ops.Pkernel N (ecwCl t q.1) t (D.Φ 0 (ecwCl t q.1) q.2.1)
    (D.Φ 0 (ecwCl t q.1) w) * exactCoulombBackwardQDiscarded (χ := χ) (f := f) N (ecwCl t q.1) w q.2.2)

/-- Integrand of the second discarded-kernel term (Lebesgue form). -/
noncomputable def ecwG2 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (q : ℝ × Phase × Phase) (w : Phase) : ℝ :=
  ecwDens f t q w * (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N (ecwCl t q.1) w q.2.1 *
    D.ops.Pkernel N (ecwCl t q.1) t (D.Φ 0 (ecwCl t q.1) w) (D.Φ 0 (ecwCl t q.1) q.2.2))

/-- First Phase-integral term. -/
noncomputable def ecwI1 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (q : ℝ × Phase × Phase) : ℝ :=
  ∫ w, ecwG1 D N t q w

/-- Second Phase-integral term. -/
noncomputable def ecwI2 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (q : ℝ × Phase × Phase) : ℝ :=
  ∫ w, ecwG2 D N t q w

lemma ecw_dens_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f) {t : ℝ}
    (ht0 : 0 ≤ t) (htT0 : t ≤ T0) :
    Measurable (fun r : (ℝ × Phase × Phase) × Phase => ecwDens f t r.1 r.2) := by
  have hfj : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := hf.regularity.joint_contDiff.continuousOn
  have hM : Continuous (fun r : (ℝ × Phase × Phase) × Phase =>
      ((ecwCl t r.1.1, r.2) : ℝ × Phase)) :=
    ((ecwCl_cont t).comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  have hc : Continuous (fun r : (ℝ × Phase × Phase) × Phase => f (ecwCl t r.1.1) r.2) :=
    hfj.comp_continuous hM (fun r => ⟨ecwCl_mem ht0 htT0 _, mem_univ _⟩)
  exact hc.measurable.ennreal_ofReal.ennreal_toReal

set_option maxHeartbeats 800000 in
/-- Joint measurability of the two Lebesgue integrands in `(q, w)`. -/
lemma ecw_G_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0)
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0) (hNpos : 0 < N) :
    Measurable (fun r : (ℝ × Phase × Phase) × Phase => ecwG1 D N t r.1 r.2) ∧
      Measurable (fun r : (ℝ × Phase × Phase) × Phase => ecwG2 D N t r.1 r.2) := by
  have hdens := ecw_dens_meas hf ht0 htT0
  have hP1 := (ecw_Pk_cont D N ht0 htT0).measurable
  have hP2 := (ecw_Pk_cont2 D N ht0 htT0).measurable
  have hmap1 : Measurable (fun r : (ℝ × Phase × Phase) × Phase =>
      ((r.1.1, (r.2, r.1.2.2)) : ℝ × Phase × Phase)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hmap2 : Measurable (fun r : (ℝ × Phase × Phase) × Phase =>
      ((r.1.1, (r.2, r.1.2.1)) : ℝ × Phase × Phase)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hQ1 := (ecw_Qd_meas D N ht0 htT0 hf hχ hT0 hNpos).comp hmap1
  have hQ2 := (ecw_Qd_meas D N ht0 htT0 hf hχ hT0 hNpos).comp hmap2
  have hG1 := hdens.mul (hP1.mul hQ1)
  have hG2 := hdens.mul (hQ2.mul hP2)
  exact ⟨hG1, hG2⟩

set_option maxHeartbeats 800000 in
/-- The two Phase-integral terms are jointly measurable in `q`. -/
lemma ecw_I_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0)
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0) (hNpos : 0 < N) :
    Measurable (ecwI1 D N t) ∧ Measurable (ecwI2 D N t) := by
  obtain ⟨h1, h2⟩ := ecw_G_meas D N ht0 htT0 hf hχ hT0 hNpos
  exact ⟨(h1.stronglyMeasurable.integral_prod_right').measurable,
    (h2.stronglyMeasurable.integral_prod_right').measurable⟩

end RieszChaos.ProofsB
