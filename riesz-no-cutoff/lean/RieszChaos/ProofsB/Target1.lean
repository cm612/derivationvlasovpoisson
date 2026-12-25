module

public import RieszChaos.ProofsB.UStatLP
public import RieszChaos.Loss.PathLossFieldDefs
public import RieszChaos.ProofsB.Centering
public import RieszChaos.ProofsB.BackwardFlowChain
public import RieszChaos.ProofsB.FieldPairDecomposition
public import RieszChaos.ProofsB.TransportAux
public import RieszChaos.ProofsB.RadialMoment
public import RieszChaos.ProofsB.RadialKernelMoment

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

private lemma m2_integrable_add_pointwise {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun y => f y + g y) μ := by
  refine (hf.add hg).congr ?_
  filter_upwards with y
  rfl

lemma plcPhysicalTest_eq_m10A {T : ℝ} (a : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) :
    plcPhysicalTest a Φ s = m10A a Φ s := rfl

lemma plcPairH_eq_m10H {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {s : ℝ} (a : ℝ → Phase → ℝ) :
    plcPairH f Φ s a = m10H f Φ s a := by
  funext z z'
  have hAeq := plcPhysicalTest_eq_m10A (T := T) a Φ s
  simp only [plcPairH, plcPairB, plcAdjointAt, m10H, m10B, m10C, m10A, bp_act]
  rw [hAeq]

lemma plcSingleR_eq_m10 {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {s : ℝ} (a : ℝ → Phase → ℝ) :
    plcSingleR f Φ s a = fun z : Phase =>
      m10C f Φ s a z - fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z)) := by
  funext z
  have hAeq := plcPhysicalTest_eq_m10A (T := T) a Φ s
  simp only [plcSingleR, plcAdjointAt, m10C, m10A, bp_act]
  rw [hAeq]


lemma plcSingleR_bound_m10 {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ z : Phase, |plcSingleR f Φ s a z| ≤ C * A := by
  obtain ⟨C1, hC10, hC1⟩ := m10C_bound hbase hframe
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  refine ⟨C1 + M * CE, add_nonneg hC10 (mul_nonneg hM0 hCE0), ?_⟩
  intro s hs a A hA z
  have hA0 : 0 ≤ A := hA.1
  have hc := hC1 s hs a A hA z
  have hd := hM s hs a A hA z
  have hE : ‖rieszField 2 f s (position z)‖ ≤ CE := hCE s hs (position z)
  have hdg : |fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z))| ≤ (M * A) * CE := by
    calc |fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z))|
        = ‖fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z))‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (m10A a Φ s) z‖ * ‖((0 : Pos), rieszField 2 f s (position z))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * A) * CE := by
          refine mul_le_mul hd ?_ (norm_nonneg _) (mul_nonneg hM0 hA0)
          simpa using hE
  have hsr := congrFun (plcSingleR_eq_m10 (T := T) (f := f) (Φ := Φ) (s := s) a) z
  rw [hsr]
  calc |m10C f Φ s a z - fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z))|
      ≤ |m10C f Φ s a z| + |fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z))| :=
        abs_sub _ _
    _ ≤ C1 * A + (M * A) * CE := add_le_add hc hdg
    _ = (C1 + M * CE) * A := by ring

lemma m10H_abs_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ z z' : Phase,
          |m10H f Φ s a z z'| ≤ C * A * (1 + ‖rieszKernel 2 (position z - position z')‖) := by
  obtain ⟨C1, hC10, hC1⟩ := m10C_bound hbase hframe
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  refine ⟨C1 + M * CE + M, by positivity, ?_⟩
  intro s hs a A hA z z'
  have hA0 : 0 ≤ A := hA.1
  have hc := hC1 s hs a A hA z'
  have hd := hM s hs a A hA z
  have hE : ‖rieszField 2 f s (position z)‖ ≤ CE := hCE s hs (position z)
  have hF : ‖linearisedForceKernel 2 f s z z'‖ ≤
      ‖rieszKernel 2 (position z - position z')‖ + CE := by
    unfold linearisedForceKernel
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hE)
  have hB : |m10B f Φ s a z z'| ≤
      M * A * (‖rieszKernel 2 (position z - position z')‖ + CE) := by
    calc |m10B f Φ s a z z'|
        = ‖fderiv ℝ (m10A a Φ s) z (0, linearisedForceKernel 2 f s z z')‖ := by
          unfold m10B
          rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (m10A a Φ s) z‖ * ‖((0 : Pos), linearisedForceKernel 2 f s z z')‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * A) * (‖rieszKernel 2 (position z - position z')‖ + CE) := by
          refine mul_le_mul hd ?_ (norm_nonneg _) (mul_nonneg hM0 hA0)
          simpa using hF
  have htri : |m10H f Φ s a z z'| ≤ |m10B f Φ s a z z'| + |m10C f Φ s a z'| := by
    unfold m10H
    exact abs_add_le _ _
  have hK0 : 0 ≤ ‖rieszKernel 2 (position z - position z')‖ := norm_nonneg _
  have hC0 : 0 ≤ C1 + M * CE + M := by positivity
  calc |m10H f Φ s a z z'|
      ≤ M * A * (‖rieszKernel 2 (position z - position z')‖ + CE) + C1 * A :=
        htri.trans (add_le_add hB hc)
    _ = (M * A * CE + C1 * A) + M * A * ‖rieszKernel 2 (position z - position z')‖ := by ring
    _ ≤ (C1 + M * CE + M) * A * (1 + ‖rieszKernel 2 (position z - position z')‖) := by
        have hnonneg : 0 ≤ M * A + C1 * A * ‖rieszKernel 2 (position z - position z')‖ +
            M * CE * A * ‖rieszKernel 2 (position z - position z')‖ := by
          have h1 : 0 ≤ M * A := mul_nonneg hM0 hA0
          have h2 : 0 ≤ C1 * A * ‖rieszKernel 2 (position z - position z')‖ :=
            mul_nonneg (mul_nonneg hC10 hA0) hK0
          have h3 : 0 ≤ M * CE * A * ‖rieszKernel 2 (position z - position z')‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg hM0 hCE0) hA0) hK0
          linarith
        have hdiff : (C1 + M * CE + M) * A * (1 + ‖rieszKernel 2 (position z - position z')‖) -
            (M * A * CE + C1 * A + M * A * ‖rieszKernel 2 (position z - position z')‖) =
            M * A + C1 * A * ‖rieszKernel 2 (position z - position z')‖ +
              M * CE * A * ‖rieszKernel 2 (position z - position z')‖ := by ring
        linarith

lemma m10_forceKernel_joint_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase => linearisedForceKernel 2 f s p.1 p.2) := by
  have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
    have h1 : Continuous (fun p : Phase × Phase => position p.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun p : Phase × Phase => position p.2) :=
      continuous_fst.comp continuous_snd
    exact (h1.sub h2).measurable
  have hK : Measurable (fun p : Phase × Phase =>
      rieszKernel 2 (position p.1 - position p.2)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hpos
  have hE : Measurable (fun p : Phase × Phase => rieszField 2 f s (position p.1)) :=
    (pl_field_continuous hbase hs).measurable.comp measurable_fst
  exact hK.sub hE

lemma m10H_uncurry_measurable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    Measurable (Function.uncurry (m10H f Φ s a)) := by
  have hmfderiv : Measurable (fun z : Phase => fderiv ℝ (m10A a Φ s) z) :=
    measurable_fderiv ℝ (m10A a Φ s)
  have hmforce := m10_forceKernel_joint_measurable hbase hs
  have hpair : Measurable (fun q : Phase × Phase =>
      (fderiv ℝ (m10A a Φ s) q.1, linearisedForceKernel 2 f s q.1 q.2)) :=
    (hmfderiv.comp measurable_fst).prodMk hmforce
  have hev : Measurable (fun p : (Phase →L[ℝ] ℝ) × Pos => p.1 ((0 : Pos), p.2)) := by fun_prop
  have hB : Measurable (fun q : Phase × Phase => m10B f Φ s a q.1 q.2) := by
    have h := hev.comp hpair
    simpa [m10B, Function.comp_def] using h
  have hC : Measurable (fun q : Phase × Phase => m10C f Φ s a q.2) :=
    (m10C_continuous hbase hframe hs hA).measurable.comp measurable_snd
  exact hB.add hC

lemma spatialDensity_le_bound {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ s ∈ profileTimeInterval T, ∀ y : Pos,
      0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := m10_spatialDensity_bound hbase
  refine ⟨Cρ, hCρ0, fun s hs y => ?_⟩
  have h1 := (hρ s hs y).1
  have h2 := (hρ s hs y).2
  have hpow : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  refine ⟨h1, ?_⟩
  calc spatialDensity f s y ≤ Cρ * (1 + ‖y‖) ^ (-(4 : ℝ)) := h2
    _ ≤ Cρ * 1 := mul_le_mul_of_nonneg_left hpow hCρ0
    _ = Cρ := mul_one _

lemma kernel_slice_convo_bound {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun y : Pos =>
        spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) (volume : Measure Pos) ∧
      (∫ y : Pos, spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) ≤ C := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := m10_spatialDensity_bound hbase
  refine ⟨4 * Real.pi * Cρ / (3 - 2 * p) + 1, ?_, ?_⟩
  · have hden : 0 < 3 - 2 * p := by linarith
    positivity
  · intro s hs x
    have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y => (hρ s hs y).1
    have hρM : ∀ y : Pos, spatialDensity f s y ≤ Cρ := by
      intro y
      have h2 := (hρ s hs y).2
      have hpow : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
      exact h2.trans ((mul_le_mul_of_nonneg_left hpow hCρ0).trans_eq (mul_one Cρ))
    have hρint := m10_spatialDensity_integrable hbase hs
    have hρmass := m10_spatialDensity_integral_one hbase hs
    have hconv := RieszChaos.M15.convolution_rieszKernel_two_rpow_le
      (ρ := spatialDensity f s) hρ0 hρM hρint hρmass hp0 hp2 x
    refine ⟨?_, ?_⟩
    · refine hconv.1.congr (Filter.Eventually.of_forall fun y => ?_)
      ring
    · calc ∫ y : Pos, spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p
          = ∫ y : Pos, ‖rieszKernel 2 (x - y)‖ ^ p * spatialDensity f s y := by
              congr 1; funext y; ring
        _ ≤ 4 * Real.pi * Cρ / (3 - 2 * p) + 1 := hconv.2


private lemma m2_measurable_abs_rpow {Y : Type*} [MeasurableSpace Y] {p : ℝ} (hp0 : 0 < p)
    {f : Y → ℝ} (hf : Measurable f) : Measurable (fun y => |f y| ^ p) := by
  have h := (Real.continuous_rpow_const hp0.le).measurable.comp (continuous_abs.measurable.comp hf)
  simpa [Function.comp_def] using h

lemma kernel_position_integrable_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {p : ℝ} (hp0 : 0 < p) (hp2 : p < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun z : Phase => ‖rieszKernel 2 (x - position z)‖ ^ p)
        (vlasovMeasure f s) ∧
      (∫ z : Phase, ‖rieszKernel 2 (x - position z)‖ ^ p ∂(vlasovMeasure f s)) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := kernel_slice_convo_bound hbase hp0 hp2
  refine ⟨C, hC0, fun s hs x => ?_⟩
  let G : Pos → ℝ := fun y => ‖rieszKernel 2 (x - y)‖ ^ p
  have hGmeas : Measurable G := by
    have hK : Measurable (fun y : Pos => ‖rieszKernel 2 (x - y)‖) := by
      have hk : Measurable (fun y : Pos => rieszKernel 2 (x - y)) :=
        (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
          (continuous_const.sub continuous_id).measurable
      exact hk.norm
    have h := (Real.continuous_rpow_const hp0.le).measurable.comp hK
    simpa [G, Function.comp_def] using h
  have hGnn : ∀ y : Pos, 0 ≤ G y := fun y => Real.rpow_nonneg (norm_nonneg _) p
  have hslice := (hC s hs x).1
  have hsliceG : Integrable (fun y : Pos => spatialDensity f s y * G y) (volume : Measure Pos) := by
    refine hslice.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [G]
  have hsliceG' : Integrable (fun y : Pos => spatialDensity f s y * ‖G y‖) (volume : Measure Pos) := by
    refine hsliceG.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hGnn y)]
  obtain ⟨hint, hint_eq⟩ := m10_position_only hbase hs hGmeas hsliceG'
  refine ⟨?_, ?_⟩
  · exact hint
  · rw [hint_eq]
    refine le_trans (integral_mono hsliceG hslice (fun y => ?_)) (hC s hs x).2
    rfl

lemma m10H_rpow_sections_and_joint {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hp32 : p < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        (∀ z' : Phase, Integrable (fun z : Phase => |m10H f Φ s a z z'| ^ p)
          (vlasovMeasure f s)) ∧
        (∀ z : Phase, Integrable (fun z' : Phase => |m10H f Φ s a z z'| ^ p)
          (vlasovMeasure f s)) ∧
        Integrable (fun q : Phase × Phase => |m10H f Φ s a q.1 q.2| ^ p)
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        (∫ q : Phase × Phase, |m10H f Φ s a q.1 q.2| ^ p
            ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) ≤ C * A ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨Ch, hCh0, hCh⟩ := m10H_abs_bound hbase hframe
  obtain ⟨Ck, hCk0, hCk⟩ := kernel_position_integrable_bound hbase (p := p) hp0 hp32
  refine ⟨(Ch ^ p * (2 : ℝ) ^ (p - 1)) * (1 + Ck), ?_, ?_⟩
  · have h2p0 : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
    positivity
  intro s hs a A hA
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := m10_vlasovMeasure_probability hbase hs
  have hA0 : 0 ≤ A := hA.1
  let μ := vlasovMeasure f s
  have hHpt : ∀ z z' : Phase,
      |m10H f Φ s a z z'| ≤ Ch * A * (1 + ‖rieszKernel 2 (position z - position z')‖) :=
    fun z z' => hCh s hs a A hA z z'
  have hbasepow : ∀ z z' : Phase,
      |m10H f Φ s a z z'| ^ p ≤
        (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) * (1 + ‖rieszKernel 2 (position z - position z')‖ ^ p)) := by
    intro z z'
    set kv : ℝ := ‖rieszKernel 2 (position z - position z')‖ with hkv
    have hkv0 : 0 ≤ kv := norm_nonneg _
    have h1 := hHpt z z'
    have hnonneg : 0 ≤ Ch * A := mul_nonneg hCh0 hA0
    have hpow1 : |m10H f Φ s a z z'| ^ p ≤ (Ch * A * (1 + kv)) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    have hkvabs : |kv| = kv := abs_of_nonneg hkv0
    have h2 : (1 + kv) ^ p ≤ 2 ^ (p - 1) * (1 + kv ^ p) := by
      have h := abs_add_rpow_le_two hp1 (1 : ℝ) kv
      have h1nn : 0 ≤ 1 + kv := by linarith
      rw [show |(1 : ℝ) + kv| = 1 + kv from abs_of_nonneg h1nn,
        show |(1 : ℝ)| = 1 from abs_of_nonneg (by norm_num), hkvabs,
        Real.one_rpow] at h
      exact h
    calc |m10H f Φ s a z z'| ^ p
        ≤ (Ch * A * (1 + kv)) ^ p := hpow1
      _ = (Ch * A) ^ p * (1 + kv) ^ p := by
          rw [Real.mul_rpow hnonneg (by linarith)]
      _ ≤ (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) * (1 + kv ^ p)) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hnonneg _)
  have hCpow0 : 0 ≤ (Ch * A) ^ p := Real.rpow_nonneg (mul_nonneg hCh0 hA0) _
  have h2pow0 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  -- measurability of H and sections
  have hHmeas : Measurable (fun q : Phase × Phase => m10H f Φ s a q.1 q.2) := by
    have hmfderiv : Measurable (fun z : Phase => fderiv ℝ (m10A a Φ s) z) :=
      measurable_fderiv ℝ (m10A a Φ s)
    have hmforce := m10_forceKernel_joint_measurable hbase hs
    have hpair : Measurable (fun q : Phase × Phase =>
        (fderiv ℝ (m10A a Φ s) q.1, linearisedForceKernel 2 f s q.1 q.2)) :=
      (hmfderiv.comp measurable_fst).prodMk hmforce
    have hev : Measurable (fun p : (Phase →L[ℝ] ℝ) × Pos => p.1 ((0 : Pos), p.2)) := by fun_prop
    have hBm : Measurable (fun q : Phase × Phase => m10B f Φ s a q.1 q.2) := by
      have h := hev.comp hpair
      simpa [m10B, Function.comp_def] using h
    have hCm : Measurable (fun q : Phase × Phase => m10C f Φ s a q.2) :=
      (m10C_continuous hbase hframe hs hA).measurable.comp measurable_snd
    have hsum := hBm.add hCm
    have hfun : ((fun q : Phase × Phase => m10B f Φ s a q.1 q.2) +
        fun q : Phase × Phase => m10C f Φ s a q.2) =
        fun q : Phase × Phase => m10B f Φ s a q.1 q.2 + m10C f Φ s a q.2 := rfl
    rw [hfun] at hsum
    simpa [m10H] using hsum
  have hHsec_meas : ∀ z : Phase, Measurable (fun z' : Phase => |m10H f Φ s a z z'| ^ p) := by
    intro z
    have hpair : Measurable (fun z' : Phase => (z, z')) := by fun_prop
    have hcomp := hHmeas.comp hpair
    exact m2_measurable_abs_rpow hp0 (by simpa [Function.comp_def] using hcomp)
  have hHsec_meas' : ∀ z' : Phase, Measurable (fun z : Phase => |m10H f Φ s a z z'| ^ p) := by
    intro z'
    have hpair : Measurable (fun z : Phase => (z, z')) := by fun_prop
    have hcomp := hHmeas.comp hpair
    exact m2_measurable_abs_rpow hp0 (by simpa [Function.comp_def] using hcomp)
  -- sections in the second variable
  have hsec_second : ∀ z : Phase,
      Integrable (fun z' : Phase => |m10H f Φ s a z z'| ^ p) μ := by
    intro z
    have hkint : Integrable (fun z' : Phase =>
        ‖rieszKernel 2 (position z - position z')‖ ^ p) μ := by
      have h := (hCk s hs (position z)).1
      simpa using h
    have hconst : Integrable (fun _z' : Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) * (1 : ℝ))) μ :=
      integrable_const _
    have hk : Integrable (fun z' : Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        ‖rieszKernel 2 (position z - position z')‖ ^ p)) μ := by
      have h := hkint.const_mul ((Ch * A) ^ p * (2 : ℝ) ^ (p - 1))
      refine h.congr (Filter.Eventually.of_forall fun z' => ?_)
      ring
    have hmajor : Integrable (fun z' : Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        (1 + ‖rieszKernel 2 (position z - position z')‖ ^ p))) μ := by
      refine (m2_integrable_add_pointwise hconst hk).congr ?_
      filter_upwards with z'
      ring
    refine Integrable.mono' hmajor (hHsec_meas z).aestronglyMeasurable ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hbasepow z z'
  -- sections in the first variable
  have hsec_first : ∀ z' : Phase,
      Integrable (fun z : Phase => |m10H f Φ s a z z'| ^ p) μ := by
    intro z'
    have hkint : Integrable (fun z : Phase =>
        ‖rieszKernel 2 (position z' - position z)‖ ^ p) μ := by
      have h := (hCk s hs (position z')).1
      simpa using h
    have hkint' : Integrable (fun z : Phase =>
        ‖rieszKernel 2 (position z - position z')‖ ^ p) μ := by
      refine hkint.congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      have hneg : position z - position z' = -(position z' - position z) := by abel
      rw [hneg, rieszKernel_neg, norm_neg]
    have hconst : Integrable (fun _z : Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) * (1 : ℝ))) μ :=
      integrable_const _
    have hk : Integrable (fun z : Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        ‖rieszKernel 2 (position z - position z')‖ ^ p)) μ := by
      have h := hkint'.const_mul ((Ch * A) ^ p * (2 : ℝ) ^ (p - 1))
      refine h.congr (Filter.Eventually.of_forall fun z => ?_)
      ring
    have hmajor : Integrable (fun z : Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        (1 + ‖rieszKernel 2 (position z - position z')‖ ^ p))) μ := by
      refine (m2_integrable_add_pointwise hconst hk).congr ?_
      filter_upwards with z
      ring
    refine Integrable.mono' hmajor (hHsec_meas' z').aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hbasepow z z'
  -- joint integrability of the kernel term
  have hKjoint_meas : Measurable (fun q : Phase × Phase =>
      ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p) := by
    have hpos : Continuous (fun q : Phase × Phase => position q.1 - position q.2) := by
      have h1 : Continuous (fun p : Phase × Phase => position p.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun p : Phase × Phase => position p.2) :=
        continuous_fst.comp continuous_snd
      exact h1.sub h2
    have hK : Measurable (fun q : Phase × Phase =>
        ‖rieszKernel 2 (position q.1 - position q.2)‖) :=
      ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hpos.measurable).norm
    have h := (Real.continuous_rpow_const hp0.le).measurable.comp hK
    simpa [Function.comp_def] using h
  have hKjoint_int : Integrable (fun q : Phase × Phase =>
      ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p) (μ.prod μ) := by
    refine (integrable_prod_iff hKjoint_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with z
      have h := (hCk s hs (position z)).1
      simpa using h
    · have hmeas_int : AEStronglyMeasurable (fun z : Phase =>
          ∫ z' : Phase, ‖rieszKernel 2 (position z - position z')‖ ^ p ∂μ) μ :=
        hKjoint_meas.aestronglyMeasurable.integral_prod_right'
      have hfun_norm : (fun z : Phase => ∫ z' : Phase,
          ‖‖rieszKernel 2 (position z - position z')‖ ^ p‖ ∂μ) =
          fun z : Phase => ∫ z' : Phase,
            ‖rieszKernel 2 (position z - position z')‖ ^ p ∂μ := by
        funext z
        congr 1
        funext z'
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      rw [hfun_norm]
      refine Integrable.mono' (integrable_const Ck) hmeas_int ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z' =>
        Real.rpow_nonneg (norm_nonneg _) _)]
      simpa using (hCk s hs (position z)).2
  have hKjoint_le : ∫ q : Phase × Phase,
      ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p ∂(μ.prod μ) ≤ Ck := by
    rw [integral_prod _ hKjoint_int]
    have hinner_int : Integrable (fun z : Phase =>
        ∫ z' : Phase, ‖rieszKernel 2 (position z - position z')‖ ^ p ∂μ) μ :=
      hKjoint_int.integral_prod_left
    calc ∫ z : Phase, (∫ z' : Phase,
          ‖rieszKernel 2 (position z - position z')‖ ^ p ∂μ) ∂μ
        ≤ ∫ _z : Phase, Ck ∂μ := by
          refine integral_mono hinner_int (integrable_const Ck) (fun z => ?_)
          simpa using (hCk s hs (position z)).2
      _ = Ck := by simp
  -- joint integrability of |H|^p
  have hHjoint_int : Integrable (fun q : Phase × Phase => |m10H f Φ s a q.1 q.2| ^ p)
      (μ.prod μ) := by
    have hconst : Integrable (fun q : Phase × Phase =>
        (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) * (1 : ℝ))) (μ.prod μ) := integrable_const _
    have hk : Integrable (fun q : Phase × Phase =>
        (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
          ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p)) (μ.prod μ) := by
      have h := hKjoint_int.const_mul ((Ch * A) ^ p * (2 : ℝ) ^ (p - 1))
      refine h.congr (Filter.Eventually.of_forall fun q => ?_)
      ring
    have hmajor : Integrable (fun q : Phase × Phase =>
        (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
          (1 + ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p))) (μ.prod μ) := by
      refine (m2_integrable_add_pointwise hconst hk).congr ?_
      filter_upwards with q
      ring
    have hHmeas_rpow : Measurable (fun q : Phase × Phase => |m10H f Φ s a q.1 q.2| ^ p) :=
      m2_measurable_abs_rpow hp0 hHmeas
    refine Integrable.mono' hmajor hHmeas_rpow.aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hbasepow q.1 q.2
  refine ⟨hsec_first, hsec_second, hHjoint_int, ?_⟩
  -- bound the joint integral
  have hconst : Integrable (fun q : Phase × Phase =>
      (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) * (1 : ℝ))) (μ.prod μ) := integrable_const _
  have hk : Integrable (fun q : Phase × Phase =>
      (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p)) (μ.prod μ) := by
    have h := hKjoint_int.const_mul ((Ch * A) ^ p * (2 : ℝ) ^ (p - 1))
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    ring
  have hmajor := m2_integrable_add_pointwise hconst hk
  have hmono_int : (∫ q : Phase × Phase, |m10H f Φ s a q.1 q.2| ^ p ∂(μ.prod μ)) ≤
      ∫ q : Phase × Phase, (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        (1 + ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p)) ∂(μ.prod μ) := by
    refine integral_mono hHjoint_int ?_ (fun q => hbasepow q.1 q.2)
    refine hmajor.congr (Filter.Eventually.of_forall fun q => ?_)
    ring
  refine hmono_int.trans ?_
  have hmajor_eval : ∫ q : Phase × Phase,
      (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        (1 + ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p)) ∂(μ.prod μ) =
      (Ch * A) ^ p * (2 : ℝ) ^ (p - 1) * (1 + ∫ q : Phase × Phase,
        ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p ∂(μ.prod μ)) := by
    rw [show (fun q : Phase × Phase => (Ch * A) ^ p * ((2 : ℝ) ^ (p - 1) *
        (1 + ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p))) =
      fun q => (Ch * A) ^ p * (2 : ℝ) ^ (p - 1) *
        (1 + ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p) by
      funext q; ring]
    rw [integral_const_mul]
    congr 1
    rw [integral_add (integrable_const (1 : ℝ)) hKjoint_int]
    simp
  rw [hmajor_eval]
  have hmul_nonneg : 0 ≤ (Ch * A) ^ p * (2 : ℝ) ^ (p - 1) :=
    mul_nonneg hCpow0 h2pow0
  have hstep : (Ch * A) ^ p * (2 : ℝ) ^ (p - 1) * (1 + ∫ q : Phase × Phase,
      ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p ∂(μ.prod μ)) ≤
      (Ch * A) ^ p * (2 : ℝ) ^ (p - 1) * (1 + Ck) := by
    have hint_le := hKjoint_le
    gcongr
  refine hstep.trans ?_
  rw [Real.mul_rpow hCh0 hA0]
  ring_nf
  exact le_rfl


lemma plcPairH_rpow_data {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hp32 : p < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        (∀ z' : Phase, Integrable (fun z : Phase =>
          |plcPairH f Φ s a z z'| ^ p) (vlasovMeasure f s)) ∧
        (∀ z : Phase, Integrable (fun z' : Phase =>
          |plcPairH f Φ s a z z'| ^ p) (vlasovMeasure f s)) ∧
        Integrable (fun q : Phase × Phase => |plcPairH f Φ s a q.1 q.2| ^ p)
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        (∫ q : Phase × Phase, |plcPairH f Φ s a q.1 q.2| ^ p
            ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) ≤ C * A ^ p := by
  obtain ⟨C, hC0, hC⟩ := m10H_rpow_sections_and_joint hbase hframe hp1 hp2 hp32
  refine ⟨C, hC0, fun s hs a A hA => ?_⟩
  have h := hC s hs a A hA
  rw [plcPairH_eq_m10H (T := T)]
  exact h

lemma plcPairH_separatelyCentred {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    IsSeparatelyCentredKernel (vlasovMeasure f s) (plcPairH f Φ s a) := by
  rw [plcPairH_eq_m10H (T := T)]
  exact m10_H_separatelyCentred hbase hframe hs hA

lemma plcPairH_uncurry_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    Measurable (Function.uncurry (plcPairH f Φ s a)) := by
  rw [plcPairH_eq_m10H (T := T)]
  exact m10H_uncurry_measurable hbase hframe hs hA

lemma transportDerivativeFormula_eq_pair_plus_single {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a) {A : ℝ}
    (hA : IsCbOneBound (a s) A) {Z : Config N} (hZ : IsCollisionFree Z) :
    transportDerivativeFormula f Φ a s Z =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z +
        (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          (∑ i : Fin N, plcSingleR f Φ s a (Z i)) := by
  rw [← pathLossTransportDerivative_eq_transportDerivativeFormula hbase hframe hS hs ha hA hZ]
  rw [show pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z =
      derivWithin (fun r : ℝ =>
        pulledBackEmpiricalField (backwardCharacteristic Φ) r (a r) (S (r - s) Z))
        (profileTimeInterval T) s from rfl]
  rw [derivWithin_pulledBackEmpiricalField_eq_pair_plus_single hbase hframe a ha hN S hS hs Z hZ]
  dsimp [offdiagPairSum]


lemma plcSingleR_measurable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    Measurable (plcSingleR f Φ s a) := by
  have hC : Measurable (fun z : Phase => m10C f Φ s a z) :=
    (m10C_continuous hbase hframe hs hA).measurable
  have hmfderiv : Measurable (fun z : Phase => fderiv ℝ (m10A a Φ s) z) :=
    measurable_fderiv ℝ (m10A a Φ s)
  have hE : Measurable (fun z : Phase => rieszField 2 f s (position z)) :=
    (pl_field_continuous hbase hs).measurable
  have hev : Measurable (fun p : (Phase →L[ℝ] ℝ) × Pos => p.1 ((0 : Pos), p.2)) := by fun_prop
  have hterm : Measurable (fun z : Phase =>
      fderiv ℝ (m10A a Φ s) z (0, rieszField 2 f s (position z))) :=
    hev.comp (hmfderiv.prodMk hE)
  have hsub := hC.sub hterm
  rw [plcSingleR_eq_m10 (T := T)]
  exact hsub

private lemma m2_rpow_neg_three_half_mul {N : ℝ} (hN : 0 < N) :
    N ^ (-(3 / 2 : ℝ)) * N = N ^ (-(1 / 2 : ℝ)) := by
  have h := Real.rpow_add hN (-(3 / 2 : ℝ)) (1 : ℝ)
  have harg : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by norm_num
  rw [harg, Real.rpow_one] at h
  exact h.symm

private lemma m2_rpow_neg_three_half_pow_mul {N p : ℝ} (hN : 0 < N) :
    (N ^ (-(3 / 2 : ℝ))) ^ p * N ^ 2 = N ^ (2 - 3 * p / 2) := by
  rw [← Real.rpow_mul hN.le (-(3 / 2 : ℝ)) p]
  have hsq : N ^ 2 = N ^ (2 : ℝ) := by norm_num
  rw [hsq, ← Real.rpow_add hN]
  congr 1
  ring

private lemma m2_rpow_half_pow_eq {N p : ℝ} (hN : 0 < N) :
    (N ^ (-(1 / 2 : ℝ))) ^ p = N ^ (-(p / 2)) := by
  rw [← Real.rpow_mul hN.le (-(1 / 2 : ℝ)) p]
  congr 1
  ring

private lemma m2_rpow_neg_half_le {N p : ℝ} (hN : 1 ≤ N) (hp2 : p ≤ 2) :
    N ^ (-(p / 2)) ≤ N ^ (2 - 3 * p / 2) := by
  refine Real.rpow_le_rpow_of_exponent_le hN ?_
  linarith

private lemma m2_triple_rpow {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a * b * c) ^ p = a ^ p * b ^ p * c ^ p := by
  rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]

theorem pathLoss_eq_field_formula_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |transportDerivativeFormula f Φ a s Z| ^ p) (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N => transportDerivativeFormula f Φ a s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A := by
  intro p hp_low hp_high
  have hp1 : 1 ≤ p := by linarith
  have hp2 : p ≤ 2 := by linarith
  have hp0 : 0 < p := by linarith
  have hp32 : p < (3 : ℝ) / 2 := hp_high
  obtain ⟨Ch, hCh0, hCh⟩ := plcPairH_rpow_data hbase hframe hp1 hp2 hp32
  obtain ⟨Cr, hCr0, hCr⟩ := plcSingleR_bound_m10 hbase hframe
  let C : ℝ := ((2 : ℝ) ^ (p - 1) * (4 * Ch + Cr ^ p)) ^ (1 / p)
  have hC0 : 0 ≤ C := by
    have hbase0 : 0 ≤ (2 : ℝ) ^ (p - 1) * (4 * Ch + Cr ^ p) := by
      have h1 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
      have h2 : 0 ≤ 4 * Ch + Cr ^ p := by
        have := Real.rpow_nonneg hCr0 p
        positivity
      exact mul_nonneg h1 h2
    exact Real.rpow_nonneg hbase0 _
  refine ⟨C, hC0, ?_⟩
  intro N hN S hS s hs a ha A hA
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsS : s ∈ profileTimeInterval T := by
    refine ⟨hs.1, ?_⟩
    linarith [hs.2, hbase.hT]
  let μ := vlasovMeasure f s
  let νN := Measure.pi (fun _ : Fin N => μ)
  haveI : IsProbabilityMeasure μ := m10_vlasovMeasure_probability hbase hsS
  haveI : IsProbabilityMeasure νN := by
    dsimp [νN]; infer_instance
  have hν_eq : νN = productLaw f s N := by
    dsimp [νN, μ, productLaw, productMeasure, vlasovMeasure, oneParticleMeasure]
  have hA0 : 0 ≤ A := hA.1
  have hCpow0 : 0 ≤ Cr ^ p := Real.rpow_nonneg hCr0 p
  -- pair kernel data
  obtain ⟨hsec_first, hsec_second, hHjoint_int, hHjoint_le⟩ := hCh s hsS a A hA
  have hcent := plcPairH_separatelyCentred hbase hframe hsS hA
  have hKmeas : Measurable (Function.uncurry (plcPairH f Φ s a)) :=
    plcPairH_uncurry_measurable hbase hframe hsS hA
  have hPdata := offdiagPairSum_rpow_integral_le (μ := μ) hp1 hp2 hKmeas
    hHjoint_int hsec_second hsec_first hcent.1 hcent.2 N
  have hPint : Integrable (fun Z : Fin N → Phase =>
      |offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z| ^ p) νN := hPdata.1
  have hPle : (∫ Z : Fin N → Phase,
      |offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z| ^ p ∂νN) ≤
      4 * (N : ℝ) ^ 2 * (Ch * A ^ p) := by
    have h := hPdata.2
    have hJ : (∫ q : Phase × Phase, |plcPairH f Φ s a q.1 q.2| ^ p
        ∂(μ.prod μ)) ≤ Ch * A ^ p := hHjoint_le
    calc (∫ Z : Fin N → Phase,
          |offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z| ^ p ∂νN)
        ≤ 4 * (N : ℝ) ^ 2 *
            ∫ q : Phase × Phase, |plcPairH f Φ s a q.1 q.2| ^ p ∂(μ.prod μ) := h
      _ ≤ 4 * (N : ℝ) ^ 2 * (Ch * A ^ p) := by
          refine mul_le_mul_of_nonneg_left hJ (by positivity)
  -- single remainder bounds
  have hRmeas : Measurable (plcSingleR f Φ s a) :=
    plcSingleR_measurable hbase hframe hsS hA
  let Rsum : (Fin N → Phase) → ℝ := fun Z => ∑ i : Fin N, plcSingleR f Φ s a (Z i)
  have hRsum_meas : Measurable Rsum := by
    dsimp [Rsum]
    exact Finset.measurable_sum _ fun i _ => hRmeas.comp (measurable_pi_apply i)
  have hRsum_bound : ∀ Z : Fin N → Phase,
      |Rsum Z| ≤ (N : ℝ) * (Cr * A) := by
    intro Z
    calc |Rsum Z|
        ≤ ∑ i : Fin N, |plcSingleR f Φ s a (Z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (Cr * A) := by
          refine Finset.sum_le_sum fun i _ => hCr s hsS a A hA (Z i)
      _ = (N : ℝ) * (Cr * A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let c0 : ℝ := (N : ℝ) ^ (-(3 / 2 : ℝ))
  have hc00 : 0 ≤ c0 := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hc0pos : 0 < c0 := Real.rpow_pos_of_pos hNpos _
  -- pair term
  let P : (Fin N → Phase) → ℝ := fun Z =>
    offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z
  have hP_pow_int : Integrable (fun Z => |c0 * P Z| ^ p) νN := by
    have h := hPint.const_mul (c0 ^ p)
    refine h.congr (Filter.Eventually.of_forall fun Z => ?_)
    dsimp [P]
    rw [show |c0 * offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z| ^ p =
        c0 ^ p * |offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z| ^ p by
      rw [abs_mul, abs_of_nonneg hc00,
        Real.mul_rpow hc00 (abs_nonneg _)]]
  have hP_pow_int' : Integrable (fun Z => |c0 * P Z| ^ p) νN := hP_pow_int
  have hP_bound : (∫ Z : Fin N → Phase, |c0 * P Z| ^ p ∂νN) ≤
      4 * Ch * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by
    have heq : (fun Z : Fin N → Phase => |c0 * P Z| ^ p) =
        fun Z => c0 ^ p * |P Z| ^ p := by
      funext Z
      dsimp [P, c0]
      rw [abs_mul, abs_of_nonneg hc00, Real.mul_rpow hc00 (abs_nonneg _)]
    rw [heq, integral_const_mul]
    have hle := mul_le_mul_of_nonneg_left hPle (Real.rpow_nonneg hc00 p)
    refine hle.trans ?_
    -- c0^p * (4*N^2*Ch*A^p) = 4*Ch*A^p*N^(2-3p/2)
    have hpow : c0 ^ p * (N : ℝ) ^ 2 = (N : ℝ) ^ (2 - 3 * p / 2) := by
      dsimp [c0]
      exact m2_rpow_neg_three_half_pow_mul hNpos
    have hcalc : c0 ^ p * (4 * (N : ℝ) ^ 2 * (Ch * A ^ p)) =
        4 * Ch * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by
      calc c0 ^ p * (4 * (N : ℝ) ^ 2 * (Ch * A ^ p))
          = 4 * Ch * A ^ p * (c0 ^ p * (N : ℝ) ^ 2) := by ring
        _ = 4 * Ch * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by rw [hpow]
    exact hcalc.le
  -- single term
  let Q : (Fin N → Phase) → ℝ := fun Z => c0 * Rsum Z
  have hQ_meas : Measurable (fun Z => |Q Z| ^ p) :=
    m2_measurable_abs_rpow hp0 (measurable_const.mul hRsum_meas)
  have hQ_pt : ∀ Z : Fin N → Phase, |Q Z| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A) := by
    intro Z
    dsimp [Q, c0]
    rw [abs_mul, abs_of_nonneg hc00]
    have hR := hRsum_bound Z
    calc (N : ℝ) ^ (-(3 / 2 : ℝ)) * |Rsum Z|
        ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) * (Cr * A)) := by
          refine mul_le_mul_of_nonneg_left hR hc00
      _ = ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ)) * (Cr * A) := by ring
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A) := by rw [m2_rpow_neg_three_half_mul hNpos]
  have hQ_int : Integrable (fun Z : Fin N → Phase => |Q Z| ^ p) νN := by
    refine Integrable.of_bound hQ_meas.aestronglyMeasurable
      (((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A)) ^ p)
      (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hQ_pt Z) hp0.le
  have hQ_bound : (∫ Z : Fin N → Phase, |Q Z| ^ p ∂νN) ≤
      Cr ^ p * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by
    have hconst_int : Integrable (fun _Z : Fin N → Phase =>
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A)) ^ p) νN := integrable_const _
    have hmono : (∫ Z : Fin N → Phase, |Q Z| ^ p ∂νN) ≤
        ∫ _Z : Fin N → Phase, ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A)) ^ p ∂νN := by
      refine integral_mono hQ_int hconst_int (fun Z => ?_)
      exact Real.rpow_le_rpow (abs_nonneg _) (hQ_pt Z) hp0.le
    have hval : (∫ _Z : Fin N → Phase, ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A)) ^ p ∂νN) =
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A)) ^ p := by simp
    rw [hval] at hmono
    refine hmono.trans ?_
    have hNhalf0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hCrA0 : 0 ≤ Cr * A := mul_nonneg hCr0 hA0
    have hpow : ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cr * A)) ^ p =
        ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p * (Cr * A) ^ p :=
      Real.mul_rpow hNhalf0 hCrA0
    rw [hpow, Real.mul_rpow hCr0 hA0, m2_rpow_half_pow_eq hNpos]
    have hle := m2_rpow_neg_half_le (N := N) (p := p) (by exact_mod_cast hN) hp2
    calc (N : ℝ) ^ (-(p / 2)) * (Cr ^ p * A ^ p)
        = Cr ^ p * A ^ p * (N : ℝ) ^ (-(p / 2)) := by ring
      _ ≤ Cr ^ p * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by
          refine mul_le_mul_of_nonneg_left hle (by positivity)
  -- combine pair and single terms
  let H : (Fin N → Phase) → ℝ := fun Z => c0 * P Z + c0 * Rsum Z
  let G : (Fin N → Phase) → ℝ := fun Z => transportDerivativeFormula f Φ a s Z
  have hae : G =ᵐ[νN] H := by
    have hnull : productLaw f s N (collisionSet N) = 0 :=
      productLaw_collisionSet_eq_zero hbase hsS N
    have hnull' : νN (collisionSet N) = 0 := by rwa [hν_eq]
    filter_upwards [compl_mem_ae_iff.2 hnull'] with Z hZ
    have hfree : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    have hpt := transportDerivativeFormula_eq_pair_plus_single hbase hframe hN hS hs ha hA hfree
    simpa [G, H, P, Rsum, c0] using hpt
  have hHmeas : Measurable (fun Z : Fin N → Phase => |H Z| ^ p) := by
    have hPmeas : Measurable P := by
      dsimp [P]
      exact measurable_offdiagPairSum hKmeas
    have hHm : Measurable H := by
      dsimp [H]
      exact (measurable_const.mul hPmeas).add (measurable_const.mul hRsum_meas)
    exact m2_measurable_abs_rpow hp0 hHm
  have hH_int : Integrable (fun Z : Fin N → Phase => |H Z| ^ p) νN := by
    have hmajor : Integrable (fun Z : Fin N → Phase =>
        (2 : ℝ) ^ (p - 1) * (|c0 * P Z| ^ p + |c0 * Rsum Z| ^ p)) νN := by
      have h1 := hP_pow_int'.const_mul ((2 : ℝ) ^ (p - 1))
      have h2 := hQ_int.const_mul ((2 : ℝ) ^ (p - 1))
      refine (m2_integrable_add_pointwise h1 h2).congr ?_
      filter_upwards with Z
      ring
    refine Integrable.mono' hmajor hHmeas.aestronglyMeasurable ?_
    filter_upwards with Z
    dsimp [H]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have habs := abs_add_rpow_le_two hp1 (c0 * P Z) (c0 * Rsum Z)
    simpa [Q] using habs
  have hH_le : (∫ Z : Fin N → Phase, |H Z| ^ p ∂νN) ≤
      (2 : ℝ) ^ (p - 1) * (∫ Z : Fin N → Phase, |c0 * P Z| ^ p ∂νN +
        ∫ Z : Fin N → Phase, |Q Z| ^ p ∂νN) := by
    have hmajor_int : Integrable (fun Z : Fin N → Phase =>
        (2 : ℝ) ^ (p - 1) * (|c0 * P Z| ^ p + |Q Z| ^ p)) νN := by
      have h1 := hP_pow_int'.const_mul ((2 : ℝ) ^ (p - 1))
      have h2 := hQ_int.const_mul ((2 : ℝ) ^ (p - 1))
      refine (m2_integrable_add_pointwise h1 h2).congr ?_
      filter_upwards with Z; ring
    have hmono : (∫ Z : Fin N → Phase, |H Z| ^ p ∂νN) ≤
        ∫ Z : Fin N → Phase, (2 : ℝ) ^ (p - 1) *
          (|c0 * P Z| ^ p + |Q Z| ^ p) ∂νN := by
      refine integral_mono hH_int hmajor_int (fun Z => ?_)
      dsimp [H]
      have h := abs_add_rpow_le_two hp1 (c0 * P Z) (c0 * Rsum Z)
      simpa [Q] using h
    refine hmono.trans ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_add hP_pow_int' hQ_int]
  have hGH_int_eq : (∫ Z : Fin N → Phase, |G Z| ^ p ∂νN) =
      ∫ Z : Fin N → Phase, |H Z| ^ p ∂νN := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with Z hZ
    simp [hZ]
  have hG_int : Integrable (fun Z : Fin N → Phase => |G Z| ^ p) νN := by
    have hae' : (fun Z : Fin N → Phase => |H Z| ^ p) =ᵐ[νN]
        fun Z : Fin N → Phase => |G Z| ^ p := by
      filter_upwards [hae] with Z hZ
      simp [hZ]
    exact hH_int.congr hae'
  have hI_le : (∫ Z : Fin N → Phase, |G Z| ^ p ∂νN) ≤
      (2 : ℝ) ^ (p - 1) * (4 * Ch + Cr ^ p) * A ^ p *
        (N : ℝ) ^ (2 - 3 * p / 2) := by
    rw [hGH_int_eq]
    have hp2pow0 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
    have hsum_le : (∫ Z : Fin N → Phase, |c0 * P Z| ^ p ∂νN +
        ∫ Z : Fin N → Phase, |Q Z| ^ p ∂νN) ≤
        (4 * Ch + Cr ^ p) * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by
      have h1 := hP_bound
      have h2 := hQ_bound
      have hsum : 4 * Ch * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) +
          Cr ^ p * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) =
          (4 * Ch + Cr ^ p) * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2) := by ring
      linarith
    calc (∫ Z : Fin N → Phase, |H Z| ^ p ∂νN)
        ≤ (2 : ℝ) ^ (p - 1) * (∫ Z : Fin N → Phase, |c0 * P Z| ^ p ∂νN +
          ∫ Z : Fin N → Phase, |Q Z| ^ p ∂νN) := hH_le
      _ ≤ (2 : ℝ) ^ (p - 1) * ((4 * Ch + Cr ^ p) * A ^ p *
            (N : ℝ) ^ (2 - 3 * p / 2)) := by
          refine mul_le_mul_of_nonneg_left hsum_le hp2pow0
      _ = (2 : ℝ) ^ (p - 1) * (4 * Ch + Cr ^ p) * A ^ p *
            (N : ℝ) ^ (2 - 3 * p / 2) := by ring
  -- convert to productLaw and take the 1/p power
  have hG_int_prod : Integrable (fun Z : Config N =>
      |transportDerivativeFormula f Φ a s Z| ^ p) (productLaw f s N) := by
    have := hG_int
    rwa [hν_eq] at this
  refine ⟨?_, ?_⟩
  · exact hG_int_prod
  · have hI_prod_le := hI_le
    rw [hν_eq] at hI_prod_le
    have hI_prod_nn : 0 ≤ ∫ Z : Config N,
        |transportDerivativeFormula f Φ a s Z| ^ p ∂(productLaw f s N) :=
      integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg _) p
    have hCp : C ^ p = (2 : ℝ) ^ (p - 1) * (4 * Ch + Cr ^ p) := by
      dsimp [C]
      have hbase0 : 0 ≤ (2 : ℝ) ^ (p - 1) * (4 * Ch + Cr ^ p) := by
        have h1 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
        have h2 : 0 ≤ 4 * Ch + Cr ^ p := by
          have := Real.rpow_nonneg hCr0 p
          positivity
        exact mul_nonneg h1 h2
      rw [← Real.rpow_mul hbase0 (1 / p) p]
      have h1p : (1 / p) * p = 1 := by field_simp [hp0.ne']
      rw [h1p, Real.rpow_one]
    have hpow_le : (∫ Z : Config N,
          |transportDerivativeFormula f Φ a s Z| ^ p ∂(productLaw f s N)) ^ (1 / p) ≤
        ((C ^ p) * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2)) ^ (1 / p) := by
      refine Real.rpow_le_rpow hI_prod_nn ?_ (by positivity)
      rw [hCp]
      exact hI_prod_le
    have hrhs : ((C ^ p) * A ^ p * (N : ℝ) ^ (2 - 3 * p / 2)) ^ (1 / p) =
        C * A * (N : ℝ) ^ (2 / p - 3 / 2) := by
      have hCpow0'' : 0 ≤ C ^ p := Real.rpow_nonneg hC0 p
      have hApow0 : 0 ≤ A ^ p := Real.rpow_nonneg hA0 p
      have hNpow0 : 0 ≤ (N : ℝ) ^ (2 - 3 * p / 2) :=
        Real.rpow_nonneg (Nat.cast_nonneg N) _
      rw [Real.mul_rpow (mul_nonneg hCpow0'' hApow0) hNpow0]
      rw [Real.mul_rpow hCpow0'' hApow0]
      rw [← Real.rpow_mul hC0 p (1 / p), ← Real.rpow_mul hA0 p (1 / p),
        ← Real.rpow_mul (Nat.cast_nonneg N) (2 - 3 * p / 2) (1 / p)]
      have h1p : p * (1 / p) = 1 := by field_simp [hp0.ne']
      rw [h1p, Real.rpow_one, Real.rpow_one]
      congr 1
      field_simp [hp0.ne']
    have hnorm_le := hpow_le.trans_eq hrhs
    have htarget : configLpNorm (productLaw f s N) p
        (fun Z : Config N => transportDerivativeFormula f Φ a s Z) =
        (∫ Z : Config N, |transportDerivativeFormula f Φ a s Z| ^ p
          ∂(productLaw f s N)) ^ (1 / p) := rfl
    rw [htarget]
    calc (∫ Z : Config N, |transportDerivativeFormula f Φ a s Z| ^ p
          ∂(productLaw f s N)) ^ (1 / p)
        ≤ C * A * (N : ℝ) ^ (2 / p - 3 / 2) := hnorm_le
      _ = C * (N : ℝ) ^ (2 / p - 3 / 2) * A := by ring


/-- Target 1: the frozen statement `pathLoss_eq_field`, proved from the
explicit transport formula bound via the d11 assembly wrapper. -/
theorem pathLoss_eq_field_m2 {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) :
    (∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
            (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N =>
                pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A) :=
  pathLoss_eq_field_of_formula_bound hbase hframe
    (pathLoss_eq_field_formula_bound hbase hframe)

end

end RieszChaos.ProofsB
