module

public import VPFPChaos.Tracking.F3.ChiMeasurable
public import VPFPChaos.Tracking.F3.LTauRef
public import VPFPChaos.Tracking.F3.MeasurabilityRef
public import VPFPChaos.Tracking.F3.ContinuityRef
public import VPFPChaos.Tracking.RefData

/-!
# Block F3: measurability of the stopping indicator under `RefData`

`F3/ChiMeasurable.lean` proves the rational-measurement description of `t < τ` and the
a.e. measurability of `trkF1_chi` using `IsData`; this file restates both results for
`trkP3_RefData` plus an explicit uniform `1/4`-Hölder time modulus of `E`.

Main declarations: `trkF3_measurableSet_strengthenedState_ref`,
`trkF3_chi_aemeasurable_ref`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The set defined by the strengthened state inequalities is measurable. -/
lemma trkF3_measurableSet_strengthenedState_ref
    (T C0 m κ ν : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {N : ℕ} {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hN : 2 ≤ N) (b : ℝ) {n : ℕ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) T)
    (k : ℕ) :
    MeasurableSet {z : Config n | trkF3_strengthenedState φ m N b E q k z} := by
  classical
  have hapos : 0 < trkF1_a N := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
  have hKacont : Continuous (trkF1_Ka φ (trkF1_a N)) :=
    trkF3_Ka_continuous φ hφ hapos
  have hEcont : Continuous (fun x : Pos => E q x) :=
    trkF3_E_continuous_space_of_refdata hData hq
  let F : Config n → Fin n → Pos := fun z i =>
    (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((z i).1 - (z j).1)
      - E q (z i).1
  have hFcont : Continuous F := by
    refine continuous_pi_iff.mpr fun i => ?_
    have hzi : Continuous (fun z : Config n => (z i).1) :=
      continuous_fst.comp (continuous_apply i)
    have hsum : Continuous (fun z : Config n =>
        ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((z i).1 - (z j).1)) := by
      refine trkF3_continuous_finset_sum (s := Finset.univ) fun j _ => ?_
      exact hKacont.comp (hzi.sub (continuous_fst.comp (continuous_apply j)))
    have hE : Continuous (fun z : Config n => E q (z i).1) := hEcont.comp hzi
    exact (hsum.const_smul (N : ℝ)⁻¹).sub hE
  have hBmeas : MeasurableSet {z : Config n | ∀ i : Fin n,
      ‖F z i‖ ≤ trkF1_B b N - (1 : ℝ) / (k : ℝ)} := by
    have hset : {z : Config n | ∀ i : Fin n,
        ‖F z i‖ ≤ trkF1_B b N - (1 : ℝ) / (k : ℝ)} =
        ⋂ i : Fin n, {z : Config n | ‖F z i‖ ≤ trkF1_B b N - (1 : ℝ) / (k : ℝ)} := by
      ext z; simp
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_le ((continuous_pi_iff.mp hFcont i).norm.measurable) measurable_const
  have hVmeas : MeasurableSet {z : Config n | ∀ i : Fin n,
      ‖(z i).2‖ ≤ (N : ℝ) - (1 : ℝ) / (k : ℝ)} := by
    have hset : {z : Config n | ∀ i : Fin n,
        ‖(z i).2‖ ≤ (N : ℝ) - (1 : ℝ) / (k : ℝ)} =
        ⋂ i : Fin n, {z : Config n | ‖(z i).2‖ ≤ (N : ℝ) - (1 : ℝ) / (k : ℝ)} := by
      ext z; simp
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    have hcont : Continuous (fun z : Config n => ‖(z i).2‖) :=
      (continuous_snd.comp (continuous_apply i)).norm
    exact measurableSet_le hcont.measurable measurable_const
  have hXmeas : MeasurableSet {z : Config n | ∀ i : Fin n,
      ‖(z i).1‖ ≤ (N : ℝ) ^ (trkF1_J m) - (1 : ℝ) / (k : ℝ)} := by
    have hset : {z : Config n | ∀ i : Fin n,
        ‖(z i).1‖ ≤ (N : ℝ) ^ (trkF1_J m) - (1 : ℝ) / (k : ℝ)} =
        ⋂ i : Fin n, {z : Config n | ‖(z i).1‖ ≤ (N : ℝ) ^ (trkF1_J m) - (1 : ℝ) / (k : ℝ)} := by
      ext z; simp
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    have hcont : Continuous (fun z : Config n => ‖(z i).1‖) :=
      (continuous_fst.comp (continuous_apply i)).norm
    exact measurableSet_le hcont.measurable measurable_const
  have hDmeas : MeasurableSet {z : Config n | ∀ i j : Fin n, i ≠ j →
      (N : ℝ) ^ (-4 : ℝ) + (1 : ℝ) / (k : ℝ) ≤ ‖(z i).1 - (z j).1‖} := by
    have hset : {z : Config n | ∀ i j : Fin n, i ≠ j →
        (N : ℝ) ^ (-4 : ℝ) + (1 : ℝ) / (k : ℝ) ≤ ‖(z i).1 - (z j).1‖} =
        ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
          {z : Config n | (N : ℝ) ^ (-4 : ℝ) + (1 : ℝ) / (k : ℝ) ≤
            ‖(z p.1.1).1 - (z p.1.2).1‖} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h p
        exact h p.1.1 p.1.2 p.2
      · intro h i j hij
        exact h ⟨(i, j), hij⟩
    rw [hset]
    refine MeasurableSet.iInter fun p => ?_
    have hcont : Continuous (fun z : Config n => ‖(z p.1.1).1 - (z p.1.2).1‖) :=
      ((continuous_fst.comp (continuous_apply p.1.1)).sub
        (continuous_fst.comp (continuous_apply p.1.2))).norm
    exact measurableSet_le measurable_const hcont.measurable
  exact hBmeas.inter (hVmeas.inter (hXmeas.inter hDmeas))


/-- Measurability of the stopping indicator `χ_t` along any a.e. solution under the F3
range assumptions. -/
theorem trkF3_chi_aemeasurable_ref
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n =>
      trkF1_chi φ m N b M0 T E (Z ω) t) (sampleLaw n fIn W) := by
  classical
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlow
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0 hN hIn
  have hν0 : 0 ≤ ν := hνpos.le
  have hν1 : ν ≤ 1 := hIn.2
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF3_initialMeasure_isProb hData.mass
  let I : Interaction := VPFPChaos.Tracking.F1.trkF1_scaledI N n hNpos hnpos ν hνpos
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hTnn_val : (Tnn : ℝ) = T := rfl
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  -- the canonical rational evaluation is measurable at each rational time
  have hZq : ∀ q : ℚ, AEMeasurable
      (fun ω : Config n × Noise n => trkF3_ZcanAt I Tnn ω q) P := by
    intro q
    have h := trkF3_ZcanAt_aemeasurable
      (I := I) (Tnn := Tnn) (n := n)
      (μ := Measure.pi fun _ : Fin n => initialMeasure fIn) W hData.wiener q
    simpa [P, sampleLaw] using h
  -- measurable set of sample paths satisfying the rational criterion
  let Q : Type := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t}
  let Em : Set (Config n × Noise n) :=
    {ω | trkF1_initOK N M0 (fun i : Fin n => (trkF3_ZcanAt I Tnn ω 0 i).1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ q : Q,
        trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)}
  have hEm_null : NullMeasurableSet Em P := by
    have hX0 : AEMeasurable
        (fun ω : Config n × Noise n => fun i : Fin n => (trkF3_ZcanAt I Tnn ω 0 i).1) P := by
      have hval := hZq 0
      have hmap : Continuous (fun z : Config n => fun i : Fin n => (z i).1) := by
        refine continuous_pi_iff.mpr fun i => ?_
        exact continuous_fst.comp (continuous_apply i)
      exact hmap.measurable.comp_aemeasurable hval
    have hInitMeas : MeasurableSet {X : Fin n → Pos | trkF1_initOK N M0 X} :=
      VPFPChaos.Tracking.F1.trkF1_initOK_measurableSet N M0 n
    have hInitNull : NullMeasurableSet
        {ω : Config n × Noise n | trkF1_initOK N M0 (fun i : Fin n => (trkF3_ZcanAt I Tnn ω 0 i).1)} P := by
      have h := hX0.nullMeasurable hInitMeas
      simpa [Set.preimage] using h
    -- helper: for fixed k, the countable intersection is null measurable
    have hInter : ∀ k : ℕ, NullMeasurableSet
        {ω : Config n × Noise n | ∀ q : Q,
          trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} P := by
      intro k
      have hqmeas : ∀ q : Q, NullMeasurableSet
          {ω : Config n × Noise n |
            trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} P := by
        intro q
        have hqIcc : (q.1 : ℝ) ∈ Icc (0 : ℝ) T := ⟨q.2.1, le_trans q.2.2 ht.2⟩
        have hset := trkF3_measurableSet_strengthenedState_ref
          (n := n) T C0 m κ ν hT hm hκ φ hφ hData hN b hqIcc k
        have hpre := (hZq q.1).nullMeasurable hset
        simpa [Set.preimage] using hpre
      have hseteq : {ω : Config n × Noise n | ∀ q : Q,
          trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} =
          ⋂ q : Q, {ω : Config n × Noise n |
            trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} := by
        ext ω; simp
      rw [hseteq]
      exact NullMeasurableSet.iInter hqmeas
    have hExists : NullMeasurableSet
        {ω : Config n × Noise n | ∃ k : ℕ, 1 ≤ k ∧ ∀ q : Q,
          trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} P := by
      have hseteq : {ω : Config n × Noise n | ∃ k : ℕ, 1 ≤ k ∧ ∀ q : Q,
            trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} =
          ⋃ k : {k : ℕ // 1 ≤ k}, {ω : Config n × Noise n | ∀ q : Q,
            trkF3_strengthenedState φ m N b E (q.1 : ℝ) k.1 (trkF3_ZcanAt I Tnn ω q.1)} := by
        ext ω; simp [Subtype.exists]
      rw [hseteq]
      exact NullMeasurableSet.iUnion fun k => hInter k.1
    have hEm_eq : Em = {ω : Config n × Noise n |
        trkF1_initOK N M0 (fun i : Fin n => (trkF3_ZcanAt I Tnn ω 0 i).1)} ∩
        {ω : Config n × Noise n | ∃ k : ℕ, 1 ≤ k ∧ ∀ q : Q,
          trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (trkF3_ZcanAt I Tnn ω q.1)} := rfl
    rw [hEm_eq]
    exact hInitNull.inter hExists
  -- a.e. equality with the actual stopping event
  have hcan_ae := trkF3_canonical_eq_ae_ref hT hN hL0 hIn hnlow hData hZ
  have hEvent : ∀ᵐ ω ∂P, (t < trkF1_tau φ m N b M0 T E (Z ω) ↔ ω ∈ Em) := by
    filter_upwards [hZ, hcan_ae] with ω hsol hcan
    have hiff := trkF3_lt_tau_iff_strengthened_ref
      (b := b) (M0 := M0) T C0 m κ hT hm hκ hφ hν0 hν1 hData CS hCS hTime hN hnpos hsol ht
    constructor
    · intro hlt
      rw [hiff] at hlt
      obtain ⟨hinitZ, k, hk1, hqZ⟩ := hlt
      refine ⟨?_, k, hk1, ?_⟩
      · have hq0Icc : ((0 : ℚ) : ℝ) ∈ Icc (0 : ℝ) T := by
          simp only [Rat.cast_zero]
          exact ⟨le_rfl, hT.le⟩
        have hq0IccTnn : ((0 : ℚ) : ℝ) ∈ Icc (0 : ℝ) (Tnn : ℝ) := by
          rw [hTnn_val]; exact hq0Icc
        have h0 := hcan ((0 : ℚ) : ℝ) hq0Icc
        have hZcan0 : trkF3_ZcanAt I Tnn ω 0 =
            VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ω ⟨((0 : ℚ) : ℝ), hq0IccTnn⟩ := by
          unfold trkF3_ZcanAt
          rw [dif_pos hq0IccTnn]
        have hEq : trkF3_ZcanAt I Tnn ω 0 = Z ω ((0 : ℚ) : ℝ) := by
          rw [hZcan0]
          exact h0.symm
        have hinitZ' : trkF1_initOK N M0 (fun i : Fin n => (Z ω ((0 : ℚ) : ℝ) i).1) := by
          simpa only [Rat.cast_zero] using hinitZ
        simpa [hEq] using hinitZ'
      · intro q
        have hqIcc : (q.1 : ℝ) ∈ Icc (0 : ℝ) T := ⟨q.2.1, le_trans q.2.2 ht.2⟩
        have hqIccTnn : (q.1 : ℝ) ∈ Icc (0 : ℝ) (Tnn : ℝ) := by
          rw [hTnn_val]; exact hqIcc
        have hZcanq : trkF3_ZcanAt I Tnn ω q.1 =
            VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ω ⟨(q.1 : ℝ), hqIccTnn⟩ := by
          unfold trkF3_ZcanAt
          rw [dif_pos hqIccTnn]
        have hEq : trkF3_ZcanAt I Tnn ω q.1 = Z ω (q.1 : ℝ) := by
          rw [hZcanq]
          exact (hcan (q.1 : ℝ) hqIcc).symm
        have hst := trkF3_strengthened_eq_state (φ := φ) (m := m) (N := N) (b := b)
          (E := E) (Z := Z ω) (k := k) (q := (q.1 : ℝ))
        have hq := hqZ q.1 q.2.1 q.2.2
        have hqstate : trkF3_strengthenedState φ m N b E (q.1 : ℝ) k (Z ω (q.1 : ℝ)) :=
          hst.mp hq
        simpa [hEq] using hqstate
    · intro hmem
      rw [hiff]
      obtain ⟨hinitM, k, hk1, hqM⟩ := hmem
      refine ⟨?_, k, hk1, ?_⟩
      · have hq0Icc : ((0 : ℚ) : ℝ) ∈ Icc (0 : ℝ) T := by
          simp only [Rat.cast_zero]
          exact ⟨le_rfl, hT.le⟩
        have hq0IccTnn : ((0 : ℚ) : ℝ) ∈ Icc (0 : ℝ) (Tnn : ℝ) := by
          rw [hTnn_val]; exact hq0Icc
        have hZcan0 : trkF3_ZcanAt I Tnn ω 0 =
            VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ω ⟨((0 : ℚ) : ℝ), hq0IccTnn⟩ := by
          unfold trkF3_ZcanAt
          rw [dif_pos hq0IccTnn]
        have hEq : trkF3_ZcanAt I Tnn ω 0 = Z ω ((0 : ℚ) : ℝ) := by
          rw [hZcan0]
          exact (hcan ((0 : ℚ) : ℝ) hq0Icc).symm
        have hinitM' : trkF1_initOK N M0
            (fun i : Fin n => (Z ω ((0 : ℚ) : ℝ) i).1) := by
          simpa only [hEq] using hinitM
        simpa only [Rat.cast_zero] using hinitM'
      · intro q hq0 hqt
        let q' : Q := ⟨q, hq0, hqt⟩
        have hqIcc : (q : ℝ) ∈ Icc (0 : ℝ) T := ⟨hq0, le_trans hqt ht.2⟩
        have hqIccTnn : (q : ℝ) ∈ Icc (0 : ℝ) (Tnn : ℝ) := by
          rw [hTnn_val]; exact hqIcc
        have hZcanq : trkF3_ZcanAt I Tnn ω q =
            VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ω ⟨(q : ℝ), hqIccTnn⟩ := by
          unfold trkF3_ZcanAt
          rw [dif_pos hqIccTnn]
        have hEq : trkF3_ZcanAt I Tnn ω q = Z ω (q : ℝ) := by
          rw [hZcanq]
          exact (hcan (q : ℝ) hqIcc).symm
        have hst := hqM q'
        dsimp [q'] at hst
        have hst' : trkF3_strengthenedState φ m N b E (q : ℝ) k (Z ω (q : ℝ)) := by
          simpa [hEq] using hst
        exact (trkF3_strengthened_eq_state (φ := φ) (m := m) (N := N) (b := b)
          (E := E) (Z := Z ω) (k := k) (q := (q : ℝ))).mpr hst'
  -- conclude measurability of the indicator
  have hind_meas : AEMeasurable
      (fun ω : Config n × Noise n => (Em.indicator fun _ => (1 : ℝ)) ω) P :=
    (aemeasurable_const : AEMeasurable (fun _ : Config n × Noise n => (1 : ℝ)) P).indicator₀
      hEm_null
  refine hind_meas.congr ?_
  filter_upwards [hEvent] with ω hiff
  unfold trkF1_chi
  by_cases h : t < trkF1_tau φ m N b M0 T E (Z ω)
  · have hmem : ω ∈ Em := hiff.mp h
    simp [Set.indicator, h, hmem]
  · have hmem : ω ∉ Em := by
      intro hm
      exact h (hiff.mpr hm)
    simp [Set.indicator, h, hmem]

end VPFPChaos.Tracking.F3
