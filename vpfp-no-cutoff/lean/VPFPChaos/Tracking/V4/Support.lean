module

public import VPFPChaos.Tracking.Interface.V4
public import VPFPChaos.Tracking.F1.InitRestrict
public import VPFPChaos.Tracking.F3.ChiMeasurable
public import VPFPChaos.Tracking.F2.Flow
public import VPFPChaos.Tracking.F3.Measurability
public import VPFPChaos.Tracking.A3.Witness

/-!
# Block V4: reusable foundational support

This module collects the compiling partial support for block V4: definitional bridges
to the integrated F1/F2/F3 infrastructure, measurability of stopping objects and solution
slices, nonemptiness of the mollifier class, and (for V4) existence and basic integrability facts for the reference flow and backward operator.
It is partial support and does not claim `trkV4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.V4
open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The V4 force equals the F1 force. -/
lemma trkV4_forceN_eq_trkF1 (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) :
    trkV4_forceN N z i = trkF1_forceN N z i := rfl

/-- The V4 mollifier predicate is the F1 mollifier predicate. -/
lemma trkV4_mollifier_iff_trkF1 (φ : Pos → ℝ) :
    trkV4_Mollifier φ ↔ trkF1_Mollifier φ := by
  constructor <;> intro h <;> exact ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- The V4 stopping predicate is the F1 stopping predicate. -/
lemma trkV4_bad_iff_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkV4_bad φ m N b E Z t ↔ trkF1_bad φ m N b E Z t := by
  unfold trkV4_bad trkF1_bad trkV4_B trkF1_B trkV4_a trkF1_a trkV4_L trkF1_L
    trkV4_c trkF1_c trkV4_D trkF1_D trkV4_J trkF1_J
  rfl

/-- The V4 stopping time equals the F1 stopping time. -/
lemma trkV4_tau_eq_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) :
    trkV4_tau φ m N b M0 T E Z = trkF1_tau φ m N b M0 T E Z := by
  unfold trkV4_tau trkF1_tau trkV4_initOK trkF1_initOK trkV4_invLen trkF1_invLen
    trkV4_bad trkF1_bad trkV4_B trkF1_B trkV4_a trkF1_a trkV4_L trkF1_L
    trkV4_c trkF1_c trkV4_D trkF1_D trkV4_J trkF1_J
  rfl

/-- The V4 stopping indicator equals the F1 stopping indicator. -/
lemma trkV4_chi_eq_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkV4_chi φ m N b M0 T E Z t = trkF1_chi φ m N b M0 T E Z t := by
  unfold trkV4_chi trkF1_chi
  rw [trkV4_tau_eq_trkF1]

/-- The V4 solution predicate is the F1 solution predicate. -/
lemma trkV4_IsSolN_iff_trkF1 {N : ℕ} {ν : ℝ} {n : ℕ} {T : ℝ} {z0 : Config n}
    {w : Fin n → C(ℝ≥0, Pos)} {Z : ℝ → Config n} :
    trkV4_IsSolN N ν T z0 w Z ↔ trkF1_IsSolN N ν T z0 w Z := by
  constructor
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkV4_forceN_eq_trkF1] using h.velocity⟩
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkV4_forceN_eq_trkF1] using h.velocity⟩

/-- The V4 initial inverse-distance restriction is measurable in the initial configuration. -/
lemma trkV4_initOK_measurableSet (N : ℕ) (M0 : ℝ) (n : ℕ) :
    MeasurableSet {X : Fin n → Pos | trkV4_initOK N M0 X} := by
  simpa only [trkV4_initOK, trkF1_initOK, trkV4_invLen, trkF1_invLen] using
    VPFPChaos.Tracking.F1.trkF1_initOK_measurableSet N M0 n

/-- Almost every V4 solution agrees with the canonical measurable F1 solution. -/
lemma trkV4_canonical_eq_ae
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV4_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z ω t = VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N n (by omega : 0 < N)
          (VPFPChaos.Tracking.F3.trkF3_n_pos_of_lower hN hnlow) ν
          (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩ := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV4_IsSolN_iff_trkF1.mp h
  exact VPFPChaos.Tracking.F3.trkF3_canonical_eq_ae hT hN hL0 hIn hnlow hData hZ'

/-- Almost-everywhere measurability of a fixed time slice of a V4 solution. -/
lemma trkV4_Z_slice_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n => Z ω t) (sampleLaw n fIn W) := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV4_IsSolN_iff_trkF1.mp h
  exact VPFPChaos.Tracking.F3.trkF3_Z_slice_aemeasurable hT hN hL0 hIn hnlow hData hZ' ht

/-- Measurability of the V4 stopping indicator `χ_t` along any a.e. solution. -/
theorem trkV4_chi_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV4_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n =>
      trkV4_chi φ m N b M0 T E (Z ω) t) (sampleLaw n fIn W) := by
  have hφ' : trkF1_Mollifier φ := (trkV4_mollifier_iff_trkF1 φ).mp hφ
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV4_IsSolN_iff_trkF1.mp h
  have h := VPFPChaos.Tracking.F3.trkF3_chi_aemeasurable
    (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (N := N) (n := n)
    (φ := φ) (fIn := fIn) (W := W) (E := E) (γ := γ) (Z := Z)
    hφ' hT hm hκ hN hL0 hIn hnlow hData hZ' (b := b) (M0 := M0) t ht
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact (trkV4_chi_eq_trkF1 φ m N b M0 T E (Z ω) t).symm
open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The integrand defining `trkV4_P` is a.e. measurable when `ξ` is measurable. -/
lemma trkV4_P_integrand_aemeasurable
    {ν T : ℝ} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hG : trkV4_RefFlow ν T E γ fIn W G)
    {ξ : Pos → ℝ} (hξ : Measurable ξ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (z : Phase) :
    AEMeasurable (fun w : C(ℝ≥0, Pos) => ξ ((G s t z w) t).1) W := by
  have hp : AEMeasurable (fun w : C(ℝ≥0, Pos) => (G s t z w) t) W :=
    hG.aemeasurable s t hs hst htT z
  exact hξ.comp_aemeasurable (measurable_fst.comp_aemeasurable hp)

/-- With a bounded measurable `ξ`, the integrand of `trkV4_P` is integrable under a
Wiener measure. -/
lemma trkV4_P_integrable_of_bound
    {ν T : ℝ} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hG : trkV4_RefFlow ν T E γ fIn W G)
    {ξ : Pos → ℝ} (hξ : Measurable ξ) {M : ℝ} (hM : ∀ x : Pos, ‖ξ x‖ ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    Integrable (fun w : C(ℝ≥0, Pos) => ξ ((G s t z w) t).1) W := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hmeas := (trkV4_P_integrand_aemeasurable hG hξ hs hst htT z).aestronglyMeasurable
  refine Integrable.of_bound hmeas M ?_
  filter_upwards with w
  exact hM _

/-- A bounded measurable test function gives a bounded backward expectation. -/
lemma trkV4_P_norm_le_of_bound
    {ν T : ℝ} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hG : trkV4_RefFlow ν T E γ fIn W G)
    {ξ : Pos → ℝ} (hξ : Measurable ξ) {M : ℝ} (hM : ∀ x : Pos, ‖ξ x‖ ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    ‖trkV4_P W G ξ s t z‖ ≤ M := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hint := trkV4_P_integrable_of_bound hW hG hξ hM hs hst htT z
  calc ‖trkV4_P W G ξ s t z‖
      = ‖∫ w : C(ℝ≥0, Pos), ξ ((G s t z w) t).1 ∂W‖ := rfl
    _ ≤ ∫ w : C(ℝ≥0, Pos), ‖ξ ((G s t z w) t).1‖ ∂W :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _w : C(ℝ≥0, Pos), M ∂W := by
        refine integral_mono hint.norm ?_ ?_
        · exact integrable_const M
        · intro w
          exact hM _
    _ = M := by simp

/-- In particular, for `|ξ| ≤ 1`, the backward expectation has norm at most one. -/
lemma trkV4_P_norm_le_one
    {ν T : ℝ} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hG : trkV4_RefFlow ν T E γ fIn W G)
    {ξ : Pos → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ x : Pos, ‖ξ x‖ ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    ‖trkV4_P W G ξ s t z‖ ≤ 1 :=
  trkV4_P_norm_le_of_bound hW hG hξ hξ1 hs hst htT z
open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.F2
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- **V4 reference flow existence.** For an `IsData` field on `[0,T]` and
`0 ≤ ν ≤ 1`, the two-parameter reference flow of the V4 interface exists. -/
theorem trkV4_refFlow_exists
    {T C0 m κ ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) :
    ∃ G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase,
      trkV4_RefFlow ν T E γ fIn W G := by
  obtain ⟨G, hFlow, hagree⟩ := trkF2_flow_exists hT hm hκ hν0 hν1 hD
  refine ⟨G, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s t hs hst htT z w
    have h := hFlow.isRefFrom s t hs hst htT z w
    exact ⟨h.continuousOn, h.integrable, h.start, h.position, h.velocity⟩
  · intro s t hs hst htT z
    exact hFlow.aemeasurable s t hs hst htT z
  · filter_upwards [hagree] with p hp hzero t ht
    exact hp hzero t ht t ⟨ht.1, le_rfl⟩

/-- **V4 reference flow existence under the interface quantifier shape.** -/
theorem trkV4_refFlow_exists_of_interface
    {T C0 m κ ν L0 b : ℝ} {N : ℕ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hb : 0 < b) (hL0 : 2 * b + 1 < L0) (hN : 2 ≤ N) (hIn : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) :
    ∃ G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase,
      trkV4_RefFlow ν T E γ fIn W G := by
  have hL0pos : 0 < L0 := by linarith
  have hνpos : 0 < ν :=
    VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0pos hN hIn
  exact trkV4_refFlow_exists hT hm hκ hνpos.le hIn.2 hD
open CoulombCutoff
open VPFPChaos.Tracking.Interface

/-- There exists a smooth radial probability density supported in the half-ball, in the
sense of the V4 interface. -/
theorem trkV4_exists_mollifier : ∃ φ : Pos → ℝ, trkV4_Mollifier φ := by
  obtain ⟨φ, hφ⟩ := VPFPChaos.Tracking.A3.trkA3_exists_mollifier
  exact ⟨φ, ⟨hφ.2.1, hφ.2.2.1, hφ.1, hφ.2.2.2.1, hφ.2.2.2.2⟩⟩

end VPFPChaos.Tracking.V4
