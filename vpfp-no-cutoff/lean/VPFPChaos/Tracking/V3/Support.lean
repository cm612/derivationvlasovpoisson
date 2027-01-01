module

public import VPFPChaos.Tracking.Interface.V3
public import VPFPChaos.Tracking.Interface.V4
public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.F1.InitRestrict
public import VPFPChaos.Tracking.F3.ChiMeasurable
public import VPFPChaos.Tracking.A3.Witness

/-!
# Block V3: reusable foundational support

This module collects the compiling partial support for block V3: definitional bridges
to the integrated F1/F2/F3 infrastructure, measurability of stopping objects and solution
slices, nonemptiness of the mollifier class.
It is partial support and does not claim `trkV3All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.V3
open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The V3 force equals the F1 force. -/
lemma trkV3_forceN_eq_trkF1 (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) :
    trkV3_forceN N z i = trkF1_forceN N z i := rfl

/-- The V3 mollifier predicate is the F1 mollifier predicate. -/
lemma trkV3_mollifier_iff_trkF1 (φ : Pos → ℝ) :
    trkV3_Mollifier φ ↔ trkF1_Mollifier φ := by
  constructor <;> intro h <;> exact ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- The V3 stopping predicate is the F1 stopping predicate. -/
lemma trkV3_bad_iff_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkV3_bad φ m N b E Z t ↔ trkF1_bad φ m N b E Z t := by
  unfold trkV3_bad trkF1_bad trkV3_B trkF1_B trkV3_a trkF1_a trkV3_L trkF1_L
    trkV3_c trkF1_c trkV3_D trkF1_D trkV3_J trkF1_J
  rfl

/-- The V3 stopping time equals the F1 stopping time. -/
lemma trkV3_tau_eq_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) :
    trkV3_tau φ m N b M0 T E Z = trkF1_tau φ m N b M0 T E Z := by
  unfold trkV3_tau trkF1_tau trkV3_initOK trkF1_initOK trkV3_invLen trkF1_invLen
    trkV3_bad trkF1_bad trkV3_B trkF1_B trkV3_a trkF1_a trkV3_L trkF1_L
    trkV3_c trkF1_c trkV3_D trkF1_D trkV3_J trkF1_J
  rfl

/-- The V3 stopping indicator equals the F1 stopping indicator. -/
lemma trkV3_chi_eq_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkV3_chi φ m N b M0 T E Z t = trkF1_chi φ m N b M0 T E Z t := by
  unfold trkV3_chi trkF1_chi
  rw [trkV3_tau_eq_trkF1]

/-- The V3 solution predicate is the F1 solution predicate. -/
lemma trkV3_IsSolN_iff_trkF1 {N : ℕ} {ν : ℝ} {n : ℕ} {T : ℝ} {z0 : Config n}
    {w : Fin n → C(ℝ≥0, Pos)} {Z : ℝ → Config n} :
    trkV3_IsSolN N ν T z0 w Z ↔ trkF1_IsSolN N ν T z0 w Z := by
  constructor
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkV3_forceN_eq_trkF1] using h.velocity⟩
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkV3_forceN_eq_trkF1] using h.velocity⟩

/-- The V3 spatial reference measure equals the F2 spatial reference measure. -/
lemma trkV3_rho_eq_trkF2 (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) :
    trkV3_rho fIn W γ t = trkF2_rho fIn W γ t := rfl

/-- The V3 weight equals the V4 weight. -/
lemma trkV3_w_eq_trkV4 (m lam : ℝ) (z : Phase) :
    trkV3_w m lam z = trkV4_w m lam z := rfl

/-- The V3 phase reference measure equals the V4 phase reference measure. -/
lemma trkV3_refPhase_eq_trkV4 (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) :
    trkV3_refPhase fIn W γ t = trkV4_refPhase fIn W γ t := rfl

/-- The V3 phase density equals the V4 phase density. -/
lemma trkV3_f_eq_trkV4 (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) (z : Phase) :
    trkV3_f fIn W γ t z = trkV4_f fIn W γ t z := rfl

/-- The V3 reference measure `ω_t` equals the V4 reference measure `ω_t`. -/
lemma trkV3_omega_eq_trkV4 (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (m lam : ℝ) (t : ℝ) :
    trkV3_omega fIn W γ m lam t = trkV4_omega fIn W γ m lam t := rfl

/-- The V3 initial inverse-distance restriction is measurable. -/
lemma trkV3_initOK_measurableSet (N : ℕ) (M0 : ℝ) (n : ℕ) :
    MeasurableSet {X : Fin n → Pos | trkV3_initOK N M0 X} := by
  simpa only [trkV3_initOK, trkF1_initOK, trkV3_invLen, trkF1_invLen] using
    VPFPChaos.Tracking.F1.trkF1_initOK_measurableSet N M0 n

/-- Almost every V3 solution agrees with the canonical measurable F1 solution. -/
lemma trkV3_canonical_eq_ae
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV3_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z ω t = VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N n (by omega : 0 < N)
          (VPFPChaos.Tracking.F3.trkF3_n_pos_of_lower hN hnlow) ν
          (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩ := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV3_IsSolN_iff_trkF1.mp h
  exact VPFPChaos.Tracking.F3.trkF3_canonical_eq_ae hT hN hL0 hIn hnlow hData hZ'

/-- Almost-everywhere measurability of a fixed time slice of a V3 solution. -/
lemma trkV3_Z_slice_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n => Z ω t) (sampleLaw n fIn W) := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV3_IsSolN_iff_trkF1.mp h
  exact VPFPChaos.Tracking.F3.trkF3_Z_slice_aemeasurable hT hN hL0 hIn hnlow hData hZ' ht

/-- Measurability of the V3 stopping indicator `χ_t` along any a.e. solution. -/
theorem trkV3_chi_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV3_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n =>
      trkV3_chi φ m N b M0 T E (Z ω) t) (sampleLaw n fIn W) := by
  have hφ' : trkF1_Mollifier φ := (trkV3_mollifier_iff_trkF1 φ).mp hφ
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV3_IsSolN_iff_trkF1.mp h
  have h := VPFPChaos.Tracking.F3.trkF3_chi_aemeasurable
    (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (N := N) (n := n)
    (φ := φ) (fIn := fIn) (W := W) (E := E) (γ := γ) (Z := Z)
    hφ' hT hm hκ hN hL0 hIn hnlow hData hZ' (b := b) (M0 := M0) t ht
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact (trkV3_chi_eq_trkF1 φ m N b M0 T E (Z ω) t).symm
open CoulombCutoff
open VPFPChaos.Tracking.Interface

/-- There exists a smooth radial probability density supported in the half-ball, in the
sense of the V3 interface. -/
theorem trkV3_exists_mollifier : ∃ φ : Pos → ℝ, trkV3_Mollifier φ := by
  obtain ⟨φ, hφ⟩ := VPFPChaos.Tracking.A3.trkA3_exists_mollifier
  exact ⟨φ, ⟨hφ.2.1, hφ.2.2.1, hφ.1, hφ.2.2.2.1, hφ.2.2.2.2⟩⟩

end VPFPChaos.Tracking.V3
