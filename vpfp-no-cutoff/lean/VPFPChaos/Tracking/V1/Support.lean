module

public import VPFPChaos.Tracking.Interface.V1
public import VPFPChaos.Tracking.F1.InitRestrict
public import VPFPChaos.Tracking.F3.ChiMeasurable
public import VPFPChaos.Tracking.A3.Witness

/-!
# Block V1: reusable foundational support

This module collects the compiling partial support for block V1: definitional bridges
to the integrated F1/F2/F3 infrastructure, measurability of stopping objects and solution
slices, nonemptiness of the mollifier class.
It is partial support and does not claim `trkV1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.V1
open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The V1 force equals the F1 force. -/
lemma trkV1_forceN_eq_trkF1 (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) :
    trkV1_forceN N z i = trkF1_forceN N z i := rfl

/-- The V1 mollifier predicate is the F1 mollifier predicate. -/
lemma trkV1_mollifier_iff_trkF1 (φ : Pos → ℝ) :
    trkV1_Mollifier φ ↔ trkF1_Mollifier φ := by
  constructor <;> intro h <;> exact ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- The V1 stopping predicate is the F1 stopping predicate. -/
lemma trkV1_bad_iff_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkV1_bad φ m N b E Z t ↔ trkF1_bad φ m N b E Z t := by
  unfold trkV1_bad trkF1_bad trkV1_B trkF1_B trkV1_a trkF1_a trkV1_L trkF1_L
    trkV1_c trkF1_c trkV1_D trkF1_D trkV1_J trkF1_J
  rfl

/-- The V1 stopping time equals the F1 stopping time. -/
lemma trkV1_tau_eq_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) :
    trkV1_tau φ m N b M0 T E Z = trkF1_tau φ m N b M0 T E Z := by
  unfold trkV1_tau trkF1_tau trkV1_initOK trkF1_initOK trkV1_invLen trkF1_invLen
    trkV1_bad trkF1_bad trkV1_B trkF1_B trkV1_a trkF1_a trkV1_L trkF1_L
    trkV1_c trkF1_c trkV1_D trkF1_D trkV1_J trkF1_J
  rfl

/-- The V1 stopping indicator equals the F1 stopping indicator. -/
lemma trkV1_chi_eq_trkF1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkV1_chi φ m N b M0 T E Z t = trkF1_chi φ m N b M0 T E Z t := by
  unfold trkV1_chi trkF1_chi
  rw [trkV1_tau_eq_trkF1]

/-- The V1 solution predicate is the F1 solution predicate. -/
lemma trkV1_IsSolN_iff_trkF1 {N : ℕ} {ν : ℝ} {n : ℕ} {T : ℝ} {z0 : Config n}
    {w : Fin n → C(ℝ≥0, Pos)} {Z : ℝ → Config n} :
    trkV1_IsSolN N ν T z0 w Z ↔ trkF1_IsSolN N ν T z0 w Z := by
  constructor
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkV1_forceN_eq_trkF1] using h.velocity⟩
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkV1_forceN_eq_trkF1] using h.velocity⟩

/-- The V1 initial inverse-distance restriction is measurable. -/
lemma trkV1_initOK_measurableSet (N : ℕ) (M0 : ℝ) (n : ℕ) :
    MeasurableSet {X : Fin n → Pos | trkV1_initOK N M0 X} := by
  simpa only [trkV1_initOK, trkF1_initOK, trkV1_invLen, trkF1_invLen] using
    VPFPChaos.Tracking.F1.trkF1_initOK_measurableSet N M0 n

/-- Almost every V1 solution agrees with the canonical measurable F1 solution. -/
lemma trkV1_canonical_eq_ae
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z ω t = VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N n (by omega : 0 < N)
          (VPFPChaos.Tracking.F3.trkF3_n_pos_of_lower hN hnlow) ν
          (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩ := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV1_IsSolN_iff_trkF1.mp h
  exact VPFPChaos.Tracking.F3.trkF3_canonical_eq_ae hT hN hL0 hIn hnlow hData hZ'

/-- Almost-everywhere measurability of a fixed time slice of a V1 solution. -/
lemma trkV1_Z_slice_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n => Z ω t) (sampleLaw n fIn W) := by
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV1_IsSolN_iff_trkF1.mp h
  exact VPFPChaos.Tracking.F3.trkF3_Z_slice_aemeasurable hT hN hL0 hIn hnlow hData hZ' ht

/-- Measurability of the V1 stopping indicator `χ_t` along any a.e. solution. -/
theorem trkV1_chi_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n =>
      trkV1_chi φ m N b M0 T E (Z ω) t) (sampleLaw n fIn W) := by
  have hφ' : trkF1_Mollifier φ := (trkV1_mollifier_iff_trkF1 φ).mp hφ
  have hZ' : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω h
    exact trkV1_IsSolN_iff_trkF1.mp h
  have h := VPFPChaos.Tracking.F3.trkF3_chi_aemeasurable
    (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (N := N) (n := n)
    (φ := φ) (fIn := fIn) (W := W) (E := E) (γ := γ) (Z := Z)
    hφ' hT hm hκ hN hL0 hIn hnlow hData hZ' (b := b) (M0 := M0) t ht
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact (trkV1_chi_eq_trkF1 φ m N b M0 T E (Z ω) t).symm



/-- The shell function `trkV1_Lh` is measurable in the configuration when the evaluation
point is a continuous function of the configuration. -/
lemma trkV1_Lh_measurable_of_continuous (N : ℕ) {n : ℕ} (h : ℝ)
    {X : Config n → Pos} (hX : Continuous X) :
    Measurable (fun z : Config n => trkV1_Lh N z h (X z)) := by
  classical
  unfold trkV1_Lh
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  have hdist : Continuous (fun z : Config n => ‖X z - (z j).1‖) :=
    (hX.sub (continuous_fst.comp (continuous_apply j))).norm
  have hcond : MeasurableSet {z : Config n |
      h ≤ ‖X z - (z j).1‖ ∧ ‖X z - (z j).1‖ < 2 * h} :=
    (measurableSet_le measurable_const hdist.measurable).inter
      (measurableSet_lt hdist.measurable measurable_const)
  have hval : Measurable (fun z : Config n =>
      ENNReal.ofReal ((‖X z - (z j).1‖ ^ 2)⁻¹)) := by
    exact ENNReal.measurable_ofReal.comp (((hdist.pow 2).measurable).inv)
  exact Measurable.ite hcond hval measurable_const

/-- With a fixed evaluation point `x`, `trkV1_Lh` is measurable in the configuration. -/
lemma trkV1_Lh_measurable_const (N : ℕ) {n : ℕ} (h : ℝ) (x : Pos) :
    Measurable (fun z : Config n => trkV1_Lh N z h x) :=
  trkV1_Lh_measurable_of_continuous N h (continuous_const : Continuous fun _ : Config n => x)

/-- With the evaluation point `X_i`, `trkV1_Lh` is measurable in the configuration. -/
lemma trkV1_Lh_measurable_eval (N : ℕ) {n : ℕ} (h : ℝ) (i : Fin n) :
    Measurable (fun z : Config n => trkV1_Lh N z h (z i).1) :=
  trkV1_Lh_measurable_of_continuous N h
    (continuous_fst.comp (continuous_apply i))

/-- The event `t < τ` is null-measurable along any a.e. V1 solution. -/
lemma trkV1_lt_tau_nullMeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    NullMeasurableSet {ω : Config n × Noise n |
      t < trkV1_tau φ m N b M0 T E (Z ω)} (sampleLaw n fIn W) := by
  have hchi := trkV1_chi_aemeasurable (C0 := C0) (m := m) (κ := κ) (ν := ν)
    (L0 := L0) (N := N) (n := n) (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hData hZ
    (b := b) (M0 := M0) t ht
  have hset : {ω : Config n × Noise n | t < trkV1_tau φ m N b M0 T E (Z ω)} =
      {ω : Config n × Noise n | trkV1_chi φ m N b M0 T E (Z ω) t = 1} := by
    ext ω
    unfold trkV1_chi
    by_cases h : t < trkV1_tau φ m N b M0 T E (Z ω) <;> simp [h]
  rw [hset]
  exact hchi.nullMeasurable (measurableSet_singleton 1)

/-- The event `t < τ` together with a positive shell function at a fixed point is
null-measurable along any a.e. V1 solution. -/
lemma trkV1_shell_event_const_nullMeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (h : ℝ) (x : Pos) :
    NullMeasurableSet {ω : Config n × Noise n |
      t < trkV1_tau φ m N b M0 T E (Z ω) ∧ 0 < trkV1_Lh N (Z ω t) h x}
      (sampleLaw n fIn W) := by
  have hlt := trkV1_lt_tau_nullMeasurable (C0 := C0) (ν := ν) (L0 := L0) (N := N)
    (n := n) (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hData hZ (b := b) (M0 := M0) t ht
  have hslice := trkV1_Z_slice_aemeasurable (C0 := C0) (ν := ν) (L0 := L0) (N := N)
    (n := n) hT hN hL0 hIn hnlow hData hZ ht
  have hmeas := trkV1_Lh_measurable_const (n := n) N h x
  have hpos : MeasurableSet {z : Config n | 0 < trkV1_Lh N z h x} :=
    measurableSet_lt measurable_const hmeas
  have hpre : NullMeasurableSet {ω : Config n × Noise n |
      0 < trkV1_Lh N (Z ω t) h x} (sampleLaw n fIn W) := by
    have h := hslice.nullMeasurable hpos
    simpa [Set.preimage] using h
  exact hlt.inter hpre

/-- The event `t < τ` together with a positive shell function at `Z_i(t)` is
null-measurable along any a.e. V1 solution. -/
lemma trkV1_shell_event_eval_nullMeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (h : ℝ) (i : Fin n) :
    NullMeasurableSet {ω : Config n × Noise n |
      t < trkV1_tau φ m N b M0 T E (Z ω) ∧
        0 < trkV1_Lh N (Z ω t) h (Z ω t i).1}
      (sampleLaw n fIn W) := by
  have hlt := trkV1_lt_tau_nullMeasurable (C0 := C0) (ν := ν) (L0 := L0) (N := N)
    (n := n) (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hData hZ (b := b) (M0 := M0) t ht
  have hslice := trkV1_Z_slice_aemeasurable (C0 := C0) (ν := ν) (L0 := L0) (N := N)
    (n := n) hT hN hL0 hIn hnlow hData hZ ht
  have hmeas := trkV1_Lh_measurable_eval (n := n) N h i
  have hpos : MeasurableSet {z : Config n | 0 < trkV1_Lh N z h (z i).1} :=
    measurableSet_lt measurable_const hmeas
  have hpre : NullMeasurableSet {ω : Config n × Noise n |
      0 < trkV1_Lh N (Z ω t) h (Z ω t i).1} (sampleLaw n fIn W) := by
    have h := hslice.nullMeasurable hpos
    simpa [Set.preimage] using h
  exact hlt.inter hpre

/-- The squared shell integrand at a fixed point is a.e. measurable along any a.e. V1
solution. -/
lemma trkV1_shell_integrand_const_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (h : ℝ) (x : Pos) :
    AEMeasurable (fun ω : Config n × Noise n =>
      (ENNReal.ofReal (trkV1_chi φ m N b M0 T E (Z ω) t) *
        trkV1_Lh N (Z ω t) h x) ^ (2 : ℕ)) (sampleLaw n fIn W) := by
  have hchi := (trkV1_chi_aemeasurable (C0 := C0) (m := m) (κ := κ) (ν := ν)
    (L0 := L0) (N := N) (n := n) (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hData hZ
    (b := b) (M0 := M0) t ht).ennreal_ofReal
  have hslice := trkV1_Z_slice_aemeasurable (C0 := C0) (ν := ν) (L0 := L0) (N := N)
    (n := n) hT hN hL0 hIn hnlow hData hZ ht
  have hLh := (trkV1_Lh_measurable_const (n := n) N h x).comp_aemeasurable hslice
  exact (hchi.mul hLh).pow_const 2

/-- The squared shell integrand at `Z_i(t)` is a.e. measurable along any a.e. V1
solution. -/
lemma trkV1_shell_integrand_eval_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkV1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (h : ℝ) (i : Fin n) :
    AEMeasurable (fun ω : Config n × Noise n =>
      (ENNReal.ofReal (trkV1_chi φ m N b M0 T E (Z ω) t) *
        trkV1_Lh N (Z ω t) h (Z ω t i).1) ^ (2 : ℕ))
      (sampleLaw n fIn W) := by
  have hchi := (trkV1_chi_aemeasurable (C0 := C0) (m := m) (κ := κ) (ν := ν)
    (L0 := L0) (N := N) (n := n) (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hData hZ
    (b := b) (M0 := M0) t ht).ennreal_ofReal
  have hslice := trkV1_Z_slice_aemeasurable (C0 := C0) (ν := ν) (L0 := L0) (N := N)
    (n := n) hT hN hL0 hIn hnlow hData hZ ht
  have hLh := (trkV1_Lh_measurable_eval (n := n) N h i).comp_aemeasurable hslice
  exact (hchi.mul hLh).pow_const 2
open CoulombCutoff
open VPFPChaos.Tracking.Interface

/-- There exists a smooth radial probability density supported in the half-ball, in the
sense of the V1 interface. -/
theorem trkV1_exists_mollifier : ∃ φ : Pos → ℝ, trkV1_Mollifier φ := by
  obtain ⟨φ, hφ⟩ := VPFPChaos.Tracking.A3.trkA3_exists_mollifier
  exact ⟨φ, ⟨hφ.2.1, hφ.2.2.1, hφ.1, hφ.2.2.2.1, hφ.2.2.2.2⟩⟩

end VPFPChaos.Tracking.V1
