module

public import VPFPChaos.Tracking.X2.DCompMoment
public import VPFPChaos.Tracking.X2.DRowEstimate

/-!
# X2: exponential tail and raw moment bound for the maximal component size

Starting from the geometric tail `trkX2_maxCompSizeR_tail_le`, this file proves
the linear exponential tail `trkX2_maxCompSizeR_tail_exp_le` and converts it via
`trkX2_exp_tail_moment_le` into the raw moment bound
`trkX2_maxCompSizeR_moment_le`.  The `L^r` and `lpNorm` formulations are in
`DCompMomentBound.lean`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `ρ = 2 e C_leaf`, the geometric ratio in the initial-component tail. -/
noncomputable def trkX2_compTailRatio (C0 κ c : ℝ) : ℝ :=
  2 * Real.exp 1 * trkX2_edgeLeafConst C0 κ c

/-- `λ = -log ρ`, the decay rate in the initial-component tail. -/
noncomputable def trkX2_compTailRate (C0 κ c : ℝ) : ℝ :=
  -Real.log (trkX2_compTailRatio C0 κ c)

/-- The Gaussian velocity integral is strictly positive for `κ > 0`. -/
lemma trkX2_velInt_pos_gauss {κ : ℝ} (hκ : 0 < κ) : 0 < trkX2_velInt κ := by
  unfold trkX2_velInt
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) hκ
  have hfin : Module.finrank ℝ Pos = 3 := by simp
  rw [hfin] at h
  have h' : ∫ v : Pos, Real.exp (-(κ * ‖v‖ ^ 2)) = (Real.pi / κ) ^ (3 / 2 : ℝ) := by
    simpa [neg_mul] using h
  rw [h']
  positivity

/-- The component tail ratio is positive. -/
lemma trkX2_compTailRatio_pos {C0 κ c : ℝ} (hC0 : 0 < C0) (hκ : 0 < κ) (hc : 0 < c) :
    0 < trkX2_compTailRatio C0 κ c := by
  unfold trkX2_compTailRatio trkX2_edgeLeafConst
  have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos_gauss hκ
  positivity

/-- The component tail rate is positive when the ratio is at most `1/2`. -/
lemma trkX2_compTailRate_pos {C0 κ c : ℝ} (hC0 : 0 < C0) (hκ : 0 < κ) (hc : 0 < c)
    (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    0 < trkX2_compTailRate C0 κ c := by
  unfold trkX2_compTailRate
  have hρpos := trkX2_compTailRatio_pos hC0 hκ hc
  have hlog : Real.log (trkX2_compTailRatio C0 κ c) < 0 :=
    Real.log_neg hρpos (by linarith)
  linarith

/-- There is a threshold `c₀ > 0` below which the component tail ratio is at most `1/2`. -/
lemma trkX2_exists_compTailRatio_le_half {C0 κ : ℝ} (hC0 : 0 < C0) (hκ : 0 < κ) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c0 →
      trkX2_compTailRatio C0 κ c ≤ 1 / 2 := by
  set A : ℝ := C0 * trkX2_velInt κ * (4 * Real.pi / 3) with hA
  have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos_gauss hκ
  have hApos : 0 < A := by
    rw [hA]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  set B : ℝ := 2 * Real.exp 1 * A with hB
  have hBpos : 0 < B := by
    rw [hB]
    positivity
  refine ⟨min 1 (1 / (2 * B)), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro c hc hcle
  have hc1 : c ≤ 1 := le_trans hcle (min_le_left _ _)
  have hc2 : c ≤ 1 / (2 * B) := le_trans hcle (min_le_right _ _)
  have hc0 : 0 ≤ c := hc.le
  have hratio : trkX2_compTailRatio C0 κ c = B * c ^ 3 := by
    unfold trkX2_compTailRatio trkX2_edgeLeafConst
    rw [hB, hA]
    ring
  rw [hratio]
  have hc3 : c ^ 3 ≤ c := by
    have hc2le : c ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hc0 hc1 2
      simpa using this
    calc c ^ 3 = c * c ^ 2 := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hc2le hc0
      _ = c := by ring
  have hBc : B * c ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hc2 hBpos.le
  have hBeq : B * (1 / (2 * B)) = 1 / 2 := by
    field_simp [hBpos.ne']
  calc B * c ^ 3 ≤ B * c := mul_le_mul_of_nonneg_left hc3 hBpos.le
    _ ≤ B * (1 / (2 * B)) := hBc
    _ = 1 / 2 := hBeq

/-- Since `trkX2_maxCompSizeR` is integer-valued, the event `u <= maxCompSize` agrees
with the integer event `ceil u <= maxCompSize`. -/
lemma trkX2_ceil_le_maxCompSizeR_iff {N : ℕ} (hN : 0 < N) (R : ℝ)
    (X : Fin N → Pos) (u : ℝ) :
    u ≤ trkX2_maxCompSizeR R X ↔ (Nat.ceil u : ℝ) ≤ trkX2_maxCompSizeR R X := by
  obtain ⟨i0, hmax⟩ := trkX2_exists_max_component_card hN R X
  rw [hmax]
  constructor
  · intro h
    exact_mod_cast (Nat.ceil_le.mpr h)
  · intro h
    have h' : Nat.ceil u ≤ (trkX2_component R X i0).card := by exact_mod_cast h
    exact le_trans (Nat.le_ceil u) (by exact_mod_cast h')

/-- **Linear exponential tail for the maximal component size.** -/
theorem trkX2_maxCompSizeR_tail_exp_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c)
    (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∀ u : ℝ, 2 ≤ u →
      (sampleLaw N fIn W)
          {ω : Config N × Noise N |
            u ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
        ≤ ENNReal.ofReal
            ((N : ℝ) * (3 * max 1 (2 / trkX2_compTailRate C0 κ c)) *
              Real.exp (-((trkX2_compTailRate C0 κ c / 2) * (u - 2)))) := by
  classical
  intro u hu
  set ρ : ℝ := trkX2_compTailRatio C0 κ c with hρ
  set lam : ℝ := trkX2_compTailRate C0 κ c with hlam
  have hρpos : 0 < ρ := trkX2_compTailRatio_pos hC0 hκ hc
  have hlamdef : lam = -Real.log ρ := rfl
  have hj2 : 2 ≤ Nat.ceil u := by
    have h : (2 : ℝ) ≤ (Nat.ceil u : ℝ) := le_trans hu (Nat.le_ceil u)
    exact_mod_cast h
  have htail := trkX2_maxCompSizeR_tail_le (fIn := fIn) (C0 := C0) (m := m) (κ := κ)
    (c := c) (W := W) hW hmass hfm hnn hC0 hm hκ hbound hN hj2 hc
  have hNpos : 0 < N := by omega
  have hset : {ω : Config N × Noise N |
        u ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
      = {ω : Config N × Noise N |
        (Nat.ceil u : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)} := by
    ext ω
    exact trkX2_ceil_le_maxCompSizeR_iff hNpos (trkX2_R c N) (trkX2_initX ω) u
  have hreal := trkX2_comp_real_tail_bound (N := N) (j := Nat.ceil u) (u := u)
    (ρ := ρ) (lam := lam) hNpos hρpos hρle hlamdef hu rfl
  calc (sampleLaw N fIn W)
        {ω : Config N × Noise N |
          u ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
      = (sampleLaw N fIn W)
          {ω : Config N × Noise N |
            (Nat.ceil u : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)} := by
        rw [hset]
    _ ≤ ENNReal.ofReal ((N : ℝ) * (Nat.ceil u : ℝ) * ρ ^ (Nat.ceil u - 1)) := by
        simpa [hρ, trkX2_compTailRatio] using htail
    _ ≤ ENNReal.ofReal
          ((N : ℝ) * (3 * max 1 (2 / lam)) *
            Real.exp (-((lam / 2) * (u - 2)))) := ENNReal.ofReal_le_ofReal hreal

/-- **Moment bound for the maximal component size** from its exponential tail. -/
theorem trkX2_maxCompSizeR_moment_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 1 ≤ r)
    (hc : 0 < c) (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∫⁻ ω : Config N × Noise N,
        ENNReal.ofReal ((trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)) ^ r)
        ∂(sampleLaw N fIn W)
      ≤ ENNReal.ofReal
          ((2 + Real.log ((N : ℝ) * (3 * max 1 (2 / trkX2_compTailRate C0 κ c)))
              / (trkX2_compTailRate C0 κ c / 2)) ^ r
            + (2 : ℝ) ^ (r - 1) *
                (r * ((1 / (trkX2_compTailRate C0 κ c / 2)) ^ r * Real.Gamma r)
                  + r * ((2 + Real.log ((N : ℝ) *
                        (3 * max 1 (2 / trkX2_compTailRate C0 κ c)))
                      / (trkX2_compTailRate C0 κ c / 2)) ^ (r - 1))
                    * (1 / (trkX2_compTailRate C0 κ c / 2)))) := by
  classical
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hnoiseProb : IsProbabilityMeasure (Measure.pi fun _ : Fin N => W) := inferInstance
  haveI hsampleProb : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hNposNat : 0 < N := by omega
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set lam : ℝ := trkX2_compTailRate C0 κ c with hlam
  have hlampos : 0 < lam := trkX2_compTailRate_pos hC0 hκ hc hρle
  have hratepos : 0 < lam / 2 := by linarith
  set A : ℝ := 3 * max 1 (2 / lam) with hA
  have hA1 : 1 ≤ A := by
    rw [hA]
    have hmax1 : (1 : ℝ) ≤ max 1 (2 / lam) := le_max_left _ _
    nlinarith
  set M : ℝ := (N : ℝ) * A with hM
  have hM1 : 1 ≤ M := by
    rw [hM]
    nlinarith
  have htail : ∀ u : ℝ, 2 ≤ u →
      (sampleLaw N fIn W)
          {ω : Config N × Noise N |
            u ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
        ≤ ENNReal.ofReal (M * Real.exp (-((lam / 2) * (u - 2)))) := by
    intro u hu
    have h := trkX2_maxCompSizeR_tail_exp_le (fIn := fIn) (C0 := C0) (m := m) (κ := κ)
      (c := c) (W := W) hW hmass hfm hnn hC0 hm hκ hbound hN hc hρle u hu
    refine h.trans (le_of_eq ?_)
    rw [hM, hA]
  have hXmeas : AEMeasurable
      (fun ω : Config N × Noise N =>
        trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)) (sampleLaw N fIn W) :=
    ((trkX2_measurable_maxCompSizeR (by omega : 1 ≤ N) c).comp
      trkX2_measurable_initX).aemeasurable
  have hXnn : ∀ ω : Config N × Noise N,
      0 ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω) := fun ω =>
    trkX2_maxCompSizeR_nonneg (by omega : 1 ≤ N) (trkX2_R c N) _
  have hres := trkX2_exp_tail_moment_le (P := sampleLaw N fIn W)
    hXmeas hXnn hr (by norm_num : (0 : ℝ) ≤ 2) hratepos hM1 htail
  simpa [lam, hM, hA] using hres


end VPFPChaos.Tracking.X2
