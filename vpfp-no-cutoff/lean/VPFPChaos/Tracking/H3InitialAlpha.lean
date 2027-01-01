module

public import VPFPChaos.Tracking.H3.H3InitialZeroMain
public import VPFPChaos.Tracking.H3.H3InitialZeroMeasure
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import VPFPChaos.Tracking.H3.H3InitialZero
public import VPFPChaos.Tracking.H3.ANorm
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Block H3: the initial bound at `α = ± a²` from a bounded backward test

The `α = 0` initial bound of `H3InitialZeroMain` extends to `α = ± a²` once the
backward test at time `0` is bounded relative to its reference mean `m_t`: on the
surviving event the exponential factor in `trkH3_weight` is at most
`exp (|α| N M)` in absolute value.  Comparing the weighted marginals with the
`α = 0` marginal then gives the same `C^k` growth with one extra factor
`exp (K N a³)`.  The remaining obligation is exactly the uniform backward bound
on `u (0, ·) - m_t`, which is not a consequence of `trkH3_Backward` alone
(backward uniqueness without growth is false).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

/-- Pointwise comparison of the H3 weight at time `0` for `α` and `α = 0`,
assuming the backward test minus its mean is bounded by `B`. -/
lemma trkH3_weight_zero_alpha_le (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z : Phase, |u 0 z - mfun t| ≤ B)
    (hnN : (n : ℝ) ≤ (N : ℝ)) (ω : Config n × Noise n) :
    Interface.trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t 0 ω ≤
      Real.exp (|α| * (N : ℝ) * B) *
        Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω := by
  by_cases hτ : (0 : ℝ) < Interface.trkH3_tau φ m N b M0 T E (Z ω)
  · have hχ : Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 = 1 := by
      unfold Interface.trkH3_chi
      simp [hτ]
    have hint0 : (∫ r in (0 : ℝ)..0, ∑ j : Fin n,
        inner ℝ (Interface.trkH3_c φ (Interface.trkH3_a N) N E (Z ω) r j)
          (Gfun r (Z ω r j))) = 0 := by simp
    have hwα : Interface.trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t 0 ω =
        Real.exp (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
          (u 0 (Z ω 0 j) - mfun t) else 0) := by
      unfold Interface.trkH3_weight
      rw [hχ]
      simp
    have hw0 : Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω = 1 := by
      unfold Interface.trkH3_weight
      rw [hχ]
      simp
    rw [hwα, hw0, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have hsum_bound : |∑ j : Fin n, if k ≤ (j : ℕ) then
        (u 0 (Z ω 0 j) - mfun t) else 0| ≤ (N : ℝ) * B := by
      have h1 := Finset.abs_sum_le_sum_abs (s := Finset.univ)
        (f := fun j : Fin n => if k ≤ (j : ℕ) then
          (u 0 (Z ω 0 j) - mfun t) else 0)
      have h2 : ∑ j : Fin n, |if k ≤ (j : ℕ) then
          (u 0 (Z ω 0 j) - mfun t) else 0| ≤ ∑ _j : Fin n, B := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : k ≤ (j : ℕ)
        · simpa [hj] using hbound (Z ω 0 j)
        · simp [hj, hB]
      have h3 : ∑ _j : Fin n, B = (n : ℝ) * B := by
        simp
      have h4 : (n : ℝ) * B ≤ (N : ℝ) * B :=
        mul_le_mul_of_nonneg_right hnN hB
      exact (h1.trans h2).trans (h3 ▸ h4)
    calc α * (∑ j : Fin n, if k ≤ (j : ℕ) then
          (u 0 (Z ω 0 j) - mfun t) else 0)
        ≤ |α * (∑ j : Fin n, if k ≤ (j : ℕ) then
            (u 0 (Z ω 0 j) - mfun t) else 0)| := le_abs_self _
      _ = |α| * |(∑ j : Fin n, if k ≤ (j : ℕ) then
            (u 0 (Z ω 0 j) - mfun t) else 0)| := abs_mul _ _
      _ ≤ |α| * ((N : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg α)
      _ = |α| * (N : ℝ) * B := by ring
  · have hχ : Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 = 0 := by
      unfold Interface.trkH3_chi
      simp [hτ]
    have hwα : Interface.trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t 0 ω = 0 := by
      unfold Interface.trkH3_weight
      rw [hχ]
      simp
    have hw0 : Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω = 0 := by
      unfold Interface.trkH3_weight
      rw [hχ]
      simp
    rw [hwα, hw0, mul_zero]

/-- Almost every solution of the stopped subsystem starts from its initial configuration. -/
lemma trkH3_ae_Z_zero_eq_init
    {T C0 m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (N : ℕ) (hD : Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), Z ω 0 = ω.1 := by
  have hnoise := trkH3_init0_ae_noise_zero (N := n) hD.wiener fIn hD.mass
  filter_upwards [hZ, hnoise] with ω hsol hno
  funext i
  apply Prod.ext
  · have hp := hsol.position 0 ⟨le_rfl, hT.le⟩ i
    simpa using hp
  · have hv := hsol.velocity 0 ⟨le_rfl, hT.le⟩ i
    have hni : noiseAt (ω.2 i) 0 = 0 := by
      unfold noiseAt
      simp [hno i]
    simpa [hni] using hv

/-- Comparison of the weighted marginals `h_k(0)` at `α` and at `α = 0` under a
uniform bound on the backward test minus its mean. -/
lemma trkH3_hk_zero_alpha_le
    (T C0 m κ ν : ℝ) (hT : 0 < T)
    (φ : Pos → ℝ) (b M0 : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hD : Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (hnhi : (n : ℝ) ≤ (N : ℝ))
    (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) (t : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z : Phase, |u 0 z - mfun t| ≤ B) :
    Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 ≤
      ENNReal.ofReal (Real.exp (|α| * (N : ℝ) * B)) •
        Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 := by
  classical
  let μs : Measure (Config n × Noise n) := sampleLaw n fIn W
  let wtα : Config n × Noise n → ℝ := fun ω =>
    Interface.trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t 0 ω
  let wt0 : Config n × Noise n → ℝ := fun ω =>
    Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω
  let μwα : Measure (Config n × Noise n) := μs.withDensity (fun ω => ENNReal.ofReal (wtα ω))
  let μw0 : Measure (Config n × Noise n) := μs.withDensity (fun ω => ENNReal.ofReal (wt0 ω))
  let fK : Config n × Noise n → Fin k → Phase := fun ω i => Z ω 0 (Fin.castLE hk i)
  let gK : Config n × Noise n → Fin k → Phase := fun ω i => ω.1 (Fin.castLE hk i)
  let r : ℝ := Real.exp (|α| * (N : ℝ) * B)
  let rE : ℝ≥0∞ := ENNReal.ofReal r
  have hrpos : 0 < r := Real.exp_pos _
  have hrE_ne0 : rE ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hrpos
  have hrE_ne_top : rE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwt_le : ∀ ω, wtα ω ≤ r * wt0 ω := fun ω =>
    trkH3_weight_zero_alpha_le φ m N b M0 T E k hk α u Gfun mfun Z t hB hbound hnhi ω
  have hμwα_le : μwα ≤ rE • μw0 := by
    have hle : (fun ω => ENNReal.ofReal (wtα ω)) ≤ᵐ[μs]
        (fun ω => rE • ENNReal.ofReal (wt0 ω)) := by
      refine Filter.Eventually.of_forall fun ω => ?_
      have h1 : ENNReal.ofReal (wtα ω) ≤ ENNReal.ofReal (r * wt0 ω) :=
        ENNReal.ofReal_le_ofReal (hwt_le ω)
      have h2 : ENNReal.ofReal (r * wt0 ω) =
          rE * ENNReal.ofReal (wt0 ω) := by
        rw [ENNReal.ofReal_mul hrpos.le]
      simpa [rE, Pi.smul_apply, smul_eq_mul] using h1.trans_eq h2
    have hmono := MeasureTheory.withDensity_mono (μ := μs) hle
    have hsmul : μs.withDensity (fun ω => rE • ENNReal.ofReal (wt0 ω)) = rE • μw0 := by
      calc μs.withDensity (fun ω => rE • ENNReal.ofReal (wt0 ω))
          = rE • μs.withDensity (fun ω => ENNReal.ofReal (wt0 ω)) :=
            MeasureTheory.withDensity_smul' rE _ hrE_ne_top
        _ = rE • μw0 := rfl
    exact hmono.trans_eq hsmul |> fun hh => by simpa [μwα] using hh
  have hμw0_le : μw0 ≤ μs := by
    have hle : (fun ω => ENNReal.ofReal (wt0 ω)) ≤ᵐ[μs] (fun _ => (1 : ℝ≥0∞)) := by
      refine Filter.Eventually.of_forall fun ω => ?_
      have h1 : ENNReal.ofReal (wt0 ω) ≤ ENNReal.ofReal (1 : ℝ) :=
        ENNReal.ofReal_le_ofReal (trkH3_init0_weight_bounds φ m N b M0 T E k hk
          u Gfun mfun Z t ω).2
      simpa using h1
    have hmono := MeasureTheory.withDensity_mono (μ := μs) hle
    simpa [μw0, MeasureTheory.withDensity_one] using hmono
  have hfg_s : fK =ᵐ[μs] gK := by
    have hZ0 := trkH3_ae_Z_zero_eq_init (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν)
      (fIn := fIn) (W := W) (E := E) (γ := γ) hT N hD n Z hZ
    filter_upwards [hZ0] with ω hω
    funext i
    exact congrFun hω (Fin.castLE hk i)
  have hfg0 : fK =ᵐ[μw0] gK := by
    refine Filter.Eventually.filter_mono (ae_mono hμw0_le) ?_
    exact hfg_s
  have hfgα : fK =ᵐ[μwα] gK := by
    have hsmul_mono : rE • μw0 ≤ rE • μs := by
      refine Measure.le_iff'.2 fun s => ?_
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.le_iff'.1 hμw0_le s) bot_le
    have hαs : μwα ≤ rE • μs := hμwα_le.trans hsmul_mono
    have hfg_rs : fK =ᵐ[rE • μs] gK :=
      (Measure.ae_ennreal_smul_measure_iff hrE_ne0).2 hfg_s
    exact Filter.Eventually.filter_mono (ae_mono hαs) hfg_rs
  have hgK_meas : Measurable gK := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply (Fin.castLE hk i)).comp measurable_fst
  have hνα : Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 =
      μwα.map gK := by
    unfold Interface.trkH3_hk
    rw [Measure.map_congr hfgα]
  have hν0 : Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 =
      μw0.map gK := by
    unfold Interface.trkH3_hk
    rw [Measure.map_congr hfg0]
  rw [hνα, hν0]
  have hmap := Measure.map_mono hμwα_le hgK_meas
  have hsmulmap : Measure.map gK (rE • μw0) = rE • Measure.map gK μw0 :=
    Measure.map_smul rE hgK_meas.aemeasurable
  simpa [hsmulmap] using hmap

end VPFPChaos.Tracking.H3
