module

public import VPFPChaos.Tracking.Core.Kolm.FlowBase

/-!
# Continuity of the fixed-noise flow map in the initial time (L4)

For fixed noise `w` and endpoint `t`, the map `s ↦ Φ^w_{s,t} z` is continuous on `[0,t]`.
The proof uses the cocycle property, the Lipschitz bound in the initial phase, and the uniform
small-step bound `trkCK_refFlow_small`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- The noise path `r ↦ w(r)` is continuous. -/
lemma trkCK_noise_cont (w : C(ℝ≥0, Pos)) : Continuous (fun r : ℝ => noiseAt w r) := by
  unfold noiseAt
  exact w.continuous.comp continuous_real_toNNReal

/-- The velocity noise shift has norm `√(2ν) ‖w(b) - w(a)‖`. -/
lemma trkCK_noise_norm (ν : ℝ) (_hν0 : 0 ≤ ν) (w : C(ℝ≥0, Pos)) (a b : ℝ) :
    ‖trkS2_noise ν w a b‖ = Real.sqrt (2 * ν) * ‖noiseAt w b - noiseAt w a‖ := by
  unfold trkS2_noise
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The endpoint distance from the initial phase: `‖Φ_{a,b} z - z‖` is bounded by the solution
distance plus the velocity noise shift. -/
lemma trkCK_flowMap_dist_le {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (w : C(ℝ≥0, Pos))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc a T) (z : Phase) :
    ‖trkS2_flowMap hField hT.le hν0 w a b z - z‖ ≤
      ‖trkS2_refFlow hField hT.le hν0 w a z b - z‖ + ‖trkS2_noise ν w a b‖ := by
  rw [trkP3_flowMap_eq_refFlow hField hT.le hν0 ha hb z w]
  set x := trkS2_refFlow hField hT.le hν0 w a z b
  have e : ((x.1, x.2 + trkS2_noise ν w a b) : Phase) - z =
      (x - z) + ((0 : Pos), trkS2_noise ν w a b) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_sub, Prod.snd_add, add_sub_assoc]
      abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h0 : ‖((0 : Pos), trkS2_noise ν w a b)‖ = ‖trkS2_noise ν w a b‖ := by
    simp [Prod.norm_def]
  rw [h0]

/-- Pairwise bound: for `0 ≤ a ≤ b ≤ t ≤ T`, the endpoints at time `t` from `a` and `b` differ by at
most `Λ (K (b - a) e^{L(b-a)} + √(2ν) ‖w(b) - w(a)‖)`. -/
lemma trkCK_flowMap_pair {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2)) (w : C(ℝ≥0, Pos))
    {t : ℝ} (htT : t ≤ T) (z : Phase) (K : ℝ)
    (hK : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      ‖trkS2_refFlow hField hT.le hν0 w a z b - z‖ ≤ K * (b - a) * Real.exp (max 1 C₀ * (b - a)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    ‖trkS2_flowMap hField hT.le hν0 w a t z - trkS2_flowMap hField hT.le hν0 w b t z‖ ≤
      Real.exp (max 1 C₀ * T) *
        (K * (b - a) * Real.exp (max 1 C₀ * (b - a)) +
          Real.sqrt (2 * ν) * ‖noiseAt w b - noiseAt w a‖) := by
  have hbT : b ≤ T := hbt.trans htT
  have hamem : a ∈ Icc (0 : ℝ) T := ⟨ha, (hab.trans hbT)⟩
  have hbmem : b ∈ Icc (0 : ℝ) T := ⟨ha.trans hab, hbT⟩
  have hbmem' : b ∈ Icc a T := ⟨hab, hbT⟩
  have htmem : t ∈ Icc b T := ⟨hbt, htT⟩
  have hcomp := trkCK_flowMap_comp hT hν0 hν1 hField hEm (0 : Measure C(ℝ≥0, Pos)) w ha hab hbt htT z
  rw [hcomp]
  have hlip := trkCK_flowMap_lip hField hT hν0 hν1 w hbmem htmem
    (trkS2_flowMap hField hT.le hν0 w a b z) z
  have hdist := trkCK_flowMap_dist_le hField hT hν0 w hamem hbmem' z
  have hsmall := hK a b ha hab hbT
  rw [trkCK_noise_norm ν hν0 w a b] at hdist
  have hΛ : 0 ≤ Real.exp (max 1 C₀ * T) := (Real.exp_pos _).le
  calc _ ≤ Real.exp (max 1 C₀ * T) * ‖trkS2_flowMap hField hT.le hν0 w a b z - z‖ := hlip
    _ ≤ Real.exp (max 1 C₀ * T) *
        (K * (b - a) * Real.exp (max 1 C₀ * (b - a)) +
          Real.sqrt (2 * ν) * ‖noiseAt w b - noiseAt w a‖) := by
      apply mul_le_mul_of_nonneg_left _ hΛ
      linarith


/-- **L4.** For fixed noise `w` and endpoint `t ∈ [0,T]`, the map `s ↦ Φ^w_{s,t} z` is continuous on
`[0,t]`. -/
theorem trkCK_flowMap_continuousOn_s {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (w : C(ℝ≥0, Pos)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : Phase) :
    ContinuousOn (fun s : ℝ => trkS2_flowMap hField hT.le hν0 w s t z) (Icc 0 t) := by
  obtain ⟨K, -, hK⟩ := trkCK_refFlow_small hField hT hν0 w z
  intro s0 hs0
  have hnoise : Continuous (fun s : ℝ => ‖noiseAt w s - noiseAt w s0‖) :=
    ((trkCK_noise_cont w).sub continuous_const).norm
  set g : ℝ → ℝ := fun s => Real.exp (max 1 C₀ * T) *
      (K * |s - s0| * Real.exp (max 1 C₀ * |s - s0|) +
        Real.sqrt (2 * ν) * ‖noiseAt w s - noiseAt w s0‖) with hg
  have hg_cont : Continuous g := by
    have h1 : Continuous fun s : ℝ => |s - s0| := (continuous_id.sub continuous_const).abs
    have h2 : Continuous fun s : ℝ => Real.exp (max 1 C₀ * |s - s0|) :=
      Real.continuous_exp.comp (continuous_const.mul h1)
    have h3 : Continuous fun s : ℝ => K * |s - s0| * Real.exp (max 1 C₀ * |s - s0|) :=
      (continuous_const.mul h1).mul h2
    exact continuous_const.mul (h3.add (continuous_const.mul hnoise))
  have hg0 : g s0 = 0 := by simp [hg]
  have hbound : ∀ s ∈ Icc (0 : ℝ) t,
      ‖trkS2_flowMap hField hT.le hν0 w s t z - trkS2_flowMap hField hT.le hν0 w s0 t z‖ ≤ g s := by
    intro s hs
    rcases le_total s0 s with h | h
    · have hp := trkCK_flowMap_pair hField hT hν0 hν1 hEm w ht.2 z K hK hs0.1 h hs.2
      rw [norm_sub_rev]
      have habs : |s - s0| = s - s0 := abs_of_nonneg (sub_nonneg.mpr h)
      simp only [hg, habs]
      exact hp
    · have hp := trkCK_flowMap_pair hField hT hν0 hν1 hEm w ht.2 z K hK hs.1 h hs0.2
      have habs : |s - s0| = s0 - s := by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr h)
      simp only [hg, habs]
      rw [norm_sub_rev (noiseAt w s)]
      exact hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun s _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall hbound) ?_
  have hlim : Tendsto g (𝓝 s0) (𝓝 (g s0)) := hg_cont.tendsto s0
  rw [hg0] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

end VPFPChaos.Tracking.Core
