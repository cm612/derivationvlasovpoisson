module

public import ChaosF.Level1.Proofs.BoundaryVolumeHelpers
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-! Proof of `boundary_volume_bound` (Part F, Level 1, 1.6c). Frozen statement: `ChaosF/Level1/LocalAction.lean`. -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ChaosF.Proofs

lemma cyl_of_exists {x w : Pos} (hw : w ≠ 0) {s z : ℝ} (_hs : 0 ≤ s) (h : ‖x + s • w‖ ≤ z) :
    ‖x - inner ℝ x (‖w‖⁻¹ • w) • (‖w‖⁻¹ • w)‖ ≤ z := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  set e : Pos := ‖w‖⁻¹ • w with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hsw : s • w = (s * ‖w‖) • e := by
    rw [he_def, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  have hy : ‖x + (s * ‖w‖) • e‖ ≤ z := by rw [← hsw]; exact h
  have hinner : inner ℝ (x + (s * ‖w‖) • e) e = inner ℝ x e + s * ‖w‖ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hyeq : x - inner ℝ x e • e = (x + (s * ‖w‖) • e) - inner ℝ (x + (s * ‖w‖) • e) e • e := by
    rw [hinner]; module
  rw [hyeq]
  exact (proj_norm_le _ e he).trans hy

/-- Fibre bound: for a unit direction `e`, the cylinder piece of the fibre has volume at most
`8 v min(v², z²)`. -/
lemma fiber_bound {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) {e : Pos} (he : ‖e‖ = 1) :
    volume {x : Pos | ‖x‖ ≤ v ∧ |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z} ≤
      ENNReal.ofReal (8 * v * min (v ^ 2) (z ^ 2)) := by
  rcases le_total (v ^ 2) (z ^ 2) with h | h
  · rw [min_eq_left h]
    calc volume {x : Pos | ‖x‖ ≤ v ∧ |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z}
        ≤ volume {x : Pos | ‖x‖ ≤ v} := measure_mono (fun x hx => hx.1)
      _ ≤ ENNReal.ofReal (8 * v ^ 3) := vol_ball_le hv
      _ = ENNReal.ofReal (8 * v * v ^ 2) := by ring_nf
  · rw [min_eq_right h]
    calc volume {x : Pos | ‖x‖ ≤ v ∧ |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z}
        ≤ volume {x : Pos | |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z} :=
          measure_mono (fun x hx => ⟨hx.2.1, hx.2.2⟩)
      _ ≤ ENNReal.ofReal (8 * v * z ^ 2) := vol_cyl he hv hz

theorem boundary_volume_bound_proof : ∃ C : ℝ, 0 < C ∧ ∀ v W z : ℝ, 0 ≤ v → 0 ≤ W → 0 ≤ z →
    volume {p : Pos × Pos | ‖p.1‖ ≤ v ∧ W ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * W ∧ ∃ s : ℝ, 0 ≤ s ∧ ‖p.1 + s • p.2‖ ≤ z} ≤
      ENNReal.ofReal (C * v * W ^ 3 * min (v ^ 2) (z ^ 2)) := by
  set K : ENNReal := volume (ball (0 : Pos) 1) with hK
  have hKtop : K ≠ ⊤ := measure_ball_lt_top.ne
  set κ : ℝ := K.toReal with hκ
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  refine ⟨64 * κ + 1, by positivity, fun v W z hv hW hz => ?_⟩
  set T : Set (Pos × Pos) := {p | ‖p.1‖ ≤ v ∧ W ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * W ∧
    |inner ℝ p.1 (‖p.2‖⁻¹ • p.2)| ≤ v ∧
      ‖p.1 - inner ℝ p.1 (‖p.2‖⁻¹ • p.2) • (‖p.2‖⁻¹ • p.2)‖ ≤ z} with hT
  have hTm : MeasurableSet T := by
    have m1 : Measurable (fun p : Pos × Pos => ‖p.2‖) := measurable_snd.norm
    have m2 : Measurable (fun p : Pos × Pos => ‖p.1‖) := measurable_fst.norm
    have me : Measurable (fun p : Pos × Pos => ‖p.2‖⁻¹ • p.2) := (m1.inv).smul measurable_snd
    have mc : Measurable (fun p : Pos × Pos => inner ℝ p.1 (‖p.2‖⁻¹ • p.2)) :=
      Measurable.inner measurable_fst me
    have mv : Measurable (fun p : Pos × Pos =>
        p.1 - inner ℝ p.1 (‖p.2‖⁻¹ • p.2) • (‖p.2‖⁻¹ • p.2)) :=
      measurable_fst.sub (mc.smul me)
    simp only [hT, Set.setOf_and]
    exact (measurableSet_le m2 measurable_const).inter ((measurableSet_le measurable_const m1).inter
      ((measurableSet_le m1 measurable_const).inter ((measurableSet_le
        (continuous_abs.measurable.comp mc) measurable_const).inter
        (measurableSet_le mv.norm measurable_const))))
  have hN : (volume : Measure (Pos × Pos)) (univ ×ˢ ({0} : Set Pos)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hS : {p : Pos × Pos | ‖p.1‖ ≤ v ∧ W ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * W ∧
      ∃ s : ℝ, 0 ≤ s ∧ ‖p.1 + s • p.2‖ ≤ z} ⊆ T ∪ (univ ×ˢ ({0} : Set Pos)) := by
    rintro p ⟨h1, h2, h3, s, hs, hsn⟩
    by_cases hp : p.2 = 0
    · exact Or.inr ⟨mem_univ _, mem_singleton_iff.2 hp⟩
    · left
      have he : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
      refine ⟨h1, h2, h3, ?_, cyl_of_exists hp hs hsn⟩
      have hc := abs_real_inner_le_norm p.1 (‖p.2‖⁻¹ • p.2)
      rw [he, mul_one] at hc
      exact hc.trans h1
  have hshellm : MeasurableSet {w : Pos | W ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * W} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  set shell : Set Pos := {w : Pos | W ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * W} with hshell
  set g : ENNReal := ENNReal.ofReal (8 * v * min (v ^ 2) (z ^ 2)) with hg
  have hfib : ∀ᵐ w ∂(volume : Measure Pos),
      volume ((fun x => (x, w)) ⁻¹' T) ≤ shell.indicator (fun _ => g) w := by
    have hne : ∀ᵐ w ∂(volume : Measure Pos), w ∉ ({0} : Set Pos) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Pos))
    filter_upwards [hne] with w hw
    have hw0 : w ≠ 0 := by simpa using hw
    by_cases hsh : w ∈ shell
    · rw [indicator_of_mem hsh]
      have he : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      have hsub : (fun x => (x, w)) ⁻¹' T ⊆
          {x : Pos | ‖x‖ ≤ v ∧ |inner ℝ x (‖w‖⁻¹ • w)| ≤ v ∧
            ‖x - inner ℝ x (‖w‖⁻¹ • w) • (‖w‖⁻¹ • w)‖ ≤ z} :=
        fun x hx => ⟨hx.1, hx.2.2.2.1, hx.2.2.2.2⟩
      exact (measure_mono hsub).trans (fiber_bound hv hz he)
    · rw [indicator_of_notMem hsh]
      have hempty : (fun x => (x, w)) ⁻¹' T = ∅ := by
        ext x
        simp only [mem_preimage, hT, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, h2, h3, _⟩
        exact hsh ⟨h2, h3⟩
      rw [hempty, measure_empty]
  have hshell_vol : volume shell ≤ ENNReal.ofReal ((2 * W) ^ 3 * κ) := by
    calc volume shell ≤ volume (closedBall (0 : Pos) (2 * W)) :=
          measure_mono (fun w hw => mem_closedBall_zero_iff.2 hw.2)
      _ = ENNReal.ofReal ((2 * W) ^ 3) * K := by
          rw [Measure.addHaar_closedBall volume (0 : Pos) (by positivity : (0 : ℝ) ≤ 2 * W),
            finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal ((2 * W) ^ 3 * κ) := by
          rw [ENNReal.ofReal_mul (by positivity), hκ, ENNReal.ofReal_toReal hKtop]
  have hTbound : volume T ≤ ENNReal.ofReal ((64 * κ + 1) * v * W ^ 3 * min (v ^ 2) (z ^ 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
    calc ∫⁻ w, volume ((fun x => (x, w)) ⁻¹' T) ∂(volume : Measure Pos)
        ≤ ∫⁻ w, shell.indicator (fun _ => g) w ∂(volume : Measure Pos) := lintegral_mono_ae hfib
      _ = g * volume shell := lintegral_indicator_const hshellm g
      _ ≤ g * ENNReal.ofReal ((2 * W) ^ 3 * κ) := mul_le_mul_right hshell_vol g
      _ = ENNReal.ofReal (8 * v * min (v ^ 2) (z ^ 2) * ((2 * W) ^ 3 * κ)) := by
          rw [hg, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((64 * κ + 1) * v * W ^ 3 * min (v ^ 2) (z ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have hm : 0 ≤ v * W ^ 3 * min (v ^ 2) (z ^ 2) := by positivity
          nlinarith [hm]
  calc volume {p : Pos × Pos | ‖p.1‖ ≤ v ∧ W ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * W ∧
        ∃ s : ℝ, 0 ≤ s ∧ ‖p.1 + s • p.2‖ ≤ z}
      ≤ volume (T ∪ (univ ×ˢ ({0} : Set Pos))) := measure_mono hS
    _ ≤ volume T + volume (univ ×ˢ ({0} : Set Pos)) := measure_union_le _ _
    _ = volume T := by rw [hN, add_zero]
    _ ≤ ENNReal.ofReal ((64 * κ + 1) * v * W ^ 3 * min (v ^ 2) (z ^ 2)) := hTbound

end ChaosF.Proofs
