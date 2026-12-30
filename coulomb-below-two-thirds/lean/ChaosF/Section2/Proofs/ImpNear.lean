module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ExtKernel
public import ChaosF.Section2.Proofs.ImpNorms
public import ChaosF.Section2.Proofs.ExtNorms

/-! # Part F, Section 2: the near kernel and its dyadic majorant (file ImpNear)

Helper prefix `in_`.  The near kernel `K^near = outForce(d) - outForce(r)` (with `d ≤ r`) vanishes for `‖x‖ ≤ d/4`
and for `‖x‖ ≥ r/2`, and is bounded by `2‖x‖⁻²` in between.  It is majorised by the dyadic sum
`2 Σ_j y_j⁻² ψ_j(x)` with `y_j = 2^j d/4` and `ψ_j` a continuous cut-off equal to `1` on `‖x‖ ≤ 2 y_j`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The dyadic radii `y_j = 2^j d / 4`. -/
noncomputable def in_y (d : ℝ) (j : ℕ) : ℝ := 2 ^ j * d / 4

/-- The continuous cut-off: `1` on `‖x‖ ≤ 2y`, `0` on `‖x‖ ≥ 4y`, linear in between. -/
noncomputable def in_psi (y : ℝ) (x : Pos) : ℝ := min 1 (max 0 ((4 * y - ‖x‖) / (2 * y)))

lemma in_psi_nonneg (y : ℝ) (x : Pos) : 0 ≤ in_psi y x :=
  le_min zero_le_one (le_max_left _ _)

lemma in_psi_le_one (y : ℝ) (x : Pos) : in_psi y x ≤ 1 := min_le_left _ _

lemma in_psi_one {y : ℝ} (hy : 0 < y) {x : Pos} (hx : ‖x‖ ≤ 2 * y) : in_psi y x = 1 := by
  have h1 : 1 ≤ (4 * y - ‖x‖) / (2 * y) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold in_psi
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

lemma in_psi_zero {y : ℝ} (hy : 0 < y) {x : Pos} (hx : 4 * y ≤ ‖x‖) : in_psi y x = 0 := by
  have h1 : (4 * y - ‖x‖) / (2 * y) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith
    · positivity
  unfold in_psi
  rw [max_eq_left h1, min_eq_right zero_le_one]

lemma in_psi_cont (y : ℝ) : Continuous (fun x : Pos => in_psi y x) := by
  unfold in_psi
  exact continuous_const.min (continuous_const.max ((continuous_const.sub continuous_norm).div_const _))

lemma in_psi_le_ind {y : ℝ} (hy : 0 < y) (x : Pos) :
    in_psi y x ≤ if ‖x‖ ≤ 4 * y then 1 else 0 := by
  by_cases hx : ‖x‖ ≤ 4 * y
  · rw [if_pos hx]
    exact in_psi_le_one y x
  · rw [if_neg hx, in_psi_zero hy (not_le.1 hx).le]

lemma in_y_pos {d : ℝ} (hd : 0 < d) (j : ℕ) : 0 < in_y d j := by
  unfold in_y
  positivity

lemma in_y_succ (d : ℝ) (j : ℕ) : in_y d (j + 1) = 2 * in_y d j := by
  unfold in_y
  ring

lemma in_y_zero (d : ℝ) : in_y d 0 = d / 4 := by
  unfold in_y
  ring

/-- **Dyadic majorant of the near kernel.** For `0 < d ≤ r`, `ε ≤ d/16`, `ε ≤ r/16` and `r/4 ≤ y_J`, the difference
`outForce(d) - outForce(r)` is pointwise at most `2 Σ_{j ≤ J} y_j⁻² ψ(y_j, x)`. -/
theorem in_kern_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d r : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (hdr : d ≤ r) (hεd : ε ≤ d / 16) (hεr : ε ≤ r / 16) (J : ℕ) (hJ : r / 4 ≤ in_y d J)
    (x : Pos) :
    ‖outForce χ ζ ε d x - outForce χ ζ ε r x‖ ≤
      2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) x := by
  have hr0 : 0 < r := lt_of_lt_of_le hd hdr
  have hnn : 0 ≤ ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (in_psi_nonneg _ _)
  by_cases h1 : ‖x‖ < d / 4
  · have z1 : outForce χ ζ ε d x = 0 := xt_out_zero hχ hd (le_of_lt (by linarith))
    have z2 : outForce χ ζ ε r x = 0 := xt_out_zero hχ hr0 (by linarith)
    rw [z1, z2, sub_zero, norm_zero]
    linarith
  by_cases h2 : r / 2 < ‖x‖
  · have e1 : outForce χ ζ ε d x = (‖x‖ ^ 3)⁻¹ • x := xt_out_eq hχ hζ hε hεd hd (by linarith)
    have e2 : outForce χ ζ ε r x = (‖x‖ ^ 3)⁻¹ • x := xt_out_eq hχ hζ hε hεr hr0 h2.le
    rw [e1, e2, sub_self, norm_zero]
    linarith
  push_neg at h1 h2
  have hbound : ‖outForce χ ζ ε d x - outForce χ ζ ε r x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    have a1 := (xt_out_le hχ hζ hε hd x).1
    have a2 := (xt_out_le hχ hζ hε hr0 x).1
    linarith
  have hex : ∃ j, ‖x‖ ≤ 2 * in_y d j := ⟨J, by
    have : r / 2 ≤ 2 * in_y d J := by linarith
    linarith [h2]⟩
  classical
  set j0 := Nat.find hex with hj0def
  have hj0 : ‖x‖ ≤ 2 * in_y d j0 := Nat.find_spec hex
  have hj0J : j0 ≤ J := Nat.find_min' hex (by
    have : r / 2 ≤ 2 * in_y d J := by linarith
    linarith [h2])
  have hy_le : in_y d j0 ≤ ‖x‖ := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · rw [h0, in_y_zero]
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, j0 = j + 1 := ⟨j0 - 1, by omega⟩
      have hnot : ¬ (‖x‖ ≤ 2 * in_y d j) := Nat.find_min hex (by omega)
      rw [hj, in_y_succ]
      linarith [not_le.1 hnot]
  have hsq : (‖x‖ ^ 2)⁻¹ ≤ (in_y d j0 ^ 2)⁻¹ := by
    apply inv_anti₀ (pow_pos (in_y_pos hd j0) 2)
    exact pow_le_pow_left₀ (in_y_pos hd j0).le hy_le 2
  have hpsi : in_psi (in_y d j0) x = 1 :=
    in_psi_one (in_y_pos hd j0) hj0
  have hsingle : (in_y d j0 ^ 2)⁻¹ * in_psi (in_y d j0) x ≤
      ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) x :=
    Finset.single_le_sum (f := fun j => (in_y d j ^ 2)⁻¹ * in_psi (in_y d j) x)
      (fun j _ => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (in_psi_nonneg _ _))
      (Finset.mem_range.2 (by omega))
  rw [hpsi, mul_one] at hsingle
  linarith

/-- The volume of `{x | ‖z - x‖ ≤ R}` in `Pos`. -/
lemma in_ball_vol (z : Pos) {R : ℝ} (hR : 0 ≤ R) :
    volume.real {x : Pos | ‖z - x‖ ≤ R} = R ^ 3 * RepulsiveChaos.ballVol := by
  have hset : {x : Pos | ‖z - x‖ ≤ R} = Metric.closedBall z R := by
    ext x
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  rw [hset, Measure.real, Measure.addHaar_closedBall volume z hR, RepulsiveChaos.finrank_pos]
  unfold RepulsiveChaos.ballVol
  rw [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- **Ball mass.** The mass of the set `{w : ‖z - w.1‖ ≤ 4y}` under the marks at time `t` is at most
`rhoBound · ballVol · (4y)³`; stated for the cut-off `in_psi`. -/
lemma in_ball {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Pos) {y : ℝ} (hy : 0 < y) :
    ∫ w : Phase, in_psi y (z - w.1) ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol := by
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hgB : ∀ v : Pos, ‖in_psi y v‖ ≤ 1 := fun v => by
    rw [Real.norm_of_nonneg (in_psi_nonneg _ _)]
    exact in_psi_le_one _ _
  rw [xt_marg hf ht z (in_psi_cont y).measurable hgB]
  have hind : ∀ x : Pos, CoulombCutoff.spatialDensity f t x * in_psi y (z - x) ≤
      RepulsiveChaos.rhoBound Cf cf * {x : Pos | ‖z - x‖ ≤ 4 * y}.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    have hρ := dns_spatial_le hf.toDensData ht x
    have hψ : in_psi y (z - x) ≤ {x : Pos | ‖z - x‖ ≤ 4 * y}.indicator (fun _ => (1 : ℝ)) x := by
      rw [Set.indicator_apply]
      have := in_psi_le_ind hy (z - x)
      simpa using this
    calc CoulombCutoff.spatialDensity f t x * in_psi y (z - x)
        ≤ RepulsiveChaos.rhoBound Cf cf * in_psi y (z - x) :=
          mul_le_mul_of_nonneg_right hρ (in_psi_nonneg _ _)
      _ ≤ RepulsiveChaos.rhoBound Cf cf * {x : Pos | ‖z - x‖ ≤ 4 * y}.indicator (fun _ => (1 : ℝ)) x :=
          mul_le_mul_of_nonneg_left hψ hrb
  have hSm : MeasurableSet {x : Pos | ‖z - x‖ ≤ 4 * y} :=
    measurableSet_le (measurable_const.sub measurable_id).norm measurable_const
  have hint : Integrable (fun x : Pos => RepulsiveChaos.rhoBound Cf cf *
      {x : Pos | ‖z - x‖ ≤ 4 * y}.indicator (fun _ => (1 : ℝ)) x) := by
    refine Integrable.const_mul ?_ _
    have hfin : volume {x : Pos | ‖z - x‖ ≤ 4 * y} < ⊤ := by
      have hset' : {x : Pos | ‖z - x‖ ≤ 4 * y} = Metric.closedBall z (4 * y) := by
        ext x
        simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      rw [hset']
      exact measure_closedBall_lt_top
    exact (integrable_indicator_iff hSm).2 (integrableOn_const hfin.ne (by simp))
  calc ∫ x : Pos, CoulombCutoff.spatialDensity f t x * in_psi y (z - x)
      ≤ ∫ x : Pos, RepulsiveChaos.rhoBound Cf cf *
          {x : Pos | ‖z - x‖ ≤ 4 * y}.indicator (fun _ => (1 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
          mul_nonneg (dns_spatial_nonneg hf.toDensData ht x) (in_psi_nonneg _ _))
          hint (Filter.Eventually.of_forall hind)
    _ = RepulsiveChaos.rhoBound Cf cf * volume.real {x : Pos | ‖z - x‖ ≤ 4 * y} := by
        rw [integral_const_mul, integral_indicator_const _ hSm]
        simp [Measure.real]
    _ = RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol := by
        rw [in_ball_vol z (by linarith)]
        ring

end ChaosF.Proofs
