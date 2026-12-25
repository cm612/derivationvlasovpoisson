module

public import ChaosF.Section7.Proofs.HatTestsFixedTime

/-! # A jointly measurable version of each fixed visit branch -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7 Metric
open scoped ENNReal

/-- Joint measurability in the complete offset array and the physical clock.
This uses the actual predictor and the actual correction on the suffix,
without making any continuity assertion about the multiplier gate. -/
theorem hat_tests_branch_path {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (b : Bool) :
    ∃ D : Config N × ℝ → Pos, Measurable D ∧
      ∀ Z t, t ∈ Icc L.I.b L.T' →
        D (Z,t) = ypos F L false Z i j t + if b then Qhat F L χ Zh Z i j t else 0 := by
  obtain ⟨Q,hQ,hQe⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL i j
  let V : Config N × ℝ → Pos := fun p =>
    (xvPred (F := F) L.I.a i j p - xvPred (F := F) L.I.a j i p).1
  have hV : Measurable V := probe_dz_meas L.I.a P Bs T pad Cf cf h i j
  refine ⟨fun p => V p + (if b then Q p else 0),
    hV.add (by cases b <;> simp [measurable_const, hQ]), ?_⟩
  intro Z t ht
  have ht' : t ∈ Icc L.I.a F.θ := ⟨hL.order.trans ht.1, ht.2.trans hL.stop⟩
  have hv : V (Z,t) = ypos F L false Z i j t := by
    unfold V ypos Step.from' Pred.dz
    rw [xv_pred_eq L.I.a i j (Z,t) P Bs T pad Cf cf h ht',
      xv_pred_eq L.I.a j i (Z,t) P Bs T pad Cf cf h ht']
    simp
  change V (Z,t) + (if b then Q (Z,t) else 0) = _
  rw [hv, hQe _ _ ht]

/-- The Euclidean ball contributes exactly three powers after applying
the guarded inverse change of variables. The constant is uniform in the
fine and coarse radii. -/
theorem hat_tests_cube_factor (B R r : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 ≤ r) :
    ENNReal.ofReal B * ENNReal.ofReal (4/R)^3 * volume (closedBall (0 : Pos) r) =
      ENNReal.ofReal ((64*B*(volume (ball (0 : Pos) 1)).toReal) * (r/R)^3) := by
  have hvol : volume (closedBall (0 : Pos) r) =
      ENNReal.ofReal (r ^ 3) *
        ENNReal.ofReal (volume (ball (0 : Pos) 1)).toReal := by
    rw [ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure Pos))).ne,
      Measure.addHaar_closedBall volume (0 : Pos) hr, finrank_euclideanSpace_fin]
  rw [hvol, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 4/R),
    ← ENNReal.ofReal_mul (pow_nonneg hr 3),
    ← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_mul (mul_nonneg hB (pow_nonneg (div_nonneg (by norm_num) hR.le) 3))]
  congr 1
  ring

end ChaosF.Proofs
