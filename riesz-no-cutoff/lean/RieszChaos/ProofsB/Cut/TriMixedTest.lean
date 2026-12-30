module

public import RieszChaos.ProofsB.Cut.TriChartTests

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- The measurable mixed triangle test retains a bound on each relative
velocity. The second truncation is kept on the outside of the first
velocity integration. -/
noncomputable def cut_tri_mixed_test (row : ScalesRow) (N : ℕ) (A L V : ℝ) :
    Phase × Pos × Pos → ℝ≥0∞ :=
  let m := signm row N
  let b := signB row N
  let R := fun (z : Phase) (v W : Pos) =>
    A * (signRstar row N / m + signH row N ^ 2) +
      (L / m) * (predictionRadius row N b (velocity z - v) + predictionRadius row N b W)
  fun p => if ‖velocity p.1 - p.2.2‖ ≤ V then cut_tri_root_test R V p else 0

theorem cut_tri_mixed_test_measurable (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (A L V : ℝ) :
    Measurable (cut_tri_mixed_test row N A L V) := by
  let P := fun p : Phase × Pos × Pos => velocity p.1 - p.2.2
  let W := fun p : Phase × Pos × Pos => p.2.1 - p.2.2
  have hP : Measurable P := (measurable_snd.comp measurable_fst).sub
    (measurable_snd.comp measurable_snd)
  have hW : Measurable W := (measurable_fst.comp measurable_snd).sub
    (measurable_snd.comp measurable_snd)
  have hρ := (contDiff_predictionRadius row N (signB row N)
    (predictionTheta_pos row hN (signB_pos row hN))).continuous.measurable
  unfold cut_tri_mixed_test
  exact Measurable.ite (measurableSet_le hP.norm measurable_const)
    (cut_tri_root_test_measurable (measurable_const.add
      (measurable_const.mul ((hρ.comp hP).add (hρ.comp hW))))) measurable_const

/-- After integrating the tested velocity, the mixed triangle keeps
only the scalar inverse-speed factors in the retained velocity. -/
theorem cut_tri_mixed_test_integral {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (μroot : Measure Phase) (ν : Measure Pos) [SFinite ν]
    {κ : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos)) {A L V : ℝ}
    (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    let b := signB row N
    let m := signm row N
    let p := predictionP row
    let B := fun z v => ENNReal.ofReal (3200 * ((Nat.log 2 N + 3 : ℕ) + V) *
      ((2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale row N +
        ((L / m) * predictionRadius row N b (velocity z - v))^2))
    let K := fun z v => ENNReal.ofReal (5400 * signM row N *
      predictionRho row N b (velocity z - v) ^ (-2 * p) * (1 + ‖velocity z - v‖))
    (∫⁻ p, cut_tri_mixed_test row N A L V p * K p.1 p.2.2 ∂μroot.prod (ν.prod ν)) ≤
      ∫⁻ z, ∫⁻ v, κ * B z v * (if ‖velocity z - v‖ ≤ V then K z v else 0) ∂ν ∂μroot := by
  intro b m p B K
  let R := fun (z : Phase) (v W : Pos) => A * (signRstar row N / m + signH row N ^ 2) +
    (L / m) * (predictionRadius row N b (velocity z - v) + predictionRadius row N b W)
  let K' := fun z v => if ‖velocity z - v‖ ≤ V then K z v else 0
  have hP : Measurable (fun q : Phase × Pos => velocity q.1 - q.2) :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  have hρ : Continuous (fun W : Pos => predictionRho row N b W) := by
    unfold predictionRho
    have hden : Continuous (fun W : Pos => (1 : ℝ) + ‖W‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    exact (((continuous_const.add (continuous_norm.pow 2)).div hden
      (fun W => ne_of_gt (show (0 : ℝ) < 1 + ‖W‖ ^ 2 by positivity)))).sqrt
  have hK : Measurable (fun q : Phase × Pos => K' q.1 q.2) :=
    Measurable.ite (measurableSet_le hP.norm measurable_const)
      ((measurable_const.mul ((hρ.measurable.comp hP).pow_const _)).mul
        (measurable_const.add hP.norm)).ennreal_ofReal measurable_const
  have hR : Measurable (fun q : Phase × Pos × Pos => R q.1 q.2.2 (q.2.1 - q.2.2)) := by
    have hW : Measurable (fun q : Phase × Pos × Pos => q.2.1 - q.2.2) :=
      (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)
    have hm : Measurable (fun q : Phase × Pos × Pos => (q.1,q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hB := (contDiff_predictionRadius row N b
      (predictionTheta_pos row hN (signB_pos row hN))).continuous.measurable
    exact measurable_const.add (measurable_const.mul ((hB.comp (hP.comp hm)).add (hB.comp hW)))
  have he : (fun q : Phase × Pos × Pos => cut_tri_mixed_test row N A L V q * K q.1 q.2.2) =
      fun q => cut_tri_root_test R V q * K' q.1 q.2.2 := by
    funext q
    unfold cut_tri_mixed_test K'
    split <;> simp [*, R, m, b]
  rw [he]
  exact cut_tri_root_test_integral μroot ν hν R V hR K' hK B (fun z v =>
    cut_tri_mixed_tube_budget hrow hN (v - velocity z) (velocity z - v) hA hL hV)

end RieszChaos.ProofsB
