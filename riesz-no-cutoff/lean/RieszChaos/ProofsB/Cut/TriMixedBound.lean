module

public import RieszChaos.ProofsB.Cut.TriMixedTest

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Fixed-offset mixed triangle bound conditional on its spatial chart.
The remaining integral uses only the root and the retained visit velocity. -/
theorem cut_tri_mixed_predicted_bound (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k : Fin N) (u : ℝ) (μ : Measure (Config N)) (μroot : Measure Phase)
    (ν : Measure Pos) [SFinite ν] {κ q : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos))
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1) {C M A L V : ℝ}
    (hC : 0 ≤ C) (hM : 2 * signRstar D.row N ≤ M) (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hu : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ M)
    (hsym : ∀ z z', ‖D.a N (flowClamp D.T (s + u)) z - D.a N (flowClamp D.T (s + u)) z'‖ ≤
      C * phaseDist z z') :
    let w := fun Z : Config N => (Z i, velocity (Z j), velocity (Z k))
    let m := signm D.row N
    let b := signB D.row N
    let p := predictionP D.row
    let R := fun (z : Phase) (v W : Pos) => A * (signRstar D.row N / m + signH D.row N ^ 2) +
      (L / m) * (predictionRadius D.row N b (velocity z - v) + predictionRadius D.row N b W)
    (∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 → switchS D.row N (Z i) (Z k) ≠ 0 →
      switchS D.row N (Z j) (Z k) = 1 →
        ‖velocity (Z i) - velocity (Z k)‖ ≤ V ∧
        ‖velocity (Z j) - velocity (Z k)‖ ≤ V ∧ ∃ t : ℝ,
          ‖velocity (Z j) - velocity (Z k) + t • (velocity (Z k) - velocity (Z i))‖ <
            R (Z i) (velocity (Z k)) (velocity (Z j) - velocity (Z k))) →
    (μ.map (fun Z => (w Z, cut_tree_position D n N s i j u Z, position (Z k))) ≤
      q • (μroot.prod (ν.prod ν)).prod ((volume : Measure Pos).prod volume)) →
    let d : ℝ := D.row.d
    let B := fun z v => ENNReal.ofReal (3200 * ((Nat.log 2 N + 3 : ℕ) + V) *
      ((2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale D.row N +
        ((L / m) * predictionRadius D.row N b (velocity z - v))^2))
    let K := fun z v => ENNReal.ofReal (5400 * signM D.row N *
      predictionRho D.row N b (velocity z - v) ^ (-2 * p) * (1 + ‖velocity z - v‖))
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * switchS D.row N (Z i) (Z k) *
      switchS D.row N (Z j) (Z k)) ∂μ) ≤
      q * ENNReal.ofReal (2 * C * M) *
        ENNReal.ofReal ((4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) * signRstar D.row N ^ (1+d)) *
        ∫⁻ z, ∫⁻ v, κ * B z v * (if ‖velocity z - v‖ ≤ V then K z v else 0) ∂ν ∂μroot := by
  intro w m b p R hgeom hchart d B K
  let J := cut_tri_mixed_test D.row N A L V
  have hJ := cut_tri_mixed_test_measurable D.row hN A L V
  have hJbound : ∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 →
      switchS D.row N (Z i) (Z k) ≠ 0 →
      ENNReal.ofReal (switchS D.row N (Z j) (Z k)) ≤ J (w Z) := by
    filter_upwards [hgeom] with Z hZ
    intro h₀ h₁
    by_cases hs : switchS D.row N (Z j) (Z k) = 1
    · obtain ⟨hWi,hWj,ht⟩ := hZ h₀ h₁ hs
      have hJZ : J (w Z) = 1 := by
        change (if ‖velocity (Z i) - velocity (Z k)‖ ≤ V then
          cut_tri_root_test R V (w Z) else 0) = 1
        rw [if_pos hWi]
        exact cut_tri_root_test_one R V (Z i) (velocity (Z j)) (velocity (Z k)) hWj ht
      simp [hs, hJZ]
    · have he : switchS D.row N (Z j) (Z k) = 0 := by
        unfold switchS
        split
        next H => exact (hs (by simp [switchS, H])).elim
        next _ => rfl
      simp [he]
  refine (cut_tri_mixed_chart D n N s i j k u μ (μroot.prod (ν.prod ν)) J hJ q hN hR
    hC hM hu hsym hJbound hchart).trans ?_
  exact mul_le_mul' le_rfl (cut_tri_mixed_test_integral D.hrow hN μroot ν hν hA hL hV)

end RieszChaos.ProofsB
