module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S11DetForce01
public import RieszChaos.ProofsB.S11.Weighted.Bounds

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set S11 S7
open scoped InnerProductSpace

/-- Pointwise E3 prediction majorant. The size of the symbol is an explicit
parameter on the predicted endpoints, so the estimate applies with a
separate density and generating field. -/
theorem cut_swc_pred_k2 (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : signA D.row N + 2 * signRstar D.row N ≤ 1)
    (s : ℝ) (i j : Fin N) {u : ℝ} (hu : 0 ≤ u) (Z : Config N) {B : ℝ} (hB : 0 ≤ B) :
    let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
    let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
    ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B →
    |cutEta D.χ D.row N u * cut_raw D n N s i j u Z| ≤
      (4 * B) * truncKernel D.row N 2 (position zi - position zj) := by
  intro zi zj hsym
  let Y := position zi - position zj
  let Q := D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj
  let q := ‖velocity zi - velocity zj‖ / signW D.row N
  let p := u / (20 * signm D.row N)
  have hq : 0 ≤ q := by unfold q signW lengthScale; positivity
  have hp : 0 ≤ p := by unfold p signm lengthScale; positivity
  have hqχ := D.hχ.mem_Icc hq
  have hpχ := D.hχ.mem_Icc hp
  have hforce := norm_predictionForce_le_k2 D.hα D.hχ D.hrow D.hd hN hsmall Y
  change |(1 - D.χ p) * (⟪Q, predictionForce D.α D.χ D.row N Y⟫_ℝ * (1 - D.χ q))| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpχ.2), abs_of_nonneg (sub_nonneg.mpr hqχ.2)]
  calc
    _ ≤ |⟪Q, predictionForce D.α D.χ D.row N Y⟫_ℝ| :=
      (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hqχ.2))
        (sub_le_self _ hpχ.1)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hqχ.1))
    _ ≤ B * (4 * truncKernel D.row N 2 Y) :=
      (abs_real_inner_le_norm ..).trans
        (mul_le_mul hsym hforce (norm_nonneg _) hB)
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Unweighted good-fibre (k_2) estimate at the regular E3 scale.
The (u k_3) term from the transport estimate is unnecessary here. -/
theorem cut_swc_k2_fiber {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T,
      ∀ (flow : IndependentVlasovFlow α T f) (n : ℕ) (i j : Fin N)
        (u : ℝ) (Z : Config N), S5FiberInput α T f χ row flow n s N i j u Z →
      (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
        ∂oneParticleMeasure (f s)) ≤ C * signRstar row N ^ (1 + (row.d : ℝ)) := by
  obtain ⟨M, hM, hm⟩ := exists_profile_velocity_majorant hf
  let d : ℝ := row.d
  let σ := 1 + d
  let Q := (1 / 2 : ℝ) ^ σ
  have hd0 : 0 ≤ d := predictionRow_d_nonneg hrow
  have hd1 : d < 1 / 2 := predictionRow_d_lt_half hrow
  have hp : 0 < σ := by dsimp [σ]; linarith
  have hQ : 0 < 1 - Q := one_sub_half_rpow_pos hp
  let B := (2 : ℝ) ^ σ / (1 - Q) + 8 / 7
  let A := 8 * (20 * M * dirichletI2)
  have hA : 0 ≤ A := by unfold A; exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) dirichletI2_nonneg)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A * B, by positivity, ?_⟩
  intro N hN s hs flow n i j u Z hgood
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let a := signA row N
  let R := signRstar row N
  have ha : 0 < a := signA_pos row hN
  have hR : 0 < R := signRstar_pos row hN
  have hsum := tsum_dyadic_rpow_mul_cube_le ha (show 0 < 2 * R by positivity)
    (β := 2 - d) (by linarith) (by linarith)
  have hE : 3 - (2 - d) = σ := by dsimp [σ]; ring
  rw [hE, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le] at hsum
  have hpow : a ^ σ ≤ R ^ σ := Real.rpow_le_rpow ha.le (signA_le_signRstar hrow hN) hp.le
  have hr : (2 : ℝ) ^ σ * R ^ σ / (1 - Q) + 8 / 7 * a ^ σ ≤ B * R ^ σ := by
    have hh := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 8 / 7)
    refine (add_le_add le_rfl hh).trans_eq ?_
    unfold B
    ring
  have H := integral_fiberGoodSingle_le hf hN hs Z hgood hM (hm s hs') (l := 2)
    (show (row.d : ℝ) < 2 from by linarith)
  exact H.trans ((mul_le_mul_of_nonneg_left (hsum.trans hr) hA).trans_eq (by ring))

end RieszChaos.ProofsB
