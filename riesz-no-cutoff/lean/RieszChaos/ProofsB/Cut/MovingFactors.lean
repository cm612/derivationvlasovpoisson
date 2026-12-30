module

public import RieszChaos.ProofsB.Cut.MovingBase
public import RieszChaos.ProofsB.SwiCut
public import RieszChaos.ProofsB.Sign.SignBasic
public import RieszChaos.Proofs.RegKernel1

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set RieszChaos.Proofs
open scoped Topology ContDiff

theorem cut_moving_kernel (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ 1 (predictionForce D.α D.χ D.row N) := by
  have ha := signA_pos D.row hN
  have hr := signRstar_pos D.row hN
  have he : predictionForce D.α D.χ D.row N = fun y =>
      regularisedKernel D.α D.χ (signA D.row N) y -
      regularisedKernel D.α D.χ (signRstar D.row N) y := by
    funext y
    rw [regularisedKernel_of_pos ha,regularisedKernel_of_pos hr,← sub_smul]
    unfold predictionForce
    congr 1
    ring
  rw [he]
  exact (rk_regKernel_contDiff D.hα.one_lt D.hχ ha).sub
    (rk_regKernel_contDiff D.hα.one_lt D.hχ hr)

theorem cut_moving_velocity (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ 1 (fun y : Pos => 1 - D.χ (‖y‖ / signW D.row N)) := by
  have hw := signW_pos D.row hN
  refine contDiff_const.sub (contDiff_iff_contDiffAt.2 fun y => ?_)
  by_cases h : ‖y‖ < signW D.row N
  · refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with x hx
    exact D.hχ.eq_one _ (div_nonneg (norm_nonneg _) hw.le) ((div_le_one hw).mpr hx.le)
  have hy : y ≠ 0 := by rintro rfl; exact h (by simpa using hw)
  exact ((D.hχ.contDiffOn.contDiffAt (Ici_mem_nhds
    (div_pos (norm_pos_iff.mpr hy) hw))).of_le (by norm_cast : (1:WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp y
    ((contDiffAt_norm ℝ hy).div_const _)

private theorem cut_finite_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : Fin N → E → ℝ) (h : ∀ k, ContDiff ℝ 1 (f k)) (s : Finset (Fin N)) :
    ContDiff ℝ 1 (fun Z => ∏ k ∈ s, f k Z) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert k t hk ih =>
    simp only [Finset.prod_insert hk]
    exact (h k).mul ih

private theorem cut_smooth_indexed_switch {N : ℕ} (w : Phase → Phase → ℝ)
    (hs : ContDiff ℝ 1 (fun p : Phase × Phase => w p.1 p.2)) (i j : Fin N) :
    ContDiff ℝ 1 (fun Z : Config N => 1 - ∏ k ∈ predictionIndexSet i j,
      (1 - w (Z i) (Z k)) * (1 - w (Z j) (Z k))) := by
  have hc (a k : Fin N) : ContDiff ℝ 1 (fun Z : Config N => w (Z a) (Z k)) := by
    have hv : ContDiff ℝ 1 (fun Z : Config N => (Z a, Z k)) :=
      (contDiff_apply ℝ (fun _ : Fin N => Phase) a).prodMk
        (contDiff_apply ℝ (fun _ : Fin N => Phase) k)
    exact hs.comp hv
  exact contDiff_const.sub (cut_finite_product (fun k (Z : Config N) =>
    (1 - w (Z i) (Z k)) * (1 - w (Z j) (Z k)))
    (fun k => (contDiff_const.sub (hc i k)).mul (contDiff_const.sub (hc j k)))
    (predictionIndexSet i j))

theorem cut_moving_switch (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    ContDiff ℝ 1 (cutSwitch D.χ D.row i j) :=
  cut_smooth_indexed_switch (switchC D.χ D.row N)
    ((swi_C_contDiff D.hχ D.row hN).of_le (by norm_cast)) i j

end RieszChaos.ProofsB
