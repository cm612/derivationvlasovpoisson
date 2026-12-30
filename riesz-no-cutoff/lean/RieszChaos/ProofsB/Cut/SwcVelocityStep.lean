module

public import RieszChaos.ProofsB.Cut.ChartStep

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped BigOperators

/-- The affine free-flow increment between two initial phase points. -/
noncomputable def cut_swc_free_increment (z w : Phase) (u : ℝ) : Phase :=
  (position z - position w + u • (velocity z - velocity w), velocity z - velocity w)

theorem cut_swc_integralUpdate_free_increment (F : ℝ → Pos) (z w : Phase) (u : ℝ)
    (hu : 0 ≤ u) (hF : ContinuousOn F (Icc 0 u)) :
    integralUpdate F z u - integralUpdate F w u = cut_swc_free_increment z w u := by
  have hP : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, F q) (Icc 0 u) := by
    rw [← uIcc_of_le hu]
    exact intervalIntegral.continuousOn_primitive_interval' (hF.intervalIntegrable_of_Icc hu) left_mem_uIcc
  have hI : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, F q) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hu]
  have hrep (y : Pos) :
      (∫ r in (0 : ℝ)..u, y + ∫ q in (0 : ℝ)..r, F q) =
        u • y + ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, F q := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hI, intervalIntegral.integral_const,
      sub_zero]
  apply Prod.ext
  · change position z + (∫ r in (0 : ℝ)..u, velocity z + ∫ q in (0 : ℝ)..r, F q) -
      (position w + (∫ r in (0 : ℝ)..u, velocity w + ∫ q in (0 : ℝ)..r, F q)) = _
    rw [hrep, hrep]
    change _ = position z - position w + u • (velocity z - velocity w)
    rw [smul_sub]
    abel
  · change velocity z + (∫ r in (0 : ℝ)..u, F r) -
      (velocity w + (∫ r in (0 : ℝ)..u, F r)) = velocity z - velocity w
    abel

set_option maxHeartbeats 550000 in
/-- Subtract the free increment of the initial marks before comparing their
Picard updates. The two marks may differ in position and velocity. -/
theorem cut_swc_velocity_step {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z W : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {i j : Fin N} (hij : i ≠ j) (hfix : ∀ k ∈ predictionIndexSet i j, Z k = W k)
    (n t : ℕ)
    {e d δ : ℝ} (hδ : 0 ≤ δ)
    (hε : signBPrime row N * (e+d+δ) * (predictionP row + 1) ≤ signB row N / 2) :
    let b := signBPrime row N
    let h := signH row N
    let U := Icc (0:ℝ) h
    let P := fun A m r => testedPath α χ row flow.Φ n s N i j j m r A
    let B := fun k r => backgroundPath α χ row flow.Φ n s N i j n k r Z
    let I := fun k r => independentPath flow.Φ s r (Z k)
    ContinuousOn (P Z t) U → ContinuousOn (P W t) U →
    (∀ k, ContinuousOn (B k) U) →
    (∀ r ∈ U, ‖scalePhase b h (P Z t r - I j r)‖ ≤ e) →
    (∀ k r, r ∈ U → ‖scalePhase b h (B k r - I k r)‖ ≤ d) →
    (∀ r ∈ U, ‖scalePhase b h (P Z t r - P W t r)‖ ≤ δ) →
    ∀ u ∈ U, ‖scalePhase b h (P Z (t+1) u - P W (t+1) u - cut_swc_free_increment (Z j) (W j) u)‖ ≤
      9 * hQ.C 1 * predictionTarget row N 0 * δ := by
  intro b h U P B I hc hc' hB he hd' hi u hu
  let γ := fun A k r => P A t r - backgroundPath α χ row flow.Φ n s N i j n k r A
  let S := predictionOmitIndex j i i
  have hS : S = predictionIndexSet i j :=
    predictionOmitIndex_self_eq_predictionIndexSet (Or.inr rfl) (Or.inl rfl) hij.symm
  have heq (k) (hk : k ∈ S) : γ W k = fun r => P W t r - B k r := by
    funext r
    unfold γ B
    rw [backgroundPath_eq_of_agree χ row hfix n k (hS ▸ hk)]
  have hdist (k) (hk : k ∈ S) (r) (hr : r ∈ U) :
      ‖scalePhase b h (γ Z k r) - scalePhase b h (γ W k r)‖ ≤ δ := by
    rw [heq k hk, ← scalePhase_sub]
    change ‖scalePhase b h (P Z t r - B k r - (P W t r - B k r))‖ ≤ δ
    rw [sub_sub_sub_cancel_right]
    exact hi r hr
  let p := fun k r => scalePhase b h (I j r - I k r)
  have hp (k r) (hr : r ∈ U) : ‖scalePhase b h (γ Z k r) - p k r‖ ≤ e+d :=
    cut_chart_rel_close (he r hr) (hd' k r hr)
  have h := cut_chart_update flow hχ hrow hd hN hs hgood 0 hQ j i i (Z j)
    (γ Z) (γ W) hu hδ hε
    (fun k _ => hc.sub (hB k))
    (fun k hk => by rw [heq k hk]; exact hc'.sub (hB k))
    (fun k _ r hr => (hp k r hr).trans (le_add_of_nonneg_right hδ))
    (fun k hk r hr => by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (scalePhase b (signH row N) (γ Z k r)) _).trans ?_
      rw [norm_sub_rev]
      exact (add_le_add (hdist k hk r hr) (hp k r hr)).trans_eq (add_comm _ _))
    hdist
  dsimp only at h
  rw [show predictionOmitIndex j i i = _ from hS] at h
  change ‖scalePhase _ _ (testedPath _ _ _ _ _ _ _ _ _ _ _ _ _ -
    testedPath _ _ _ _ _ _ _ _ _ _ _ _ _ - _)‖ ≤ _
  rw [testedPath_succ_eq,testedPath_succ_eq]
  rw [← sub_add_eq_sub_sub]
  let fW (r : ℝ) := (N : ℝ)⁻¹ • ∑ k ∈ predictionIndexSet i j,
    predictionQ α χ row N (signB row N)
      (position (γ W k r)) (velocity (γ W k r))
  have hfW : ContinuousOn fW (Icc 0 u) := by
    apply continuousOn_smul_const_fun
    refine continuousOn_finsetSum _ fun k hk => ?_
    have hγ : ContinuousOn (γ W k) U := by
      rw [heq k (hS.symm ▸ hk)]
      exact hc'.sub (hB k)
    exact (continuousOn_predictionQ_comp hχ hγ).mono (Icc_subset_Icc_right hu.2)
  have heW := cut_swc_integralUpdate_free_increment fW (Z j) (W j) u hu.1 hfW
  have heW' : integralUpdate fW (W j) u + cut_swc_free_increment (Z j) (W j) u =
      integralUpdate fW (Z j) u := by rw [← heW, add_sub_cancel]
  change ‖scalePhase _ _ (_ - (integralUpdate fW (W j) u + _))‖ ≤ _
  rw [heW']
  exact h

end RieszChaos.ProofsB
