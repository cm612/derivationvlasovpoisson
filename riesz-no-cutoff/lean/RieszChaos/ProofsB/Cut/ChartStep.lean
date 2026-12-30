module

public import RieszChaos.ProofsB.Cut.ChartUpdate
public import RieszChaos.ProofsB.Cut.RepRowAll
public import RieszChaos.ProofsB.Cut.ChartIndependent

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

/-- Changing only the initial position contributes exactly that increment. -/
theorem cut_chart_initial (F : ℝ → Pos) (z w : Phase) (u : ℝ)
    (hv : velocity z = velocity w) :
    integralUpdate F z u - integralUpdate F w u = z - w := by
  ext <;> simp [integralUpdate, position, velocity, show z.2 = w.2 from hv]

theorem cut_chart_rel_close {b h e d : ℝ} {x y z w : Phase}
    (hx : ‖scalePhase b h (x - z)‖ ≤ e) (hy : ‖scalePhase b h (y - w)‖ ≤ d) :
    ‖scalePhase b h (x - y) - scalePhase b h (z - w)‖ ≤ e + d := by
  rw [← scalePhase_sub, show x - y - (z - w) = (x - z) - (y - w) by abel, scalePhase_sub]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

set_option maxHeartbeats 550000 in
theorem cut_chart_step {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z W : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {i j : Fin N} (hij : i ≠ j) (hfix : ∀ k ∈ predictionIndexSet i j, Z k = W k)
    (hv : velocity (Z j) = velocity (W j)) (n t : ℕ)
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
    ∀ u ∈ U, ‖scalePhase b h (P Z (t+1) u - P W (t+1) u - (Z j - W j))‖ ≤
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
  rw [show ∀ F : ℝ → Pos, integralUpdate F (W j) u + (Z j - W j) =
      integralUpdate F (Z j) u from fun F => by
      rw [← cut_chart_initial F (Z j) (W j) u hv, add_sub_cancel]]
    <;> first | exact h | skip

end RieszChaos.ProofsB
