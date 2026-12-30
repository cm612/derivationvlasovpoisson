module

public import RieszChaos.ProofsB.Cut.TreeStep

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- The tested predictor's joint position perturbation absorbs the fine
background increment through its coarse row bound. -/
theorem cut_tree_tested_increment {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z W : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (n : ℕ) (hn : 0 < n) (i j k k' : Fin N)
    (hk : k = i ∨ k = j) (hk' : k' = i ∨ k' = j) (hne : k ≠ k')
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {e E c d G : ℝ} (he : 0 ≤ e) (hE : 0 ≤ E) (hc : 0 ≤ c) (hd₀ : 0 ≤ d) (hdc : d ≤ c)
    (hG : 0 ≤ G) (hv : velocity (Z k) = velocity (W k)) :
    let b := signBPrime row N
    let h := signH row N
    let U := Icc 0 h
    let a := 9 * hQ.C 1 * predictionTarget row N 0
    let B := fun X m u => backgroundPath α χ row flow.Φ n s N i j n m u X
    let P := fun X r u => testedPath α χ row flow.Φ n s N i j k r u X
    let I := fun (X : Config N) m r => independentPath flow.Φ s r (X m)
    ‖scalePhase b h (Z k - W k)‖ ≤ d →
    (∀ m u, u ∈ U → ‖scalePhase b h (I Z m u - I W m u)‖ ≤ 2*d) →
    (∀ X ∈ ({Z,W} : Set (Config N)), ∀ t ≤ n, ContinuousOn (P X t) U ∧
      ∀ u ∈ U, ‖scalePhase b h (P X t u - I X k u)‖ ≤ e) →
    (∀ X ∈ ({Z,W} : Set (Config N)), ∀ m, ContinuousOn (B X m) U ∧
      ∀ u ∈ U, ‖scalePhase b h (B X m u - I X m u)‖ ≤ E) →
    (∀ m u, u ∈ U → ‖scalePhase b h (B Z m u - B W m u)‖ ≤ G) →
    b * (e+E+4*c) * (predictionP row + 1) ≤ signB row N / 2 → a ≤ 1/4 →
    ∀ u ∈ U, ‖scalePhase b h (P Z n u - P W n u - (Z k - W k))‖ ≤ a*(2*d+2*G) := by
  intro b h U a B P I hinit hind hP hB hBg hrad hsmall
  have ha : 0 ≤ a := by
    exact mul_nonneg (mul_nonneg (by norm_num) (hQ.C_nonneg 1)) (predictionTarget_pos row hrow hN 0).le
  have hS := predictionOmitIndex_self_eq_predictionIndexSet hk hk' hne
  have hstep (t : ℕ) (ht : t < n) {J : ℝ} (hJ : 0 ≤ J)
      (ht' : ∀ u ∈ U, ‖scalePhase b h (P Z t u - P W t u)‖ ≤ J)
      (u : ℝ) (hu : u ∈ U) :
      ‖scalePhase b h (P Z (t+1) u - P W (t+1) u - (Z k - W k))‖ ≤ a * (J+G) := by
    let p := fun m r => scalePhase b h (I Z k r - I Z m r)
    have hZ (m : Fin N) (r : ℝ) (hr : r ∈ U) :
        ‖scalePhase b h (P Z t r - B Z m r) - p m r‖ ≤ e+E :=
      cut_chart_rel_close ((hP Z (by simp) t ht.le).2 r hr) ((hB Z (by simp) m).2 r hr)
    have hW (m : Fin N) (r : ℝ) (hr : r ∈ U) :
        ‖scalePhase b h (P W t r - B W m r) - p m r‖ ≤ e+E+4*c := by
      have hW₀ := cut_chart_rel_close ((hP W (by simp) t ht.le).2 r hr)
        ((hB W (by simp) m).2 r hr)
      have hI := cut_chart_rel_close (hind k r hr) (hind m r hr)
      rw [norm_sub_rev] at hI
      have htri := norm_sub_le_norm_sub_add_norm_sub (scalePhase b h (P W t r - B W m r))
        (scalePhase b h (I W k r - I W m r)) (p m r)
      exact (htri.trans (add_le_add hW₀ hI)).trans (by linarith)
    have H := cut_tree_array_step flow hχ hrow hd hN hs hgood k' k' k 0
      (show PredictionScaledForceDerivInput α χ row N (predictionRadii row N 0) 1 from hQ) hv
      (P Z t) (P W t) (B Z) (B W) hu (add_nonneg hJ hG)
      (by simpa [predictionRadii_zero] using hrad)
      (hP Z (by simp) t ht.le).1 (hP W (by simp) t ht.le).1
      (fun m _ => (hB Z (by simp) m).1) (fun m _ => (hB W (by simp) m).1)
      (fun m _ r hr => (hZ m r hr).trans (by linarith)) (fun m _ => hW m)
      (fun m _ r hr => cut_chart_rel_close (ht' r hr) (hBg m r hr))
    dsimp only at H
    rw [hS] at H
    unfold P
    rw [testedPath_succ_eq, testedPath_succ_eq, ← predictionRadii_zero row N]
    exact H
  have hLip (r : ℕ) : r ≤ n → ∀ u ∈ U, ‖scalePhase b h (P Z r u - P W r u)‖ ≤ 2*d+2*a*G := by
    induction r with
    | zero =>
      intro _ u hu
      exact (hind k u hu).trans (by linarith [mul_nonneg ha hG])
    | succ r ih =>
      intro hr u hu
      have H := hstep r (by omega) (show 0 ≤ 2*d+2*a*G by positivity) (ih (by omega)) u hu
      have heq : scalePhase b h (P Z (r+1) u - P W (r+1) u) = scalePhase b h (Z k-W k) +
          scalePhase b h (P Z (r+1) u - P W (r+1) u - (Z k-W k)) := by
        simp only [← scalePhaseCLM_apply, ← map_add]; congr 1; abel
      rw [heq]
      refine ((norm_add_le _ _).trans (add_le_add hinit H)).trans ?_
      have hd' := mul_le_mul_of_nonneg_right hsmall hd₀
      have hG' := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ha hG)
      nlinarith only [hd', hG', hd₀, mul_nonneg ha hG]
  intro u hu
  have H := hstep (n-1) (by omega) (show 0 ≤ 2*d+2*a*G by positivity)
    (hLip (n-1) (by omega)) u hu
  simp only [show n-1+1=n by omega] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ ha)
  nlinarith only [mul_le_mul_of_nonneg_right hsmall hG, hG]

end RieszChaos.ProofsB
