module

public import RieszChaos.ProofsB.Cut.TreeStep

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- Simultaneous perturbation of the actual background predictors. The
coarse phases remain uniformly Lipschitz and the final fine phase costs
only one copy of the fine row target. -/
theorem cut_tree_background_increment {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z W : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (n : ℕ) (hn : 0 < n) (i j : Fin N)
    (hQ : ∀ a : Fin 2, PredictionScaledForceDerivInput α χ row N (predictionRadii row N a) 1)
    {e c d : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hd₀ : 0 ≤ d) (hdc : d ≤ c)
    (hv : ∀ k, velocity (Z k) = velocity (W k)) :
    let b := signBPrime row N
    let h := signH row N
    let U := Icc 0 h
    let a := fun k : Fin 2 => 9 * (hQ k).C 1 * predictionTarget row N k
    let B := fun X r k u => backgroundPath α χ row flow.Φ n s N i j r k u X
    let I := fun (X : Config N) k r => independentPath flow.Φ s r (X k)
    (∀ k, ‖scalePhase b h (Z k - W k)‖ ≤ d) →
    (∀ k u, u ∈ U → ‖scalePhase b h (I Z k u - I W k u)‖ ≤ 2*d) →
    (∀ X ∈ ({Z,W} : Set (Config N)), ∀ t < n, ∀ k, ContinuousOn (B X t k) U ∧
      ∀ u ∈ U, ‖scalePhase b h (B X t k u - I X k u)‖ ≤ e) →
    (∀ l : Fin 2, b * (2*e+4*c) * (predictionP row + 1) ≤ predictionRadii row N l / 2) →
    a 0 ≤ 1/4 →
    ∀ k u, u ∈ U → ‖scalePhase b h (B Z n k u - B W n k u)‖ ≤ (2 + 4*a 1)*d := by
  intro b h U a B I hinit hind hpaths hrad hsmall
  have hapos (l : Fin 2) : 0 ≤ a l := by
    dsimp [a]
    exact mul_nonneg (mul_nonneg (by norm_num) ((hQ l).C_nonneg 1))
      (predictionTarget_pos row hrow hN l).le
  have hstep (t : ℕ) (ht : t < n) {E : ℝ} (hE : 0 ≤ E)
      (ht' : ∀ k u, u ∈ U → ‖scalePhase b h (B Z t k u - B W t k u)‖ ≤ E)
      (k : Fin N) (hk : k ∈ predictionIndexSet i j) (u : ℝ) (hu : u ∈ U) :
      let l : Fin 2 := if t + 1 = n then 1 else 0
      ‖scalePhase b h (B Z (t+1) k u - B W (t+1) k u)‖ ≤ d + a l * (2*E) := by
    intro l
    let p := fun p r => scalePhase b h (I Z k r - I Z p r)
    have hZ (m : Fin N) (r : ℝ) (hr : r ∈ U) :
        ‖scalePhase b h (B Z t k r - B Z t m r) - p m r‖ ≤ 2*e := by
      exact (cut_chart_rel_close ((hpaths Z (by simp) t ht k).2 r hr)
        ((hpaths Z (by simp) t ht m).2 r hr)).trans_eq (by ring)
    have hW (m : Fin N) (r : ℝ) (hr : r ∈ U) :
        ‖scalePhase b h (B W t k r - B W t m r) - p m r‖ ≤ 2*e+4*c := by
      have hW₀ := cut_chart_rel_close ((hpaths W (by simp) t ht k).2 r hr)
        ((hpaths W (by simp) t ht m).2 r hr)
      have hI := cut_chart_rel_close (hind k r hr) (hind m r hr)
      rw [norm_sub_rev] at hI
      have htri := norm_sub_le_norm_sub_add_norm_sub (scalePhase b h (B W t k r - B W t m r))
        (scalePhase b h (I W k r - I W m r)) (p m r)
      exact (htri.trans (add_le_add hW₀ hI)).trans (by linarith)
    have Hupdate := cut_tree_array_step flow hχ hrow hd hN hs hgood i j k l (hQ l) (hv k)
      (B Z t k) (B W t k) (B Z t) (B W t) hu (show 0 ≤ 2*E by positivity) (hrad l)
      (hpaths Z (by simp) t ht k).1 (hpaths W (by simp) t ht k).1
      (fun m _ => (hpaths Z (by simp) t ht m).1) (fun m _ => (hpaths W (by simp) t ht m).1)
      (fun m _ r hr => (hZ m r hr).trans (by linarith)) (fun m _ => hW m)
      (fun m _ r hr => (cut_chart_rel_close (ht' k r hr) (ht' m r hr)).trans_eq (by ring))
    have hrad' : predictionRadii row N l = if t+1=n then signBPrime row N else signB row N := by
      by_cases hh : t+1=n <;> simp [l, hh, predictionRadii_one, predictionRadii_zero]
    have H : ‖scalePhase b h (B Z (t+1) k u - B W (t+1) k u - (Z k - W k))‖ ≤ a l * (2*E) := by
      unfold B
      rw [backgroundPath_succ_eq_of_mem χ row flow.Φ hk t u Z,
        backgroundPath_succ_eq_of_mem χ row flow.Φ hk t u W, ← hrad']
      exact Hupdate
    have heq : scalePhase b h (B Z (t+1) k u - B W (t+1) k u) = scalePhase b h (Z k - W k) +
        scalePhase b h (B Z (t+1) k u - B W (t+1) k u - (Z k - W k)) := by
      simp only [← scalePhaseCLM_apply, ← map_add]; congr 1; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hinit k) H)
  have hcoarse (r : ℕ) : r < n → ∀ k u, u ∈ U →
      ‖scalePhase b h (B Z r k u - B W r k u)‖ ≤ 2*d := by
    induction r with
    | zero => exact fun _ => hind
    | succ r ih =>
      intro hr k u hu
      by_cases hk : k ∈ predictionIndexSet i j
      · have hh := hstep r (by omega) (show 0 ≤ 2*d by positivity) (ih (by omega)) k hk u hu
        simp only [show r+1≠n by omega, ite_false] at hh
        exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall hd₀])
      · simpa only [B, backgroundPath_succ_eq_of_not_mem χ row flow.Φ hk, I] using hind k u hu
  intro k u hu
  by_cases hk : k ∈ predictionIndexSet i j
  · have hh := hstep (n-1) (by omega) (show 0 ≤ 2*d by positivity) (hcoarse (n-1) (by omega)) k hk u hu
    simp only [show n-1+1=n by omega, ite_true] at hh
    exact hh.trans (by nlinarith)
  · rw [show n=(n-1)+1 by omega]
    simpa only [B, backgroundPath_succ_eq_of_not_mem χ row flow.Φ hk, I] using
      (hind k u hu).trans (by nlinarith [hapos 1, hd₀])

end RieszChaos.ProofsB
