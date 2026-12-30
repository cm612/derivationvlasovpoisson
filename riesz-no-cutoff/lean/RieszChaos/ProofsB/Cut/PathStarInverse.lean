module
public import RieszChaos.ProofsB.Cut.PathClose
public import RieszChaos.ProofsB.Cut.PathPredicted
public import RieszChaos.ProofsB.Cut.PathPosition

public import RieszChaos.ProofsB.Cut.TreeStarChart
public import RieszChaos.ProofsB.Cut.TreePredictedIncrement
public import RieszChaos.ProofsB.Cut.TreeMetricChart

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Function
open scoped Topology ENNReal NNReal

/-- The two-prediction section has a quantitatively Lipschitz inverse
on the one-row good locus, from actual two-configuration increments. -/
theorem cut_path_star_inverse {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : SgcPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ∀ u ∈ Icc 0 (signH row N), ∀ t ∈ Icc 0 (signH row N),
      ∀ (Z : Config N) (v w : Pos),
      let G := {x | PredictionGoodRow 1 α T f χ row flow s N (cut_star_section Z j k v w x)}
      let F := cut_star_position flow χ row n N s i j k u t Z v w
      ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 4 * dist (F x) (F y) := by
  let p := predictionP row + 1
  have hdr : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hp : 0 < p := by dsimp [p]; linarith [predictionP_pos_s1 hdr]
  let c := (1/16 : ℝ) / p
  have hc : 0 < c := by dsimp [c]; positivity
  have hcp : c*p ≤ 1/16 := by dsimp [c]; rw [div_mul_cancel₀ _ hp.ne']
  obtain ⟨hrate,_⟩ := cut_repeat_chart_rates_zero row hrow
  have he := hrate.eventually (Iic_mem_nhds (show 0 < c/32 by positivity))
  filter_upwards [cut_path_predicted_increment flow hα hf hχ hrow hd hc.le hcp (show (0 : ℝ) < 1/8 by norm_num),
    cut_path_position_increment flow hf row hrow,
    cut_path_repeat_predicted_closeness_row flow hα hf hχ hrow hd, he,
    eventually_ge_atTop (1 : ℕ)] with N hinc hInd hclose he hN
  intro s hs n hn i j k hij hik hjk u hu t ht Z v w G F x hx y hy
  let X := cut_star_section Z j k v w x
  let Y := cut_star_section Z j k v w y
  let D := ‖x-y‖
  let b := signBPrime row N
  let h := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hv (m : Fin N) : velocity (X m) = velocity (Y m) := by
    by_cases hm : m = k
    · subst m; simp [X,Y,cut_star_section,velocity]
    by_cases hm' : m = j
    · subst m; simp [X,Y,cut_star_section,velocity,hm]
    · simp [X,Y,cut_star_section,hm,hm']
  have hdX (m : Fin N) : ‖position (X m) - position (Y m)‖ ≤ D := by
    by_cases hm : m = k
    · subst m
      simp only [X,Y,cut_star_section,update_self,position,D,Prod.norm_def]
      exact le_max_right _ _
    by_cases hm' : m = j
    · subst m
      simp only [X,Y,cut_star_section,update_of_ne hm,update_self,position,D,Prod.norm_def]
      exact le_max_left _ _
    · simp [X,Y,cut_star_section,hm,hm',D]
  have hXi : X i = Y i := by simp [X,Y,cut_star_section,hij,hik]
  have herr (m : Fin N) (him : i ≠ m) (r : ℝ) (hr : r ∈ Icc 0 h) :
      let A := fun (U : Config N) q => position (predictedPath α χ row flow.Φ n s N i m q r U)
      ‖((A X m - A X i) - (A Y m - A Y i)) - (position (X m) - position (Y m))‖ ≤ (3/4 : ℝ)*D := by
    intro A
    by_cases hnear : D ≤ b*c
    · have hdn : D / b ≤ c := (div_le_iff₀ hb).2 (by simpa [mul_comm] using hnear)
      have hinit (l : Fin N) : ‖position (X l) - position (Y l)‖ ≤ b*(D/b) := by
        rw [mul_comm b, div_mul_cancel₀ _ hb.ne']; exact hdX l
      have hsc (l : Fin N) (hl : l=i ∨ l=m) :
          ‖(A X l - A Y l) - (position (X l) - position (Y l))‖ ≤ D/8 := by
        have H := hinc s hs n hn i m him X Y hx hy hv (D/b) (by positivity) hdn hinit l hl r hr
        have H' := (position_norm_div_le_norm_scalePhase hb hh _).trans H
        have H'' := (div_le_iff₀ hb).mp H'
        change _ ≤ ((1/8 : ℝ)*(D/b))*b at H''
        rw [mul_assoc, div_mul_cancel₀ _ hb.ne'] at H''
        convert H'' using 1 <;> first | rfl | ring
      have hl := hsc m (Or.inr rfl)
      have hi := hsc i (Or.inl rfl)
      rw [hXi, sub_self, sub_zero] at hi
      have hId : ((A X m - A X i) - (A Y m - A Y i)) - (position (X m) - position (Y m)) =
          ((A X m - A Y m) - (position (X m) - position (Y m))) - (A X i - A Y i) := by abel
      rw [hId]
      exact ((norm_sub_le _ _).trans (add_le_add hl hi)).trans (by linarith [norm_nonneg (x-y)])
    · let I := fun (U : Config N) l => position (independentPath flow.Φ s r (U l))
      have hi : I X i = I Y i := by dsimp [I]; rw [hXi]
      have h1 := (hclose s hs n hn i m X him hx r hr).1
      have h2 := (hclose s hs n hn i m Y him hy r hr).1
      have h3 := hInd s hs r hr (X m) (Y m) (hv m)
      change ‖I X m - I Y m - (position (X m) - position (Y m))‖ ≤ _ at h3
      have hEq : ((A X m - A X i) - (A Y m - A Y i)) - (position (X m) - position (Y m)) =
          ((I X i - I X m) - (A X i - A X m)) - ((I Y i - I Y m) - (A Y i - A Y m)) +
            (I X m - I Y m - (position (X m) - position (Y m))) := by rw [hi]; abel
      rw [hEq]
      have he' : 8 * signB row N * predictionTarget row N 0 ≤ D/4 := by
        have hh := mul_le_mul_of_nonneg_right he hb.le
        change ((signB row N / b)*predictionTarget row N 0) * b ≤ _ at hh
        have hrw : ((signB row N / b)*predictionTarget row N 0)*b = signB row N*predictionTarget row N 0 := by
          field_simp [hb.ne']
        rw [hrw] at hh
        linarith [le_of_not_ge hnear]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3) |>.trans ?_
      linarith [mul_le_mul_of_nonneg_left (hdX m) (show (0 : ℝ) ≤ 1/2 by norm_num)]
  have hh₁ := herr j hij u hu
  have hh₂ := herr k hik t ht
  have hsubj (a : Pos × Pos) : cut_star_section Z j k v w a j = (a.1,v) := by simp [cut_star_section,hjk]
  have hsubk (a : Pos × Pos) : cut_star_section Z j k v w a k = (a.2,w) := by simp [cut_star_section]
  have herror : ‖F x - F y - (x-y)‖ ≤ (3/4 : ℝ)*D := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by simpa [F,cut_star_position,X,Y,hsubj,position] using hh₁,
      by simpa [F,cut_star_position,X,Y,hsubk,position] using hh₂⟩
  have htriangle := norm_sub_le (F x - F y) (F x - F y - (x-y))
  rw [sub_sub_cancel] at htriangle
  simp only [dist_eq_norm]
  change D ≤ _
  change D ≤ _ at htriangle
  linarith

end RieszChaos.ProofsB
