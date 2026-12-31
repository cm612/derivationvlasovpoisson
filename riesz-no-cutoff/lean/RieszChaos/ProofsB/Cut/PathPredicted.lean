module
public import RieszChaos.ProofsB.Cut.SwcSgcCloseness
public import RieszChaos.ProofsB.Cut.PathRelative

public import RieszChaos.ProofsB.Cut.TreeBackgroundIncrement
public import RieszChaos.ProofsB.Cut.TreeTestedIncrement
public import RieszChaos.ProofsB.Cut.TreeDerivativeScale
public import RieszChaos.ProofsB.Cut.RepRowChartScales

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

/-- The scaled correction to the free position increment of the actual
predictor is as small as prescribed for two nearby good configurations
with identical velocities. All initial positions may vary. -/
theorem cut_path_predicted_increment {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    {c η : ℝ} (hc : 0 ≤ c) (hcsmall : c * (predictionP row + 1) ≤ 1/16) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ Z W : Config N,
      PredictionGoodRow 1 α T f χ row flow s N Z → PredictionGoodRow 1 α T f χ row flow s N W →
      (∀ k, velocity (Z k) = velocity (W k)) →
      ∀ d : ℝ, 0 ≤ d → d ≤ c → (∀ k, ‖position (Z k) - position (W k)‖ ≤ signBPrime row N * d) →
      ∀ k, (k = i ∨ k = j) → ∀ u ∈ Icc 0 (signH row N),
        let P := fun X => predictedPath α χ row flow.Φ n s N i j k u X
        ‖scalePhase (signBPrime row N) (signH row N) (P Z - P W - (Z k - W k))‖ ≤ η*d := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let C := forceOrderOneMajorant α χ hχ row
  have hC : 0 ≤ C := forceOrderOneMajorant_nonneg hα hχ row hd
  have hsmall := cut_tree_eventually_derivative_margin row hrow (54*C) (648*C^2) hη
  have hlim := (tendsto_predictionTarget_zero_zero row hrow).const_mul (9*C)
  rw [mul_zero] at hlim
  filter_upwards [cut_swc_sgc_all_closeness_row flow hα hf hχ hrow hdα,
    cut_path_independent_lip flow hf row hrow, cut_repeat_chart_update_radii row hrow hc hcsmall,
    hsmall, hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    eventually_ge_atTop (1 : ℕ)] with N hAll hInd hr hmarg hsmall hN
  intro s hs n hn i j hij Z W hZ hW hv d hd₀ hdc hdx k hk u hu P
  let b := signBPrime row N
  let h := signH row N
  let T₀ := predictionTarget row N 0
  let T₁ := predictionTarget row N 1
  let Q₀ := orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  let Q₁ := orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN
  let Q : ∀ a : Fin 2, PredictionScaledForceDerivInput α χ row N (predictionRadii row N a) 1 :=
    fun a => if h₀ : a = 0 then h₀ ▸ (show PredictionScaledForceDerivInput α χ row N
      (predictionRadii row N 0) 1 from Q₀)
      else have h₁ : a = 1 := by omega
           h₁ ▸ (show PredictionScaledForceDerivInput α χ row N (predictionRadii row N 1) 1 from Q₁)
  have hQ₀ : (Q 0).C 1 = C := by
    change Q₀.C 1 = C
    exact (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).1
  have hQ₁ : (Q 1).C 1 = C := by
    have heq : Q 1 = Q₁ := by simp [Q]; rfl
    rw [heq]
    exact (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).2
  let e := 2 * (signB row N / b) * T₀
  let E := 2*T₁
  let G := (2 + 4*(9*C*T₁))*d
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hT₀ : 0 ≤ T₀ := (predictionTarget_pos row hrow hN 0).le
  have hT₁ : 0 ≤ T₁ := (predictionTarget_pos row hrow hN 1).le
  have he : 0 ≤ e := by
    dsimp [e]
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (signB_pos' row hN).le hb.le)) hT₀
  have hE : 0 ≤ E := mul_nonneg (by norm_num) hT₁
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hnorm (m : Fin N) : ‖position (Z m) - position (W m)‖ / b ≤ d := by
    apply (div_le_iff₀ hb).2
    simpa only [mul_comm] using hdx m
  have hinit (m : Fin N) : ‖scalePhase b h (Z m - W m)‖ ≤ d := by
    rw [norm_scalePhase_eq hb hh]
    change max (‖position (Z m) - position (W m)‖ / b)
      (h / b * ‖velocity (Z m) - velocity (W m)‖) ≤ d
    rw [hv m, sub_self, norm_zero, mul_zero]
    exact max_le (hnorm m) hd₀
  have hInd' (m : Fin N) (r : ℝ) (hr : r ∈ Icc 0 h) :
      ‖scalePhase b h (independentPath flow.Φ s r (Z m) - independentPath flow.Φ s r (W m))‖ ≤ 2*d :=
    (hInd s hs r hr (Z m) (W m) (hv m)).trans (mul_le_mul_of_nonneg_left (hnorm m) (by norm_num))
  have hGood (X : Config N) (hX : X ∈ ({Z,W} : Set (Config N))) :
      PredictionGoodRow 1 α T f χ row flow s N X := by
    simp only [mem_insert_iff, mem_singleton_iff] at hX
    rcases hX with rfl | rfl <;> assumption
  have hr0 : b * (2*e+4*c) * (predictionP row + 1) ≤ b / 2 := by
    convert hr.1 using 1 <;> dsimp [b,e,T₀] <;> ring
  have hr1 : b * (2*e+4*c+2*E) * (predictionP row + 1) ≤ signB row N / 2 := by
    convert hr.2 using 1 <;> dsimp [b,e,E,T₀,T₁] <;> ring
  have hp : 0 ≤ predictionP row + 1 := by linarith [predictionP_pos_s1 hd]
  have hrad (l : Fin 2) : b * (2*e+4*c) * (predictionP row + 1) ≤ predictionRadii row N l / 2 := by
    fin_cases l
    · change _ ≤ predictionRadii row N 0 / 2
      rw [predictionRadii_zero]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hb.le) hp).trans hr1
    · change _ ≤ predictionRadii row N 1 / 2
      rwa [predictionRadii_one]
  have hradTest : b * (e+E+4*c) * (predictionP row + 1) ≤ signB row N / 2 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hb.le) hp).trans hr1
  have hQ₀' : Q₀.C 1 = C := hQ₀
  have hsmall' : 9 * Q₀.C 1 * T₀ ≤ 1/4 := by rw [hQ₀']; exact hsmall
  have hbg := cut_tree_background_increment flow hχ hrow hd hN hs hZ n hn i j Q he hc hd₀ hdc hv
    hinit hInd' (fun X hX t ht m =>
      ⟨((hAll s hs n hn i j X hij (hGood X hX)).2.1 t ht).2 m,
        ((hAll s hs n hn i j X hij (hGood X hX)).2.1 t ht).1 m⟩)
    hrad
    (by simpa only [hQ₀] using hsmall)
  have hbg' : ∀ m r, r ∈ Icc 0 h → ‖scalePhase b h
      (backgroundPath α χ row flow.Φ n s N i j n m r Z -
        backgroundPath α χ row flow.Φ n s N i j n m r W)‖ ≤ G := by simpa [hQ₁, G, T₁] using hbg
  have htest (a o : Fin N) (ha : a = i ∨ a = j) (ho : o = i ∨ o = j) (hao : a ≠ o) :=
    cut_tree_tested_increment flow hχ hrow hd hN hs hZ n hn i j a o ha ho hao Q₀ he hE hc hd₀ hdc hG
      (hv a) (hinit a) hInd' (fun X hX t ht =>
        ⟨((hAll s hs n hn i j X hij (hGood X hX)).1 a ha t ht).2,
          ((hAll s hs n hn i j X hij (hGood X hX)).1 a ha t ht).1⟩)
      (fun X hX m => ⟨(hAll s hs n hn i j X hij (hGood X hX)).2.2.2 m,
        (hAll s hs n hn i j X hij (hGood X hX)).2.2.1 m⟩)
      hbg' hradTest hsmall'
  have hbounds : ‖scalePhase b h (P Z - P W - (Z k - W k))‖ ≤ 9 * Q₀.C 1 * T₀ * (2*d+2*G) := by
    rcases hk with hk | hk
    · subst k
      simpa [P, predictedPath, hij] using htest i j (Or.inl rfl) (Or.inr rfl) hij u hu
    · subst k
      simpa [P, predictedPath, hij, hij.symm] using htest j i (Or.inr rfl) (Or.inl rfl) hij.symm u hu
  refine hbounds.trans ?_
  change predictionTarget row N 0 * (54*C + 648*C^2*predictionTarget row N 1) < η at hmarg
  calc
    _ = (T₀ * (54*C + 648*C^2*T₁)) * d := by
      change Q₀.C 1 = C at hQ₀
      rw [hQ₀]
      dsimp [G]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmarg.le hd₀

end RieszChaos.ProofsB
