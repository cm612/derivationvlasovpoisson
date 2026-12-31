module
public import RieszChaos.ProofsB.Cut.PathPredicted
public import RieszChaos.ProofsB.Cut.PathBallistic

public import RieszChaos.ProofsB.Cut.TreePredictedIncrement
public import RieszChaos.ProofsB.Cut.ChartTrial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/- Arbitrarily small relative error, measured against the largest input
displacement. This version does not require a fixed root for each edge. -/
set_option maxHeartbeats 680000 in
theorem cut_path_forest_increment (D : CutTrial) (hf : SgcPath D.α D.T D.g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ Z ∈ cut_chart_good D s N, ∀ W ∈ cut_chart_good D s N,
    (∀ k, velocity (Z k) = velocity (W k)) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ k, ‖position (Z k) - position (W k)‖ ≤ δ) →
    ∀ i j : Fin N, i ≠ j → ∀ k, k = i ∨ k = j →
    ∀ u ∈ Icc 0 (signH D.row N),
    let P := fun A => position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u A)
    ‖P Z - P W - (position (Z k) - position (W k))‖ ≤ η*δ := by
  have hrow := D.hrow
  have he : (0:ℝ) < D.row.h ∧ (D.row.d:ℝ) < 1 := by
    generalize D.row = r at hrow ⊢
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  let p := predictionP D.row + 1
  have hp : 0 < p := by unfold p; linarith [predictionP_pos_s1 he.2]
  let c := (1/16 : ℝ) / p
  have hc : 0 < c := by unfold c; positivity
  have hcp : c*p ≤ 1/16 := by unfold c; rw [div_mul_cancel₀ _ hp.ne']
  obtain ⟨hrate,_⟩ := cut_repeat_chart_rates_zero D.row hrow
  obtain ⟨K,hK,hrem⟩ := cut_path_independent_remainder hf D.flow.characteristic hf.hT.le
  have hlim : Tendsto (fun N : ℕ => signH D.row N) atTop (𝓝 0) := by
    simpa only [signH,lengthScale,Function.comp_def] using
      (tendsto_rpow_neg_atTop he.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH D.row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  filter_upwards [cut_path_predicted_increment D.flow D.hα hf D.hχ hrow D.hd hc.le hcp hη,
    cut_swc_sgc_all_closeness_row D.flow D.hα hf D.hχ hrow D.hd,
    hrate.eventually (Iic_mem_nhds (show 0 < c*η/8 by positivity)),
    hlim'.eventually (Iic_mem_nhds (show 0 < η/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with N hinc hclose hsmall hlin hn
  intro s hs n hpos Z hz W hw hv δ hδ hd i j hij k hk u hu P
  let b := signBPrime D.row N
  let h := signH D.row N
  have hb : 0 < b := lengthScale_pos _ hn
  have hh : 0 < h := lengthScale_pos _ hn
  by_cases hnear : δ ≤ b*c
  · have hdn : δ/b ≤ c := (div_le_iff₀ hb).mpr (by simpa only [mul_comm] using hnear)
    have hinit (l : Fin N) : ‖position (Z l) - position (W l)‖ ≤ b * (δ/b) := by
      rw [mul_comm b,div_mul_cancel₀ _ hb.ne']
      exact hd l
    have H := hinc s hs n hpos i j hij Z W hz hw hv (δ/b) (by positivity) hdn hinit k hk u hu
    have H' := (div_le_iff₀ hb).mp ((position_norm_div_le_norm_scalePhase hb hh _).trans H)
    rw [mul_assoc,div_mul_cancel₀ _ hb.ne'] at H'
    exact H'
  let I := fun A : Config N => position (independentPath D.flow.Φ s u (A k))
  let q := (signB D.row N / b) * predictionTarget D.row N 0
  have hq : q ≤ c*η/8 := hsmall
  have hae (A : Config N) (hA : A ∈ cut_chart_good D s N) :
      ‖P A - I A‖ ≤ 2*q*b := by
    have H := ((hclose s hs n hpos i j A hij hA).1 k hk n le_rfl).1 u hu
    have hp' := (div_le_iff₀ hb).mp ((position_norm_div_le_norm_scalePhase hb hh _).trans H)
    have heq : predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u A =
        testedPath D.α D.χ D.row D.flow.Φ n s N i j k n u A := by
      rcases hk with rfl | rfl <;> simp [predictedPath,hij,hij.symm]
    unfold P
    rw [heq]
    unfold q
    rw [← mul_assoc 2]
    exact hp'
  let X := position (Z k) - position (W k)
  have hr : ‖I Z - I W - X‖ ≤ η/2 * δ := by
    have hr' := hrem s hs u ⟨hu.1,hu.2.trans (signH_le_one'' D.row hrow hn)⟩ (Z k) (W k)
    simp only [hv k,sub_self,norm_zero,mul_zero,smul_zero,add_zero,← mul_assoc] at hr'
    have hbound : K * u^2 ≤ η/2 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.1 hu.2 2) hK).trans hlin
    exact hr'.trans (mul_le_mul hbound (hd k) (norm_nonneg _) (by positivity))
  have hdiff : ‖P Z - P W - X‖ ≤ 2*q*b + 2*q*b + η/2*δ := by
    rw [show P Z - P W - X = (P Z - I Z - (P W - I W)) + (I Z - I W - X) by abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hae Z hz) (hae W hw))) hr)
  refine hdiff.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hq hb.le,
    mul_le_mul_of_nonneg_left (le_of_not_ge hnear) hη.le]

end RieszChaos.ProofsB
