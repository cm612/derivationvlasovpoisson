module

public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.S5.Local.S5LocalRateArith

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter Real
open scoped Topology

/-- On a same-velocity section, the independent position increment differs
from the initial position increment by at most half its norm. -/
theorem cut_tree_independent_position_increment {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hf : BaseProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ z z' : Phase, velocity z = velocity z' →
      ‖position (independentPath flow.Φ s u z) - position (independentPath flow.Φ s u z') -
        (position z - position z')‖ ≤ (1/2 : ℝ) * ‖position z - position z'‖ := by
  obtain ⟨K, hK, hrem⟩ := cut_tri_independent_remainder hf flow.characteristic hf.hT.le
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  filter_upwards [hlim'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  intro s hs u hu z z' hv
  have h := hrem s hs u ⟨hu.1, hu.2.trans (signH_le_one hrow hN)⟩ z z'
  simp only [hv, sub_self, smul_zero, add_zero, norm_zero, mul_zero] at h
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) hK).trans hsmall

/-- The actual background-dependent prediction on a one-row good event
propagates a coarse preimage bound from one endpoint to the other, when
both initial velocities and the predicted relative position agree. -/
theorem cut_tree_predicted_preimage_edge {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH row N), ∀ Z Z' : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
        PredictionGoodRow 1 α T f χ row flow s N Z' →
        velocity (Z i) = velocity (Z' i) → velocity (Z j) = velocity (Z' j) →
        let P := fun X k => position (predictedPath α χ row flow.Φ n s N i j k u X)
        P Z i - P Z j = P Z' i - P Z' j →
        ‖position (Z j) - position (Z' j)‖ ≤ 3 * ‖position (Z i) - position (Z' i)‖ +
          16 * signB row N * predictionTarget row N 0 := by
  filter_upwards [cut_tree_independent_position_increment flow hf row hrow,
    cut_repeat_predicted_closeness_row flow hα hf hχ hrow hd] with N hI hP
  intro s hs n hn i j hij u hu Z Z' hZ hZ' hvi hvj P heq
  let I := fun (X : Config N) k => position (independentPath flow.Φ s u (X k))
  let a := fun k => position (Z k) - position (Z' k)
  let x := fun k => I Z k - I Z' k
  have hdiff : ‖x i - x j‖ ≤ 8 * signB row N * predictionTarget row N 0 := by
    have he : x i - x j = ((I Z i - I Z j) - (P Z i - P Z j)) -
        ((I Z' i - I Z' j) - (P Z' i - P Z' j)) := by
      rw [← heq]
      dsimp [x]
      abel
    rw [he]
    have h₁ := (hP s hs n hn i j Z hij hZ u hu).1
    have h₂ := (hP s hs n hn i j Z' hij hZ' u hu).1
    exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  have hi := hI s hs u hu (Z i) (Z' i) hvi
  have hj := hI s hs u hu (Z j) (Z' j) hvj
  change ‖x i - a i‖ ≤ _ at hi
  change ‖x j - a j‖ ≤ _ at hj
  have ha : a j = a i + (x i - a i) - (x i - x j) - (x j - a j) := by abel
  have hb₁ : ‖a i + (x i - a i)‖ ≤ ‖a i‖ + (1/2 : ℝ) * ‖a i‖ :=
    (norm_add_le _ _).trans (add_le_add_right hi _)
  have hb₂ := (norm_sub_le (a i + (x i - a i)) (x i - x j)).trans (add_le_add hb₁ hdiff)
  have hb₃ := (norm_sub_le (a i + (x i - a i) - (x i - x j)) (x j - a j)).trans (add_le_add hb₂ hj)
  rw [← ha] at hb₃
  change ‖a j‖ ≤ 3 * ‖a i‖ + 16 * signB row N * predictionTarget row N 0
  linarith

end RieszChaos.ProofsB
