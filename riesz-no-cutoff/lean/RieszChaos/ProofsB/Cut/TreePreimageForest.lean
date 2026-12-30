module

public import RieszChaos.ProofsB.Cut.TreePreimage

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter Real
open scoped Topology

/-- Propagate a coarse bound through a rooted forest. Depth zero vertices
are fixed and every positive-depth vertex has a parent at smaller depth. -/
theorem cut_tree_preimage_depth {ι : Type*} (depth : ι → ℕ) (parent : ι → ι)
    (x : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hroot : ∀ i, depth i = 0 → x i = 0)
    (hdepth : ∀ i, 0 < depth i → depth (parent i) < depth i)
    (hstep : ∀ i, 0 < depth i → x i ≤ 3 * x (parent i) + ε) :
    ∀ i, x i ≤ (4 : ℝ) ^ depth i * ε := by
  have h (d : ℕ) : ∀ i, depth i = d → x i ≤ (4 : ℝ)^d * ε := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simpa [hroot i hi] using hε
      · have hi0 : 0 < depth i := hi ▸ hd
        have hp := hdepth i hi0
        have hs := ih (depth (parent i)) (hi ▸ hp) (parent i) rfl
        have hpow : (4 : ℝ) ^ (depth (parent i) + 1) ≤ 4 ^ d :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hone : (1 : ℝ) ≤ 4 ^ depth (parent i) := one_le_pow₀ (by norm_num)
        calc
          _ ≤ 3 * x (parent i) + ε := hstep i hi0
          _ ≤ 3 * ((4 : ℝ) ^ depth (parent i) * ε) + ε := by gcongr
          _ ≤ (4 : ℝ) ^ (depth (parent i) + 1) * ε := by
            rw [pow_succ]
            nlinarith [mul_le_mul_of_nonneg_right hone hε]
          _ ≤ _ := mul_le_mul_of_nonneg_right hpow hε
  exact fun i => h (depth i) i rfl

/-- The depth-dependent constant is absorbed by the gap between the
prediction comparison scale and the chart neighbourhood radius. -/
theorem cut_tree_preimage_scale (row : ScalesRow) (hrow : IsSignScaleRow row) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (4 : ℝ)^D * (16 * signB row N * predictionTarget row N 0) ≤ signBPrime row N := by
  let e : ℝ := -(row.b : ℝ) - predictionA0 row + predictionKappa + (row.bPrime : ℝ)
  have he : e < 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [e, predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => ((4 : ℝ)^D * 16) * (N : ℝ) ^ e) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg, mul_zero] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((4 : ℝ)^D * 16)
  have hsmall := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have heq : (N : ℝ) ^ e * signBPrime row N = signB row N * predictionTarget row N 0 := by
    simp only [signBPrime, signB, lengthScale, predictionTarget, ite_true]
    rw [← Real.rpow_add hN', ← Real.rpow_add hN']
    congr 1
    dsimp [e]
    ring
  have h := mul_le_mul_of_nonneg_right hN.le (signBPrime_pos' row hN1).le
  simpa only [mul_assoc, heq, one_mul] using h

/-- Matching all retained predicted relative positions forces two good
configurations into one joint spatial chart neighbourhood. -/
theorem cut_tree_predicted_preimage_forest {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (depth : Fin N → ℕ) (parent : Fin N → Fin N) (u : Fin N → ℝ),
        (∀ j, depth j ≤ D) → (∀ j, 0 < depth j → depth (parent j) < depth j) →
        (∀ j, u j ∈ Icc 0 (signH row N)) → ∀ Z Z' : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
        PredictionGoodRow 1 α T f χ row flow s N Z' →
        (∀ j, depth j = 0 → Z j = Z' j) → (∀ j, velocity (Z j) = velocity (Z' j)) →
        let P := fun X j k => position (predictedPath α χ row flow.Φ n s N (parent j) j k (u j) X)
        (∀ j, 0 < depth j → P Z j (parent j) - P Z j j = P Z' j (parent j) - P Z' j j) →
        ∀ j, ‖position (Z j) - position (Z' j)‖ ≤ signBPrime row N := by
  filter_upwards [cut_tree_predicted_preimage_edge flow hα hf hχ row hrow hd,
    cut_tree_preimage_scale row hrow D, eventually_ge_atTop (1 : ℕ)] with N hedge hscale hN
  intro s hs n hn depth parent u hD hdepth hu Z Z' hZ hZ' hroot hv P hP j
  let E := 16 * signB row N * predictionTarget row N 0
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (mul_nonneg (by norm_num) (signB_pos' row hN).le)
      (predictionTarget_pos row hrow hN 0).le
  have h := cut_tree_preimage_depth depth parent (fun i => ‖position (Z i) - position (Z' i)‖)
    hE (fun i hi => by rw [hroot i hi, sub_self, norm_zero]) hdepth
    (fun i hi => hedge s hs n hn (parent i) i (fun he => by simpa [he] using hdepth i hi)
      (u i) (hu i) Z Z' hZ hZ' (hv _) (hv _) (hP i hi)) j
  exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hD j)) hE).trans hscale)

end RieszChaos.ProofsB
