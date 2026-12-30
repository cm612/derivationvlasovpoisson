module

public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.Cut.RepRowChartPreimage

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter S7
open scoped Topology

/-- Equal predicted positions at a fixed velocity on the one-row good
fibre force the two initial positions into the same chart neighbourhood. -/
theorem cut_repeat_predicted_preimages_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → ∀ u ∈ Icc 0 (signH row N),
        let G := {z : Phase | PredictionGoodRow 1 α T f χ row flow s N (Function.update Z j z)}
        let X := fiberX α χ row flow n s N i j u Z
        ∀ z ∈ G, ∀ z' ∈ G, velocity z = velocity z' → X z = X z' →
          ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * signBPrime row N := by
  obtain ⟨K, hK, hrem⟩ := cut_tri_independent_remainder hf flow.characteristic hf.hT.le
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  let e : ℝ := -(row.b : ℝ) - predictionA0 row + predictionKappa + (row.bPrime : ℝ)
  have he : e < 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [e, predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hlimE : Tendsto (fun N : ℕ => 32 * (N : ℝ) ^ e) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg, mul_zero] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (32 : ℝ)
  filter_upwards [cut_repeat_predicted_closeness_row flow hα hf hχ hrow hd,
    hlim'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlimE.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℕ)] with N hclose hsmall hE hN
  intro s hs n hn i j Z hij u hu G X
  let ε := 4 * signB row N * predictionTarget row N 0
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 4 * ε ≤ signBPrime row N / 2 := by
    have heq : (N : ℝ) ^ e * signBPrime row N =
        signB row N * predictionTarget row N 0 := by
      simp only [signBPrime, signB, lengthScale, predictionTarget, ite_true]
      rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
      congr 1
      dsimp [e]
      ring
    have hm := mul_le_mul_of_nonneg_right (show 32 * (N : ℝ) ^ e ≤ 1 from hE)
      (signBPrime_pos' row hN).le
    rw [mul_assoc, heq, one_mul] at hm
    dsimp [ε]
    linarith
  let p := fiberTarget α χ row flow n s N i j u Z
  let I := fun z => position (independentPath flow.Φ s u z)
  let pI := I (Z i)
  let X' := fun z => X z - p
  let I' := fun z => I z - pI
  have hcmp (z : Phase) (hz : z ∈ G) : ‖X' z - I' z‖ ≤ ε := by
    have hc := (hclose s hs n hn i j (Function.update Z j z) hij hz u hu).1
    dsimp only at hc
    rw [Function.update_of_ne hij, Function.update_self] at hc
    have htar : position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) = p :=
      fiberTarget_eq hij u Z z
    rw [htar] at hc
    convert hc using 1
    dsimp [X', I', pI, I, X, fiberX, predictedPos]
    abel_nf
  have hcoercive (z z' : Phase) (hv : velocity z = velocity z') :
      ‖position z - position z'‖ / 2 ≤ ‖I' z - I' z'‖ := by
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (signH_le_one hrow hN)⟩
    have hc := hrem s hs u hu1 z z'
    simp only [hv, sub_self, smul_zero, add_zero, norm_zero, mul_zero] at hc
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) hK
    have hb := mul_le_mul_of_nonneg_right
      (hmul.trans (show K * signH row N ^ 2 ≤ 1 / 2 from hsmall))
      (norm_nonneg (position z - position z'))
    have hdiff := norm_sub_norm_le (position z - position z') (I z - I z')
    rw [norm_sub_rev (position z - position z') (I z - I z')] at hdiff
    have heq : I' z - I' z' = I z - I z' := by dsimp [I']; abel
    rw [heq]
    change ‖(I z - I z') - (position z - position z')‖ ≤ _ at hc
    nlinarith only [hdiff, hc, hb]
  intro z hz z' hz' hv hx
  exact cut_repeat_chart_preimages_close hε hcmp hcoercive z hz z' hz' hv
    (congrArg (fun x => x - p) hx)

end RieszChaos.ProofsB
