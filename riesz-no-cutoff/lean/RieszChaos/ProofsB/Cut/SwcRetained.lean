module

public import RieszChaos.ProofsB.Cut.SwcSoft
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S11
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Applying the fixed-mark force estimate at both retained endpoints gives
the unweighted and mutual-force-weighted support-row integrals. -/
theorem cut_swc_retained_soft (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      ∀ l k q : Fin N, l ≠ k → l ≠ q → k ≠ q →
      ∀ W : Phase × Phase → ℝ≥0∞, Measurable W →
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) := W (Z l,Z k)
      let F (Z : Config N) := ENNReal.ofReal
        (‖predictionDeltaNoJ D.α D.g s N q Z l‖ + ‖predictionDeltaNoJ D.α D.g s N q Z k‖)
      let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel D.α (position (Z l)-position (Z k))‖
      (∫⁻ Z, G Z * F Z ∂ρ) ≤ 2 * (ENNReal.ofReal (C * (N : ℝ)^(-(1+(D.row.d : ℝ))/3)) *
        (∫⁻ Z, G Z ∂ρ) + (N : ℝ≥0∞)⁻¹ * (∫⁻ Z, G Z * K Z ∂ρ)) := by
  obtain ⟨C,hC,H⟩ := cut_swc_soft_product D.hα (predictionRow_d_nonneg D.hrow)
    (predictionRow_d_lt_half D.hrow) (show D.α ≤ 2-(D.row.d : ℝ) by linarith [D.hd]) hf D.frame
  refine ⟨C,hC,?_⟩
  intro N hN s hs l k q hlk hlq hkq W hW ρ G F K
  let R := productLaw D.g s N
  have hρ : ρ = R := by unfold ρ R; rw [hF N]
  rw [hρ]
  have H₁ := H s hs N hN l q k hlq hlk hkq.symm W hW
  have H₂ := H s hs N hN k q l hkq hlk.symm hlq.symm (fun p => W (p.2,p.1))
    (hW.comp measurable_swap)
  let L (Z : Config N) := ENNReal.ofReal ‖predictionDeltaNoJ D.α D.g s N q Z l‖
  let M (Z : Config N) := ENNReal.ofReal ‖predictionDeltaNoJ D.α D.g s N q Z k‖
  let J (Z : Config N) := ENNReal.ofReal (C * (N : ℝ)^(-(1+(D.row.d : ℝ))/3) +
    ‖rieszKernel D.α (position (Z l)-position (Z k))‖ / (N : ℝ))
  have hG : Measurable G := hW.comp ((measurable_pi_apply l).prodMk (measurable_pi_apply k))
  have hL : Measurable L := (m2_measurable_predictionDeltaNoJ_norm hf hs N q l).ennreal_ofReal
  have hK : Measurable K := ((measurable_rieszKernel D.α).comp
    ((measurable_pi_apply l).fst.sub (measurable_pi_apply k).fst)).norm.ennreal_ofReal
  change (∫⁻ Z, G Z * L Z ∂R) ≤ ∫⁻ Z, G Z * J Z ∂R at H₁
  have hsym (Z : Config N) : ‖rieszKernel D.α (position (Z k)-position (Z l))‖ =
      ‖rieszKernel D.α (position (Z l)-position (Z k))‖ := by
    rw [show position (Z k)-position (Z l) = -(position (Z l)-position (Z k)) by abel,
      rieszKernel_neg,norm_neg]
  dsimp only at H₂
  simp_rw [hsym] at H₂
  change (∫⁻ Z, G Z * M Z ∂R) ≤ ∫⁻ Z, G Z * J Z ∂R at H₂
  have hFn (Z : Config N) : G Z * F Z = G Z * L Z + G Z * M Z := by
    unfold F L M
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), mul_add]
  simp_rw [hFn]
  rw [lintegral_add_left (show Measurable (fun Z => G Z * L Z) from hG.mul hL)]
  have hJn (Z : Config N) : G Z * J Z =
      ENNReal.ofReal (C * (N : ℝ)^(-(1+(D.row.d : ℝ))/3)) * G Z +
        (N : ℝ≥0∞)⁻¹ * (G Z * K Z) := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
    unfold J K
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      show ‖rieszKernel D.α (position (Z l)-position (Z k))‖ / (N : ℝ) =
        ‖rieszKernel D.α (position (Z l)-position (Z k))‖ * (N : ℝ)⁻¹ from div_eq_mul_inv _ _,
      ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_inv_of_pos hN',
      ENNReal.ofReal_natCast, mul_add]
    ac_rfl
  simp_rw [hJn] at H₁ H₂
  have hCG : Measurable (fun Z => ENNReal.ofReal
      (C * (N : ℝ)^(-(1+(D.row.d : ℝ))/3)) * G Z) := measurable_const.mul hG
  have hGK : Measurable (fun Z => G Z * K Z) := hG.mul hK
  rw [lintegral_add_left hCG, lintegral_const_mul _ hG, lintegral_const_mul _ hGK] at H₁ H₂
  exact (add_le_add H₁ H₂).trans_eq (two_mul _).symm

end RieszChaos.ProofsB
