module

public import RieszChaos.ProofsB.ZeroSub.Zsp6B3

/-! # zsp_6, part B4: integrability of the pair terms along the level-`N` density, from the
hypotheses `ZsbFamily`, `ZspBasic`, `ZsbRegular`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Pointwise bound of the regularised linearised kernel by the regularised field bound. -/
theorem zsp6_reg_lin_norm_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {g : ℝ → Phase → ℝ} {t : ℝ} {Cs Cr lam : ℝ}
    (hsc : ∀ z : Phase, ‖velocityScore g t z‖ ≤ Cs * g t z ^ (-lam))
    (hEr : ∀ x : Pos, ‖regularisedRieszField α χ R g t x‖ ≤ Cr) (hCs : 0 ≤ Cs)
    (hg0 : ∀ z, 0 ≤ g t z) (u z' : Phase) :
    ‖regularisedLinearisedKernel α χ R g t u z'‖ ≤
      Cs * g t u ^ (-lam) * (‖rieszKernel α (position u - position z')‖ + Cr) := by
  unfold regularisedLinearisedKernel regularisedForceKernel
  have hi := norm_inner_le_norm (𝕜 := ℝ) (velocityScore g t u)
    (regularisedKernel α χ R (position u - position z') -
      regularisedRieszField α χ R g t (position u))
  have hn : ‖regularisedKernel α χ R (position u - position z') -
      regularisedRieszField α χ R g t (position u)‖ ≤
      ‖rieszKernel α (position u - position z')‖ + Cr :=
    (norm_sub_le _ _).trans (add_le_add (zsp6_regKernel_norm_le hχ hR _) (hEr _))
  calc ‖inner ℝ (velocityScore g t u) (regularisedKernel α χ R (position u - position z') -
        regularisedRieszField α χ R g t (position u))‖
      ≤ ‖velocityScore g t u‖ * ‖regularisedKernel α χ R (position u - position z') -
          regularisedRieszField α χ R g t (position u)‖ := hi
    _ ≤ Cs * g t u ^ (-lam) * (‖rieszKernel α (position u - position z')‖ + Cr) :=
        mul_le_mul (hsc u) hn (norm_nonneg _) (mul_nonneg hCs (Real.rpow_nonneg (hg0 u) _))

/-- The supremum of the spatial density, from the uniform decay of `g`. -/
theorem zsp6_density_sup {g : ℝ → Phase → ℝ} {t : ℝ} {A : ℝ} (hnn : ∀ z, 0 ≤ g t z)
    (hdec : ∀ z : Phase, (1 + ‖z‖) ^ (4 : ℕ) * g t z ≤ A) (y : Pos) :
    spatialDensity g t y ≤ A * ∫ v : Pos, (1 + ‖v‖) ^ (-(4 : ℝ)) := by
  unfold spatialDensity
  have hint : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) := by
    have hfin : (Module.finrank ℝ Pos : ℝ) < 4 := by
      have : Module.finrank ℝ Pos = 3 := by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
        rw [finrank_euclideanSpace]; simp
      rw [this]; norm_num
    exact integrable_one_add_norm hfin
  have hpt : ∀ v : Pos, g t (y, v) ≤ A * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
    intro v
    have h := hdec (y, v)
    have hv : ‖v‖ ≤ ‖((y, v) : Phase)‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    have hpos : (0 : ℝ) < 1 + ‖v‖ := by positivity
    have hr : (1 + ‖v‖) ^ (-(4 : ℝ)) = ((1 + ‖v‖) ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hpos.le]; norm_cast
    have hle : (1 + ‖v‖) ^ (4 : ℕ) ≤ (1 + ‖((y, v) : Phase)‖) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hpos.le (by linarith) 4
    have hpos4 : (0 : ℝ) < (1 + ‖v‖) ^ (4 : ℕ) := pow_pos hpos 4
    have hg := hnn (y, v)
    have hgoal : g t (y, v) ≤ A / (1 + ‖v‖) ^ (4 : ℕ) := by
      rw [le_div_iff₀ hpos4]
      calc g t (y, v) * (1 + ‖v‖) ^ (4 : ℕ) ≤ g t (y, v) * (1 + ‖((y, v) : Phase)‖) ^ (4 : ℕ) :=
            mul_le_mul_of_nonneg_left hle hg
        _ = (1 + ‖((y, v) : Phase)‖) ^ (4 : ℕ) * g t (y, v) := mul_comm _ _
        _ ≤ A := h
    rw [hr, ← div_eq_mul_inv]
    exact hgoal
  have hA : 0 ≤ A := by
    have h := hdec 0
    have h0 := hnn 0
    have : (0:ℝ) ≤ (1 + ‖(0:Phase)‖) ^ (4:ℕ) * g t 0 := mul_nonneg (by positivity) h0
    linarith
  have hmono : ∫ v : Pos, g t (y, v) ≤ ∫ v : Pos, A * (1 + ‖v‖) ^ (-(4 : ℝ)) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => hnn _)
      (hint.const_mul A) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hmono
  exact hmono

end RieszChaos.ProofsB
