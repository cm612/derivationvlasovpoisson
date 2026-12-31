module

public import RieszChaos.ProofsB.SignCore.SgmC2Defs

/-! C2.2: the good set of the varied marks is bounded. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

theorem sgmc2b_norm_le_bracket (z : Phase) : ‖z‖ ≤ japaneseBracket z := by
  rw [Prod.norm_def]
  unfold japaneseBracket phaseNormSq
  apply max_le
  · have h := Real.abs_le_sqrt (x := ‖z.1‖) (y := 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
      (by nlinarith [sq_nonneg ‖z.2‖])
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  · have h := Real.abs_le_sqrt (x := ‖z.2‖) (y := 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
      (by nlinarith [sq_nonneg ‖z.1‖])
    rwa [abs_of_nonneg (norm_nonneg _)] at h

theorem sgmc2b_coord {r : ℕ} (x : SgmX r) (e : Fin r) (a : SgmK) :
    x (e, a) = phaseCoordB a (sgmPt x e) := by
  unfold sgmPt
  rw [phaseCoordB_apply]
  rw [phaseBasis.repr_sum_self (fun a' => x (e, a'))]

theorem sgmc2b_pos (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    0 < signBPrime D.row N ∧ 0 < signH D.row N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  unfold signBPrime signH lengthScale
  exact ⟨Real.rpow_pos_of_pos hN' _, Real.rpow_pos_of_pos hN' _⟩

/-- A bounded set of varied marks: the scaled coordinates are bounded by the sizes of the
unscaled points. -/
theorem sgmc2b_bdd_of {r : ℕ} (S : Set (SgmX r)) (b h R : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hR : 0 ≤ R) (hS : ∀ x ∈ S, ∀ e : Fin r,
      ‖unscalePhase b h (sgmPt x e)‖ ≤ R) : Bornology.IsBounded S := by
  have hM : ∀ a : SgmK, 0 ≤ ‖(phaseCoordB a).comp (scalePhaseCLM b h)‖ :=
    fun a => norm_nonneg _
  have hC0 : 0 ≤ ∑ c : Fin r × SgmK, ‖(phaseCoordB c.2).comp (scalePhaseCLM b h)‖ * R :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hM _) hR
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ c : Fin r × SgmK, ‖(phaseCoordB c.2).comp (scalePhaseCLM b h)‖ * R, fun x hx => ?_⟩
  rw [pi_norm_le_iff_of_nonneg hC0]
  rintro ⟨e, a⟩
  have hsc : sgmPt x e = scalePhaseCLM b h (unscalePhase b h (sgmPt x e)) := by
    rw [scalePhaseCLM_apply]
    exact (scalePhase_unscalePhase hb.ne' hh.ne' _).symm
  have h2 : |x (e, a)| = ‖(phaseCoordB a).comp (scalePhaseCLM b h) (unscalePhase b h (sgmPt x e))‖ := by
    rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    exact congrArg abs ((sgmc2b_coord x e a).trans (congrArg (phaseCoordB a) hsc))
  have h1 := ContinuousLinearMap.le_opNorm ((phaseCoordB a).comp (scalePhaseCLM b h))
    (unscalePhase b h (sgmPt x e))
  have hle : |x (e, a)| ≤ ‖(phaseCoordB a).comp (scalePhaseCLM b h)‖ * R := by
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_left (hS x hx e) (norm_nonneg _))
  rw [Real.norm_eq_abs]
  refine hle.trans ?_
  have hnn : ∀ c ∈ (Finset.univ : Finset (Fin r × SgmK)),
      0 ≤ ‖(phaseCoordB c.2).comp (scalePhaseCLM b h)‖ * R :=
    fun c _ => mul_nonneg (hM _) hR
  have hmem : ((e, a) : Fin r × SgmK) ∈ (Finset.univ : Finset (Fin r × SgmK)) :=
    Finset.mem_univ _
  have hsum := Finset.single_le_sum hnn hmem
  exact hsum

/-- C2.2 The good set of the varied marks is bounded. -/
theorem sgmc2_bdd {D : CutTrial} {r N₀ : ℕ} (δ₀ : ℝ) (p : SgmPar D r N₀) :
    Bornology.IsBounded (sgmGset δ₀ p) := by
  obtain ⟨hb, hh⟩ := sgmc2b_pos D p.hN.2
  have hR : 0 ≤ (p.N : ℝ) ^ δ₀ / 2 :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_two
  refine sgmc2b_bdd_of (sgmGset δ₀ p) (signBPrime D.row p.N) (signH D.row p.N)
    ((p.N : ℝ) ^ δ₀ / 2) hb hh hR ?_
  intro x hx e
  have hx2 : sgmZ p x ∈ sgmGood D p.N p.s δ₀ := hx
  have hB : ∀ i, japaneseBracket (sgmZ p x i) < (p.N : ℝ) ^ δ₀ / 2 := hx2.2
  have hZi : sgmZ p x (sgaRight (p.blocks e)) =
      unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmPt x e) :=
    sgaConfig_right D.row p.blocks p.disj p.Z (sgmPt x) e
  have hbr := hB (sgaRight (p.blocks e))
  rw [hZi] at hbr
  exact (sgmc2b_norm_le_bracket _).trans hbr.le

end RieszChaos.ProofsB
