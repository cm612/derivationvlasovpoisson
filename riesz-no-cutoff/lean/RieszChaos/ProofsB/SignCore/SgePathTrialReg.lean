module
public import RieszChaos.ProofsB.SignCore.SgePathIndependentCap
public import RieszChaos.ProofsB.SignCore.SgePathIterateReg
public import RieszChaos.ProofsB.SignCore.SgeForceInput
public import RieszChaos.ProofsB.Cut.PathTrial

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- All-mark time jets of the actual finite predictor for a general trial.
The clamped characteristic is that of the generating profile. -/
theorem sge_path_trial_reg (D : CutTrial) {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (n : ℕ) (i j : Fin N)
    (F : ∀ e : SgePathStep, PredictionScaledForceDerivInput D.α D.χ D.row N (e.radius D.row N) J) :
    (∀ t p, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun x u => sgePathCoordinates D.row (backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t p) u x)
      J (signH D.row N) R) ∧
    (∀ t p, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun x u => sgePathCoordinates D.row (testedPath D.α D.χ D.row D.flow.Φ n s N i j p t) u x)
      J (signH D.row N) R) := by
  have hd : (D.row.d : ℝ) < 1 := by
    obtain h | h := D.hrow <;> rw [h] <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨hc, ht⟩ := sge_path_characteristic_jets D.hα (cut_path_trial D) D.flow D.clamped J hJ
  have hb := signBPrime_pos' D.row hN
  have hh := signH_le_one' D.row D.hrow hN
  let I := scaledPathDerivInput_independent_of_regularity D.flow.characteristic hc hs hb hb hh
  exact sge_path_iterates_reg D.flow.characteristic D.hα D.hχ D.hrow hd hN hs D.hT.le i j F
    (fun p => sge_path_independent_cap hc ht p hs hh I hN)

/-- Smoothness of the tested paths in all scaled initial marks. -/
theorem sge_path_trial_smooth (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    {s u : ℝ} (hs : s ∈ Icc 0 D.T) (hu : u ∈ Icc 0 (signH D.row N))
    (n : ℕ) (i j p : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞)
      (sgePathCoordinates D.row (testedPath D.α D.χ D.row D.flow.Φ n s N i j p n) u) := by
  rw [contDiff_infty]
  intro m
  let J := max m 1
  have hJ : 1 ≤ J := le_max_right _ _
  have hm : (m : WithTop ℕ∞) ≤ (J : WithTop ℕ∞) := by
    exact_mod_cast (le_max_left m 1)
  have hd : (D.row.d : ℝ) < 1 := by
    obtain h | h := D.hrow <;> rw [h] <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨C, _, hF⟩ := sge_force_input D.hα D.hχ D.row D.hrow hd D.hd
  have hF' (e : SgePathStep) : ∃ F : PredictionScaledForceDerivInput D.α D.χ D.row N (e.radius D.row N) J,
      F.C = C := by
    have hle := signBPrime_le_signB_le_signH D.row D.hrow hN
    apply hF hN
    · cases e <;> first | exact signB_pos' D.row hN | exact signBPrime_pos' D.row hN
    · cases e <;> first | exact hle.2 | exact hle.1.trans hle.2
  choose F _ using hF'
  obtain ⟨R, _, hreg⟩ := (sge_path_trial_reg D hN hJ hs n i j F).2 n p
  exact (hreg.smooth u hu).of_le hm

#print axioms sge_path_trial_reg
#print axioms sge_path_trial_smooth

end RieszChaos.ProofsB
