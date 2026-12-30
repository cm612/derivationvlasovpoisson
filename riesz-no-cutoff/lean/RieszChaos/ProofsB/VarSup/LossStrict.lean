module

public import RieszChaos.ProofsB.VarSup.LossCovariance
public import RieszChaos.ProofsB.VarSup.LossShells
public import RieszChaos.ProofsB.VarSup.LossFull
public import RieszChaos.Infra.Asymptotics

/-! # Strict loss of independence throughout the subcritical range
(TeX 734–825) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- Every positive time has nonidentity centred covariance for the
whole interval of exponents between one and two. -/
theorem varSup_loss_subcritical {α T : ℝ} {f : ℝ → Phase → ℝ}
    (ha : 1 < α ∧ α < 2) (hf : BaseProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    centredSigmaOperator D t (mem_profileTimeInterval_of_mem_processTimeInterval
      ⟨ht.1.le,ht.2⟩) ≠ 1 := by
  obtain ⟨C,hC,hrow⟩ := varSup_loss_shells hf D.frame ha
  have hα : IsRieszExponent α := ⟨ha.1, ha.2.trans (by norm_num)⟩
  intro h
  exact varSup_loss_of_rows hf hα D ht hC hrow
    (varSup_sigma_eq_one_of_centredSigma_eq_one hf D _ h)

/-- Specialization to the hypotheses in the covariance theorem. -/
theorem varSup_strict_loss_of_independence {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    centredSigmaOperator D t (mem_profileTimeInterval_of_mem_processTimeInterval ⟨ht.1.le, ht.2⟩) ≠ 1 := by
  clear hstrong
  exact varSup_loss_subcritical ⟨hα1,hαmax.trans_lt (by norm_num [maxSubcriticalAlpha])⟩ hbase D ht

end RieszChaos.ProofsB
