module

public import RieszChaos.ProofsB.VarSup.ShiftRows
public import RieszChaos.ProofsB.VarSup.ShiftExpansion
public import RieszChaos.ProofsB.VarSup.ShiftEncounter
public import RieszChaos.ProofsB.VarSup.LossDyson
public import RieszChaos.ProofsB.VarSup.LossTest

/-! # Nonidentity of the covariance on every positive time interval -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProduct

private theorem varSup_shift_joint {G : ℝ → Phase → Phase → ℝ}
    (hm : Measurable (fun p : ℝ × Phase × Phase => G p.1 p.2.1 p.2.2)) (s : ℝ) :
    Measurable (fun p : ℝ × Phase × Phase => G (s+p.1) p.2.1 p.2.2) :=
  hm.comp (show Measurable (fun p : ℝ × Phase × Phase => (s+p.1,p.2)) from
    (measurable_const.add measurable_fst).prodMk measurable_snd)

/-- Strict loss for trajectories starting at any intermediate time. -/
theorem varSup_shift_strict {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α ∧ α < 2) (D : LinearisedData α T f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t) :
    D.Ufam t s * (D.Ufam t s)† ≠ 1 := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  have hα : IsRieszExponent α := ⟨ha.1, ha.2.trans (by norm_num)⟩
  let K := fun u => varSupGenerator α T f D.Φ (s+u)
  have hm := varSup_shift_joint (G := varSupGenerator α T f D.Φ)
    (varSupGenerator_meas hf D.frame hα) s
  obtain ⟨C,R,hC,hR,hu,hr,hc⟩ := varSup_shift_rows hf ha D hs
  obtain ⟨A,hA,hU,hrep⟩ := varSup_shift_expansion hf hα D hs ht hst.le
  have hd : t-s ∈ Icc 0 (T-s) := ⟨sub_nonneg.mpr hst.le,by linarith [ht.2]⟩
  obtain ⟨F,Q,M,hF,hp,herr⟩ := varSup_loss_dyson hd K hm hC hR hu hr hc A hA hrep
  obtain ⟨U,V,ho,hv,h₁,h₂,hneg⟩ := varSup_shift_encounter hf hα D.frame hs ht hst (-1-M)
  intro he
  rw [hU] at he
  rw [he,sub_self] at hp
  apply varSup_loss_test hF hp ho.measurableSet hv.measurableSet
    (varSup_loss_open_pos hf ho h₁) (varSup_loss_open_pos hf hv h₂)
  intro x hx z hz
  exact (herr x z).trans (le_sub_iff_add_le.mp (hneg x hx z hz).le)

end RieszChaos.ProofsB
