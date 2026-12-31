module

public import RieszChaos.ProofsB.Cut.CutMicroOfSign
public import RieszChaos.ProofsB.SignCore.SgmClosed
public import RieszChaos.ProofsB.ZeroSub.ZsbClose

/-! # `lem:micro` and `cor:zero` from the transport estimate and the midpoint shells

The sign lemma (`cut_signed_all`) and the good event (`mix_good_const`) are proved for every trial. What is left
are the transport estimate `cut_transport_at` for every trial and the three midpoint inputs. -/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- The open inputs of `lem:micro` for the score families. -/
structure CutOpenInputs : Prop where
  transport : ∀ D : CutTrial, cut_transport_at D
  coulomb_midpoint : cut_coul_mixture_midpoint
  subcritical_midpoint : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
    D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D)

theorem cut_good_closed : cut_forest_mixture cut_mix_good_at :=
  fun D _ _ => mix_good_const D 1 one_pos

theorem cut_micro_mixture_closed (H : CutOpenInputs) :
    (∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}, cut_score_family 2 T F → cut_zov T F) ∧
      cut_upper_family := by
  obtain ⟨h0, clipped⟩ := cut_micro_canonical cut_good_closed
    (cut_asm_ref_all cut_path_flow_all cut_path_symbol_all
      (fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he)) cut_signed_all H.transport
  have h8b := cut_E8b_proof
  exact cut_score_limits
    (cut_E8c_of_mixture (cut_E8c_mixture_of_midpoint H.coulomb_midpoint clipped h8b) clipped h8b)
    (cut_E8d_assembly h0 clipped h8b H.subcritical_midpoint cut_outer_mixture_all
      (fun D hd _ hα => cut_outer_last_score D hd hα))

/-- The Coulomb and the subcritical parts of `lem:micro`. -/
theorem cut_micro_score_closed (H : CutOpenInputs) : cut_coulomb ∧ cut_upper := by
  obtain ⟨hc, hd⟩ := cut_micro_mixture_closed H
  refine ⟨?_, ?_⟩
  · intro T f hf S hS
    exact hc (F := fun _ => f) (Or.inl ⟨f, hf, fun _ => rfl⟩) S hS
  · intro α T f hα hmax _ hf χ hχ S hS hge
    exact hd (F := fun _ => f) hα hmax (Or.inl ⟨f, hf hge, fun _ => rfl⟩) χ hχ S hS

/-- The part of `lem:micro` for a general symbol. -/
theorem cut_micro_symbol_closed (H : CutOpenInputs) (hmid : cut_symbol_mid_truncated) :
    cut_symbol := by
  obtain ⟨_, clipped⟩ := cut_micro_canonical cut_good_closed
    (cut_asm_ref_all cut_path_flow_all cut_path_symbol_all
      (fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he)) cut_signed_all H.transport
  intro T f hf hp a ha S hS
  obtain ⟨P, hm, ht, hb, hq, hi, he, hl⟩ :=
    cut_symbol_end (cut_symbol_mid_of_truncated hmid) clipped cut_E8b_proof hf hp a ha S hS
  refine ⟨P, hm, ht, hb, hq, hi, fun ε hε => ?_, hl⟩
  obtain ⟨C, hC, h⟩ := he ε hε
  refine ⟨C, hC, h.mono fun N hN => sSup_le ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ENNReal.ofReal_le_ofReal (hN t t.property)

/-- The two estimates for the mixtures which `cor:zero` needs. -/
theorem cut_zero_closed (H : CutOpenInputs) : ZsbCutCoulomb ∧ ZsbCutSubcritical :=
  ⟨(cut_micro_mixture_closed H).1, (cut_micro_mixture_closed H).2⟩

end RieszChaos.ProofsB
