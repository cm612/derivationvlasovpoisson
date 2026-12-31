module

public import RieszChaos.ProofsB.CutAssemblyM6.WiringM1
public import RieszChaos.ProofsB.CutBIII.TrialMain
public import RieszChaos.ProofsB.CutBIII.TailBound

/-!
# Full five-field wiring check against the rebuilt `CutM1` and `CutBIII`
packages

Checks definitionally that the repaired package theorems have exactly the
five frozen `CutTransportField` shapes, discharges the `MixGoodRow`
hypothesis from `mix_good_const`, and produces `FiveFields D K` for every
`D : CutTrial` and every `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RieszChaos.ProofsB.CutAssemblyM6

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.CutAssemblyM6
open RieszChaos.ProofsB.CutAssembly

theorem m6_wiring_m4_bad_bound (D : CutTrial) (K : ℕ → ℝ)
    (hmix : M6MixGoodRow D) : M6M4BadBound D K :=
  RieszChaos.ProofsB.CutBIII.m4_bad_bound_of_cutTrial D K hmix

theorem m6_wiring_m5_tail_bound (D : CutTrial) (K : ℕ → ℝ) :
    M6M5TailBound D K :=
  RieszChaos.ProofsB.CutBIII.m5_tail_bound_of_cutTrial D K

theorem m6_wiring_fiveFields (D : CutTrial) (K : ℕ → ℝ) : FiveFields D K :=
  m6_fiveFields_of_theorems
    RieszChaos.ProofsB.CutM1.m1_good_meas_of_trial
    RieszChaos.ProofsB.CutM1.m1_m3_integrable_LT_trial
    RieszChaos.ProofsB.CutM1.m1_m3_intervalIntegrable_LT_trial
    (fun D K hmix => RieszChaos.ProofsB.CutBIII.m4_bad_bound_of_cutTrial D K hmix)
    RieszChaos.ProofsB.CutBIII.m5_tail_bound_of_cutTrial D K

theorem m6_wiring_fiveFields_zero (D : CutTrial) : FiveFields D 0 :=
  m6_wiring_fiveFields D 0

theorem m6_wiring_cutTransportField (D : CutTrial) (K : ℕ → ℝ)
    (hgood : M6M5M6GoodBound D K) : CutTransportField D K :=
  m6_cutTransportField_of_five (m6_wiring_fiveFields D K) hgood

theorem m6_wiring_cutTransportField_zero (D : CutTrial)
    (hgood : M6M5M6GoodBound D 0) : CutTransportField D 0 :=
  m6_cutTransportField_of_five (m6_wiring_fiveFields_zero D) hgood

theorem m6_wiring_cut_transport_at (D : CutTrial) (K : ℕ → ℝ)
    (hK : SubpolyBound K) (hgood : M6M5M6GoodBound D K) :
    cut_transport_at D :=
  m6_cut_transport_at_of_five D K hK (m6_wiring_fiveFields D K) hgood

theorem m6_wiring_cut_transport_at_zero (D : CutTrial)
    (hgood : M6M5M6GoodBound D 0) : cut_transport_at D :=
  m6_cut_transport_at_of_five_zero D (m6_wiring_fiveFields_zero D) hgood


theorem m6_wiring_cutTransportInput (D : CutTrial) (K : ℕ → ℝ)
    (hK : SubpolyBound K) (hgood : M6M5M6GoodBound D K) :
    CutTransportInput D :=
  m6_cutTransportInput_of_five D K hK (m6_wiring_fiveFields D K) hgood

theorem m6_wiring_transport_of_not_score
    (hgood : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ M6M5M6GoodBound D K) :
    ∀ D : CutTrial, ¬ cut_is_score D → cut_transport_at D :=
  m6_transport_of_not_score_of_five (fun D => by
    obtain ⟨K, hK, hg⟩ := hgood D
    exact ⟨K, hK, m6_wiring_fiveFields D K, hg⟩)

theorem m6_wiring_cut_transport_rows
    (hscore : cut_transcost_input)
    (hgood : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ M6M5M6GoodBound D K) :
    cut_transport_rows :=
  m6_cut_transport_rows_of_five hscore (fun D => by
    obtain ⟨K, hK, hg⟩ := hgood D
    exact ⟨K, hK, m6_wiring_fiveFields D K, hg⟩)

theorem m6_wiring_transport_all
    (hgood : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ M6M5M6GoodBound D K) :
    ∀ D : CutTrial, cut_transport_at D := by
  intro D
  obtain ⟨K, hK, hg⟩ := hgood D
  exact m6_wiring_cut_transport_at D K hK hg

theorem m6_wiring_cut_transport_rows_all
    (hgood : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ M6M5M6GoodBound D K) :
    cut_transport_rows := by
  intro D
  obtain ⟨K, hK, hg⟩ := hgood D
  exact m6_wiring_cut_transport_at D K hK hg

end RieszChaos.ProofsB.CutAssemblyM6
