module

public import ChaosF.Section9.Proofs.LngBError
public import ChaosF.Section9.Proofs.LngBForceScale

/-! # Tracking until the total near impulse reaches a prescribed level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

theorem lngB_attain (P : Pm) (hPC : 0 < P.C) (Cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ {T pad cf : ℝ} {f : ℝ → Phase → ℝ},
      ChaosData T pad Cf cf f → ∀ D : Block N, Physical D T pad f → D.tf < pad →
      ForceTests P D f → ∀ H : Entries N, IsHistory D H →
      ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) j →
        ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 4 * sc x N ∧
        ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 4 * sc (xT + x) N := by
  obtain ⟨N₀, hN₀⟩ := lngB_force_scale P hPC Cf hCf
  refine ⟨N₀, ?_⟩
  intro N hlarge hN T pad cf f hf D hD hpad hforce H hh u hu j he x hx hat
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := by linarith
  have ha : 0 < sc x N := Real.rpow_pos_of_pos hp _
  have hx' : sc xe N ≤ sc x N := Real.rpow_le_rpow_of_exponent_le hn hx.1
  let V := fun v => ‖(D.γ v j).2 - (D.bar v j).2‖
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hcont : ContinuousOn V (Icc 0 u) := by
    have hbar : ContinuousOn (fun v => (D.bar v j).2) (Icc 0 D.tf) :=
      fun v hv => ((lngB_bar_deriv D hD hpad j hv).continuousAt.continuousWithinAt).snd
    exact ((lngA_phys_vel D hD j).sub hbar).norm.mono hsub
  obtain ⟨v, hv, hvmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.1) hcont
  have hvD := hsub hv
  have hvel (w) (hw : w ∈ Icc 0 u) : V w ≤ V v := hvmax hw
  have hmax : 0 ≤ V v := norm_nonneg _
  have herr := lngB_error hN hf D hD hpad H hh P hforce j hvD (hv.2.trans he)
    ha.le (hv.2.trans hat) hmax (fun w hw => hvel w ⟨hw.1,hw.2.trans hv.2⟩)
  obtain ⟨hfar, hcoef⟩ := hN₀ N hlarge hN v ⟨hv.1, hvD.2.trans hD.range.2⟩
  have hsmall : V v ≤ 2 * sc x N := by
    have hfield := mul_le_mul_of_nonneg_right hcoef hmax
    rw [mul_assoc, mul_assoc] at hfield
    unfold V at *
    linarith
  have bound (w) (hw : w ∈ Icc 0 u) := (hvel w hw).trans hsmall
  refine ⟨(bound u ⟨hu.1, le_rfl⟩).trans (by linarith), ?_⟩
  refine (lngB_pos_le D hD hpad hu j bound).trans ?_
  refine (mul_le_mul_of_nonneg_right (hu.2.trans hD.range.2) (by positivity : 0 ≤ 2 * sc x N)).trans_eq ?_
  unfold sc
  rw [Real.rpow_add hp]
  ring

end ChaosF.Proofs
