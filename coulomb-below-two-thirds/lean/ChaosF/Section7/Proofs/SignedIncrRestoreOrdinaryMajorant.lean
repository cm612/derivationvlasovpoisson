module

public import ChaosF.Section6.Proofs.RestoreReferenceFine
public import ChaosF.Section6.Proofs.RestoreLogScale
public import ChaosF.Section7.Proofs.SignedIncrFineVariation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- A single measurable ordinary-translation majorant with the
uniform logarithmic spatial mass needed for the two direct prices. -/
theorem signed_restore_ordinary_majorant (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Pred) (N : ℕ), 2 ≤ N → BetaRange F.E.β →
      Cutoff F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → ∀ d ≥ 0,
      ∃ H : Pos → ℝ, Measurable H ∧ (∀ x, 0 ≤ H x) ∧
        (∀ x y, ‖x-y‖ ≤ d → ‖fineK F.E F.Kt N x-fineK F.E F.Kt N y‖ ≤ H x+H y) ∧
        (∫⁻ x, ENNReal.ofReal (H x)) ≤ ENNReal.ofReal (C*logScale N*d) := by
  obtain ⟨C,C₀,hC,hC₀,hG⟩ := restore_uniform_fine_weight Bs
  let A := (Real.log 2)⁻¹+2
  let L := 16*Real.pi*(2+max 0 (Bs 0))+8*C*(256*Real.pi*A+16*Real.pi)+C₀
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨L,by unfold L; positivity,?_⟩
  intro F N hN hβ hζ hε hεr hsm d hd
  obtain ⟨H,hHm,hH,hK,hI⟩ := hG F.E F.Kt N hζ hε hεr hsm d hd
  refine ⟨H,hHm,hH,hK,hI.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hlog : Real.logb 2 ((2*scRho N)/(F.E.ε N))+2 ≤ A*logScale N :=
    restore_log_scale N hN F.E.β hβ
  have hL₀ : (1:ℝ) ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hfour : Real.log 4 ≤ Real.log (2*(N:ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_four_eq] at hfour
    linarith [Real.log_two_gt_d9]
  have hstep (a : ℝ) (ha : 0 ≤ a) : a*d ≤ a*logScale N*d :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hL₀) hd
  have htemp : 256*Real.pi*(Real.logb 2 (2*scRho N/(F.E.ε N))+2)+16*Real.pi ≤
      (256*Real.pi*A+16*Real.pi)*logScale N := by
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 256*Real.pi)).trans_eq (by ring))
      (le_mul_of_one_le_right (by positivity) hL₀)
  have hmain := mul_le_mul_of_nonneg_left htemp (by positivity : 0 ≤ 8*C*d)
  have hfirst := hstep (16*Real.pi*(2+max 0 (Bs 0))) (by positivity)
  have hlast := hstep C₀ hC₀.le
  dsimp [L]
  nlinarith only [hmain,hfirst,hlast]

end ChaosF.S7
