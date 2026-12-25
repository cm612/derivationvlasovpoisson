module

public import ChaosF.Section7.Proofs.SignedIncrRestoreShellJets
public import ChaosF.Section7.Proofs.SignedIncrRestoreMajorantSum
public import ChaosF.Section7.Proofs.SignedIncrRestoreDyadicJets
public import ChaosF.Section6.Proofs.DyadicRadii
public import ChaosF.Section6.Proofs.RestoreLogScale

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Uniform derivative-translation majorant for the fine force itself.
The shell count is logarithmic; the mixed price uses only the unchanged
part of the displacement. -/
theorem signed_restore_fine_majorant (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Pred) (N : ℕ), 2 ≤ N →
      BetaRange F.E.β → Cutoff F.E.ζ → CutoffBound Cf F.E.ζ →
      0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      ∀ (l D₀ Δ : ℝ), 0 ≤ l → 0 ≤ Δ → Δ ≤ D₀ →
      ∃ H : Pos → ℝ, Measurable H ∧ (∀ x, 0 ≤ H x) ∧
        (∀ x y, ‖x-y‖ ≤ l → D₀*‖fderiv ℝ (fineK F.E F.Kt N) x-
          fderiv ℝ (fineK F.E F.Kt N) y‖ ≤ (Δ+(D₀-Δ)*(l/F.E.ε N))*(H x+H y)) ∧
        (∫⁻ x, ENNReal.ofReal (H x)) ≤ ENNReal.ofReal (C*logScale N) := by
  have hσ : 0 < sigmaStar ∧ sigmaStar < 1 := by norm_num [sigmaStar,eta]
  obtain ⟨C,hC,hSum⟩ := signed_incr_restore_majorant_sum sigmaStar hσ
  obtain ⟨B,hB,hJ⟩ := signed_restore_shell_jets φ hφ Cf hCf Bs
  let A := (Real.log 2)⁻¹+2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C*B*A,by positivity,?_⟩
  intro F N hN hβ hζ hζB hε hερ hsm l D₀ Δ hl hΔ hΔD
  let ε := F.E.ε N
  let ρ := scRho N
  let D := fineK F.E F.Kt N
  have hρ : 0 < ρ := hε.trans_le hερ
  obtain ⟨n,hn,_,hCover⟩ := dyadic_radii ε ρ hε hερ
  have hTerminal : ρ ≤ signedRestoreScale ε n := by
    obtain ⟨j,hjn,hj,_⟩ := hCover ρ hρ.le le_rfl
    have h := hj.trans (min_le_right ρ (ε*(2:ℝ)^j))
    unfold signedRestoreScale
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hjn) hε.le)
  let Ds (k : Fin (n+1)) := signedRestorePiece φ ε D k
  let z (k : Fin (n+1)) := signedRestoreScale ε k
  have hz k : ε ≤ z k := by
    change ε ≤ (2:ℝ)^(k:ℕ)*ε
    exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have hz₀ (k : Fin (n+1)) : z k=ε ↔ (k:ℕ)=0 := by
    constructor
    · intro he
      by_contra hn₀
      have hh : 1 < (2:ℝ)^(k:ℕ) :=
        one_lt_pow₀ (by norm_num) hn₀
      have hlt : ε < z k := lt_mul_of_one_lt_left hε hh
      exact (ne_of_gt hlt) he
    · intro h
      simp [z,signedRestoreScale,h]
  have hD : ContDiffOn ℝ 2 D {x | x ≠ 0} := fun x hx =>
    (((restore_core_contDiffAt hζ hε (show x ≠ 0 from hx)).of_le (by simp)).sub
      (hsm.smooth.of_le (by simp)).contDiffAt).contDiffWithinAt
  have hSupp x (hx : ρ < ‖x‖) : D x=0 := cap_fine_support hζ hsm hε hερ hx.le
  have hDecomp x : fderiv ℝ D x = ∑ k, fderiv ℝ (Ds k) x := by
    have hsum := Fin.sum_univ_eq_sum_range (n:=n+1)
      (fun k : ℕ => fderiv ℝ (signedRestorePiece φ ε D k) x)
    change fderiv ℝ D x = ∑ k : Fin (n+1), fderiv ℝ (signedRestorePiece φ ε D (k:ℕ)) x
    rw [hsum]
    exact signed_restore_dyadic_fderiv φ hφ ε ρ hε D n hTerminal hSupp hD x
  have h1 (k : Fin (n+1)) (x : Pos) (hx : x ≠ 0) :
      ‖fderiv ℝ (Ds k) x‖ ≤ B*(z k)^(-(3:ℝ))*(1+(if z k=ε then (z k/‖x‖)^sigmaStar else 0)) := by
    have h := hJ hζ hζB hε hερ hsm (k:ℕ) x hx 1 le_rfl (by norm_num)
    simpa only [Ds,z,norm_iteratedFDeriv_one,show (2+1:ℕ)=3 by decide,Nat.cast_ofNat,Nat.cast_one,
      add_sub_cancel_right,hz₀ k] using h
  have h2 (k : Fin (n+1)) (x : Pos) (hx : x ≠ 0) :
      ‖iteratedFDeriv ℝ 2 (Ds k) x‖ ≤
        B*(z k)^(-(4:ℝ))*(1+(if z k=ε then (z k/‖x‖)^(sigmaStar+1) else 0)) := by
    have h := hJ hζ hζB hε hερ hsm (k:ℕ) x hx 2 (by norm_num) le_rfl
    simpa only [Ds,z,show (2+2:ℕ)=4 by decide,Nat.cast_ofNat,
      show sigmaStar+(2:ℝ)-1=sigmaStar+1 by ring,hz₀ k] using h
  obtain ⟨H,hHm,hH₀,hH,hMass⟩ := hSum D Ds z B ε l D₀ Δ hB hε hl hΔ hΔD hz hDecomp
    (fun k x hx => signed_restore_dyadic_support φ hφ ε hε D k x hx)
    (fun k => (signed_restore_piece_contDiff φ hφ ε hε D hD k).1)
    (fun k hk => (signed_restore_piece_contDiff φ hφ ε hε D hD k).2 (fun h => hk ((hz₀ k).2 h)))
    h1 h2
  have hCard : (Fintype.card (Fin (n+1)):ℝ) ≤ A*logScale N := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    have hlog : Real.logb 2 (ρ/ε) ≤ Real.logb 2 ((2*ρ)/ε) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hρ hε)
        (div_le_div_of_nonneg_right (by linarith only [hρ]) hε.le)
    exact hn.trans ((add_le_add hlog le_rfl).trans (restore_log_scale N hN F.E.β hβ))
  refine ⟨H,hHm,hH₀,hH,hMass.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (mul_le_mul_of_nonneg_left hCard (by positivity : 0 ≤ C*B)).trans_eq (by ring)

end ChaosF.S7
