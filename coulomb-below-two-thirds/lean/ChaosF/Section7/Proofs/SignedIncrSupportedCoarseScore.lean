module

public import ChaosF.Section7.Proofs.SignedIncrVisitSupport
public import ChaosF.Section6.Proofs.FrozenMeanConcreteScore

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
open scoped NNReal

/-- A nonzero translated fine-force difference confines the coarse
position to the same fixed window and makes both scores proportional
to the truncated coarse launch speed. -/
theorem signed_incr_coarse_score_on_difference {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (K : ℝ≥0) (hK : LipschitzWith K F.P.ω)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0<scRf N) (hb : 0<scBf N) (hb₁ : scBf N ≤ 1)
    (hspace : 8*scRf N ≤ scBf N) (hvel : 2*Cf*scTau N ≤ scBf N/2)
    (i j : Fin N) (t : ℝ) (ht : t∈Icc s F.θ)
    (hw : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖)
    (D : Pos → Pos) (ρ : ℝ) (hρ : ρ ≤ scRf N/2) (hD : ∀ x, ρ<‖x‖ → D x=0)
    (U : Pos) (hU : ‖U‖ ≤ scRf N/2) :
    let Z := shift Zh ξ
    let Y := (F.dz s Z i j t).1
    let w := min 1 ‖(F.rel s Zh i j F.α).2‖
    D (Y+U) - D Y ≠ 0 →
    ‖(F.rel s Zh i j t).1‖ ≤ 7*scRf N ∧
    ‖F.coef s Zh i j t‖ ≤ 2*Cf*w ∧ ‖F.coef s Z i j t‖ ≤ 3*Cf*w ∧
    ‖F.coef s Z i j t-F.coef s Zh i j t‖ ≤ (8*Cf+8*K*Cf)*(scRf N/scBf N)*w := by
  dsimp only
  intro hd
  let Z := shift Zh ξ
  let Y := (F.dz s Z i j t).1
  let A := (F.rel s Z i j t).1
  let B := (F.rel s Zh i j t).1
  have hYA : ‖Y-A‖ ≤ 2*scRf N := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht).1
  have hAB : ‖A-B‖ ≤ 4*scRf N := (norm_fst_le _).trans
    (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t ⟨h.mem.1.trans ht.1,ht.2⟩)
  have hY : ‖Y‖ ≤ scRf N := by
    by_cases hy : ‖Y‖ ≤ ρ
    · linarith
    · have hYU : ‖Y+U‖ ≤ ρ := by
        by_contra! hp
        exact hd (by rw [hD _ hp,hD _ (lt_of_not_ge hy),sub_self])
      have hn := norm_sub_le (Y+U) U
      rw [add_sub_cancel_right] at hn
      linarith
  have hBc : ‖B‖ ≤ 7*scRf N := by
    have hh := norm_sub_le Y (Y-B)
    rw [sub_sub_cancel] at hh
    have hYB := norm_add_le (Y-A) (A-B)
    rw [show Y-A+(A-B)=Y-B by abel] at hYB
    linarith
  exact ⟨hBc,frozen_mean_concrete_score s Zh ξ hξ i j t ht P Bs T pad Cf cf h hP
    K hK hexp hR hb hb₁ hspace hvel hw hBc⟩

end ChaosF.S7
