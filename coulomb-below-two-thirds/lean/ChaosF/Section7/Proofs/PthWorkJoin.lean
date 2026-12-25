module

public import ChaosF.Section7.Proofs.PthWorkPoint
public import ChaosF.Section7.Proofs.PthWorkSum
public import ChaosF.Section7.Proofs.PthWorkOccupation
public import ChaosF.Section7.Proofs.PthWorkVelocity

/-! # Sum the work comparison over the shells and both restart arrays -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
  (i j : Fin N)

theorem pth_work_join (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hsetup : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ)
    {κ A H : ℝ} (hN : 2 ≤ N) (hij : i ≠ j) (hκ : 2 ≤ κ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hδ : 0 ≤ dvv F L Z i + dvv F L Z j)
    (hk : ∀ x y : Pos, y ≠ 0 → ‖y‖ ≤ ‖x‖ →
      ‖fineK F.E F.Kt N x - fineK F.E F.Kt N y‖ ≤
        A * ‖x-y‖ * pth_work_profile (F.E.ε N) ‖y‖ * ((max (F.E.ε N) ‖y‖)^3)⁻¹)
    (hvel : ∀ back, let s := L.I.from' back
      ∃ V : ℝ → Pos, ContinuousOn V (Icc L.I.b L.T') ∧
        ∀ t ∈ Icc L.I.b L.T', HasDerivWithinAt (yv F L Z U back i j) (V t) (Icc L.I.b L.T') t ∧
          ‖V t - (F.rel s (Z s) i j F.α).2‖ ≤ scBf N / 16)
    (hw : ∀ b, scBf N/2 ≤ pth_work_speed F L Z i j b)
    (hc : ∀ b t, t ∈ Icc L.I.b L.T' → ‖yv F L Z U b i j t‖ ≤ scRho N →
      ‖pth_work_c F L Z i j b t‖ ≤ H*pth_work_speed F L Z i j b ∧
      ‖pth_work_c F L Z i j (!b) t - pth_work_c F L Z i j b t‖ ≤ H*(dvv F L Z i + dvv F L Z j)) :
    |pairWork F L Z U false i j - pairWork F L Z U true i j| ≤
      28*pth_work_cost A (2+max 0 (Bs 0)) H *
        ∑ z ∈ shells F.E N, ∑ b : Bool, pth_work_weight F L Z U i j κ z b := by
  have h := hsetup false
  have hβ := h.env.beta
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hw' (b) : 0 < pth_work_speed F L Z i j b := lt_of_lt_of_le (by positivity) (hw b)
  have hz (z) (hz : z ∈ shells F.E N) := (pth_work_shell_range F hN hβ z hz).1
  dsimp only at hvel
  choose V hV hd using hvel
  have hy (b) : ContinuousOn (yv F L Z U b i j) (Icc L.I.b L.T') :=
    fun t ht => (hd b t ht).1.continuousWithinAt
  have hi (b) := pth_work_fn_int F L Z U i j b P Bs T pad Cf cf Λ (hsetup b) hok hε (hy b)
  have hocc (b : Bool) := pth_work_occupation hok.suffix (F.E.ε N) hε
    (F.rel (L.I.from' b) (Z (L.I.from' b)) i j F.α).2 (hw' b)
    (fun t ht => (hd b t ht).1) (hV b)
    (fun t ht => (hd b t ht).2.trans (show scBf N / 16 ≤ pth_work_speed F L Z i j b / 4 by
      linarith [hw b]))
  choose G _hGi hGn hGae hGb using hocc
  rw [pth_work_pair,pth_work_pair]
  refine pth_work_sum _ _ _ hok.suffix (by unfold pth_work_cost; positivity) _
    (fun z hm => hε.trans_le (hz z hm)) _ hw' _
    (fun z hm b => pth_work_weight_nonneg F L Z U i j κ z b (hε.trans_le (hz z hm)) hδ hy)
    (pth_work_mass F L Z U i j G) ?_ _ _ (hi false) (hi true) ?_
  · intro z hm b
    obtain ⟨h₁,h₂⟩ := hGb b z (hz z hm)
    refine ⟨h₁,?_,h₂⟩
    intro t ht
    unfold pth_work_mass
    split
    · exact hGn b t ht
    · exact le_rfl
  · filter_upwards [hGae false,hGae true,ae_restrict_mem measurableSet_Ioc] with t hf ht hm
    have htm := Ioc_subset_Icc_self hm
    have hp := pth_work_point F L Z U i j hN hij hκ hA hH hβ h.env.cut h.ok.smoothed
      hε hρ hδ hy hk t htm G
    rcases le_total ‖yv F L Z U false i j t‖ ‖yv F L Z U true i j t‖ with hl|hl
    · exact hp false (hw _) (hw' _) hl hf.1 hf.2 (hc _ t htm)
    · exact hp true (hw _) (hw' _) hl ht.1 ht.2 (hc _ t htm)

end ChaosF.Proofs
