module

public import ChaosF.Section7.Proofs.PthLargeFlow
public import ChaosF.Section7.Proofs.PthWorkFlow

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

theorem pth_third_transfer {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ₀) (hz : F.E.Solution Z)
    (S : Finset (Fin N)) (K e : ℝ) (he : 0 ≤ e)
    (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1 / 8)
    (i j : Fin N) (hr : RegPair F L Z K e S i j) (k : Fin N) (hk : k ∈ (S.erase i).erase j)
    (a b : Bool) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    let X (w : Bool) := F.rel (L.I.from' w) (Z (L.I.from' w)) i k
    let Y (w : Bool) := max (scRf N) ‖(X w t).1‖
    let U (w : Bool) := max (Y w / scTau N) ‖(X w F.α).2‖
    Y b ≤ 2 * Y a ∧ U b ≤ 2 * U a := by
  obtain ⟨hkj, hki, hkS⟩ := Finset.mem_erase.mp hk |>.imp_right Finset.mem_erase.mp
  let R := scRf N
  let τ := scTau N
  let E := Real.exp (max 1 Cf)
  let C := 1 + E
  let X (w : Bool) (u : ℝ) := F.rel (L.I.from' w) (Z (L.I.from' w)) i k u
  let Y (w : Bool) := max R ‖(X w t).1‖
  let V (w : Bool) := ‖(X w F.α).2‖
  let U (w : Bool) := max (Y w / τ) (V w)
  have hτ : 0 < τ := powScale_pos _ (by omega)
  have hR : 0 < R := powScale_pos _ (by omega)
  have hY w : 0 ≤ Y w := hR.le.trans (le_max_left _ _)
  have hU w : 0 ≤ U w := (norm_nonneg _).trans (le_max_right _ _)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hC : 0 ≤ C := by unfold C; positivity
  have hδ : 0 ≤ dvv F L Z i + dvv F L Z k := by
    have hn (l : Fin N) : 0 ≤ dvv F L Z l :=
      Real.sSup_nonneg (fun _ ⟨_, _, hx⟩ => hx ▸ norm_nonneg _)
    exact add_nonneg (hn i) (hn k)
  have hclose : C * (τ * dvv F L Z i + τ * dvv F L Z k) ≤ Y a := by
    have hk' := hr.third i (by simp) k hkS hki hkj a t ht
    have hsum : τ * dvv F L Z i + τ * dvv F L Z k ≤ e * (2 * R + ‖(X a t).1‖) := by
      calc
        _ ≤ e * R + e * (R + ‖(X a t).1‖) := add_le_add hr.small.1 hk'
        _ = _ := by ring
    calc
      _ ≤ C * (e * (2 * R + ‖(X a t).1‖)) := mul_le_mul_of_nonneg_left hsum hC
      _ = (C * e) * (2 * R + ‖(X a t).1‖) := by ring
      _ ≤ (1 / 8 : ℝ) * (2 * R + ‖(X a t).1‖) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ Y a := by linarith [le_max_left R ‖(X a t).1‖, le_max_right R ‖(X a t).1‖, hY a]
  have hy : Y b ≤ 2 * Y a := by
    apply max_le
    · linarith [le_max_left R ‖(X a t).1‖, hY a]
    · have hx : ‖(X b t).1‖ ≤ ‖(X a t).1‖ + C * (τ * dvv F L Z i + τ * dvv F L Z k) :=
        pth_large_flow F L Z P Bs T pad Cf cf Λ₀ hN h hok hz i k b a t ht
      linarith [le_max_right R ‖(X a t).1‖]
  have hα : F.α ∈ Icc F.α F.θ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hphase : ‖X b F.α - X a F.α‖ ≤ E * (dvv F L Z i + dvv F L Z k) := by
    have hph := pth_work_flow_rel F L Z P Bs T pad Cf cf Λ₀ hN h hok hz i k F.α hα
    cases b <;> cases a
    · rw [sub_self, norm_zero]
      positivity
    · rw [norm_sub_rev]
      exact hph
    · exact hph
    · rw [sub_self, norm_zero]
      positivity
  have hv : V b ≤ 2 * U a := by
    have hdiff : ‖(X b F.α).2 - (X a F.α).2‖ ≤ Y a / τ := by
      apply (le_div_iff₀ hτ).mpr
      calc
        _ ≤ (E * (dvv F L Z i + dvv F L Z k)) * τ :=
          mul_le_mul_of_nonneg_right ((norm_snd_le (X b F.α - X a F.α)).trans hphase) hτ.le
        _ ≤ (C * (dvv F L Z i + dvv F L Z k)) * τ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show E ≤ C by unfold C; linarith) hδ) hτ.le
        _ = C * (τ * dvv F L Z i + τ * dvv F L Z k) := by ring
        _ ≤ _ := hclose
    have htri : V b ≤ ‖(X b F.α).2 - (X a F.α).2‖ + V a := by
      have h' := norm_add_le ((X b F.α).2 - (X a F.α).2) (X a F.α).2
      rwa [sub_add_cancel] at h'
    linarith [le_max_left (Y a / τ) (V a), le_max_right (Y a / τ) (V a)]
  have hu : U b ≤ 2 * U a := max_le
    ((div_le_div_of_nonneg_right hy hτ.le).trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hv
  exact ⟨hy, hu⟩

end ChaosF.Proofs
