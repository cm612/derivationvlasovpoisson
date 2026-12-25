module

public import ChaosF.Section7.Proofs.PthWorkWeight
public import ChaosF.Section7.Proofs.PthWorkFlow
public import ChaosF.Section6.Proofs.PairCapFast

/-! # Relative score bounds on the work visit sets -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_work_score {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hsetup : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ) (hz : F.E.Solution Z)
    (i j : Fin N) (hQ : ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 32) (hR : 4 * scRf N ≤ scBf N)
    (b : Bool) (hw : scBf N / 2 ≤ pth_work_speed F L Z i j b) (t : ℝ)
    (ht : t ∈ Icc L.I.b L.T') (hy : ‖yv F L Z U b i j t‖ ≤ scRho N) :
    let X := fun a : Bool => let s := L.I.from' a
      score F.E.f t (F.path s (Z s) i t) - score F.E.f t (F.path s (Z s) j t)
    ‖X b‖ ≤ 4 * |Cf| * pth_work_speed F L Z i j b ∧
      ‖X (!b) - X b‖ ≤ |Cf| * Real.exp (max 1 Cf) * (dvv F L Z i + dvv F L Z j) := by
  intro X
  let s := L.I.from' b
  let w := pth_work_speed F L Z i j b
  have wdef : ‖(F.rel s (Z s) i j F.α).2‖ = w := rfl
  have hsb : s ≤ L.I.b := by cases b <;> simp [s, Step.from', hok.order]
  have hst : t ∈ Icc s F.θ := ⟨hsb.trans ht.1, ht.2.trans hok.stop⟩
  have ha : t ∈ Icc F.α F.θ := ⟨(hok.start.trans hok.order).trans ht.1, hst.2⟩
  have hc := (hsetup b).env.data
  have hwin : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [(hsetup b).ok.start, ha.1, hc.pad_pos],
      by linarith [hst.2, (hsetup b).ok.stop, hc.pad_pos]⟩
  have hscore (z z' : Phase) : ‖score F.E.f t z - score F.E.f t z'‖ ≤ Cf * ‖z - z'‖ :=
    RepulsiveChaos.shell_score_lip hc.toRepulsive hwin z z'
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hρR : scRho N ≤ scRf N := by
    unfold scRho scRf powScale
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hpred : ‖(F.dz s (Z s) i j t).1‖ ≤ 2 * scRho N := by
    unfold yv ypos at hy
    by_cases hshift : b = true ∨ F.mult L.I.a (Z L.I.a) i j = 0
    · simp only [if_pos hshift, add_zero] at hy
      have hp : ‖(F.dz s (Z s) i j t).1‖ ≤ scRho N := hy
      linarith [norm_nonneg ((F.dz s (Z s) i j t).1)]
    · rw [if_neg hshift] at hy
      have htri := norm_sub_le ((F.dz s (Z s) i j t).1 + dzQ F L U (Z L.I.a) i j t)
        (dzQ F L U (Z L.I.a) i j t)
      rw [add_sub_cancel_right] at htri
      linarith [hQ t ht]
  have hpos : ‖(F.rel s (Z s) i j t).1‖ ≤ 2 * w := by
    have he := (cap_pred_rel_errors s (Z s) P Bs T pad Cf cf (hsetup b) i j t hst).1
    have htri := norm_sub_le ((F.dz s (Z s) i j t).1)
      ((F.dz s (Z s) i j t).1 - (F.rel s (Z s) i j t).1)
    rw [sub_sub_cancel] at htri
    change scBf N / 2 ≤ w at hw
    linarith
  have hvel : ‖(F.rel s (Z s) i j t).2‖ ≤ 2 * w := by
    have he := cap_rel_vel_bound s (Z s) P Bs T pad Cf cf (hsetup b) i j t ha
    have htri := norm_add_le ((F.rel s (Z s) i j t).2 - (F.rel s (Z s) i j F.α).2)
      (F.rel s (Z s) i j F.α).2
    rw [sub_add_cancel, wdef] at htri
    change scBf N / 2 ≤ w at hw
    linarith [show 0 ≤ scRf N / scTau N by unfold scRf scTau powScale; positivity, norm_nonneg ((F.rel s (Z s) i j F.α).2), wdef]
  have hphase : ‖F.rel s (Z s) i j t‖ ≤ 2 * w := by rw [Prod.norm_def]; exact max_le hpos hvel
  refine ⟨?_, ?_⟩
  · have h₁ := hscore (F.path s (Z s) i t) (F.path s (Z s) j t)
    refine (h₁.trans (mul_le_mul_of_nonneg_left hphase hc.C_pos.le)).trans ?_
    change Cf * (2 * w) ≤ 4 * |Cf| * w
    have hw₀ : 0 ≤ w := wdef ▸ norm_nonneg _
    rw [abs_of_pos hc.C_pos]
    nlinarith [mul_nonneg hc.C_pos.le hw₀]
  · let q (l : Fin N) := score F.E.f t (F.path L.I.b (Z L.I.b) l t) -
        score F.E.f t (F.path L.I.a (Z L.I.a) l t)
    have hq (l : Fin N) : ‖q l‖ ≤ Cf * (Real.exp (max 1 Cf) * dvv F L Z l) :=
      (hscore _ _).trans (mul_le_mul_of_nonneg_left
        (pth_work_flow F L Z P Bs T pad Cf cf Λ hN (hsetup false) hok hz l t ha) hc.C_pos.le)
    have htri : ‖q i - q j‖ ≤ |Cf| * Real.exp (max 1 Cf) * (dvv F L Z i + dvv F L Z j) := by
      refine (norm_sub_le _ _).trans ((add_le_add (hq i) (hq j)).trans_eq ?_)
      rw [abs_of_pos hc.C_pos]
      ring
    cases b
    · have he : X true - X false = q i - q j := by dsimp [X, q, Step.from']; abel
      change ‖X true - X false‖ ≤ _
      rwa [he]
    · have he : X false - X true = q j - q i := by dsimp [X, q, Step.from']; abel
      change ‖X false - X true‖ ≤ _
      rwa [he, norm_sub_rev]

end ChaosF.Proofs
