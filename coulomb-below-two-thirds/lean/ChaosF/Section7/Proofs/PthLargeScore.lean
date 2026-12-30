module

public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section7.Proofs.PthWorkWeight
public import ChaosF.Section7.Proofs.PthWorkPoint
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Gen.EnvVel

/-! # The work coefficient on the large-displacement visit set -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_large_score {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (hP : P.Ok)
    (hsetup : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ) (_hz : F.E.Solution Z)
    (i j : Fin N) (hQ : 0 < mu F L Z false i j → ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 32) (hR : 4 * scRf N ≤ scBf N)
    (b : Bool) (hw : scBf N / 2 ≤ pth_work_speed F L Z i j b) (t : ℝ)
    (ht : t ∈ Icc L.I.b L.T') (hy : ‖yv F L Z U b i j t‖ ≤ scRho N) :
    ‖pth_work_c F L Z i j b t‖ ≤ 4 * |Cf| * pth_work_speed F L Z i j b := by
  have hFP : F.P.Ok := by rw [(hsetup b).prof]; exact hP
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
  have hscore (z z' : Phase) : ‖F.E.s t z - F.E.s t z'‖ ≤ Cf * ‖z - z'‖ :=
    (hsetup b).env.vel.lip hwin z z'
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
      have hμ : 0 < mu F L Z false i j := by
        change 0 < F.mult L.I.a (Z L.I.a) i j
        refine lt_of_le_of_ne ?_ (Ne.symm fun hzero => hshift (Or.inr hzero))
        unfold Pred.mult
        exact Finset.prod_nonneg fun k _ => mul_nonneg (hFP.χ.range _).1 (hFP.χ.range _).1
      linarith [hQ hμ t ht]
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
  have hscore' : ‖F.E.s t (F.path s (Z s) i t) - F.E.s t (F.path s (Z s) j t)‖ ≤
      Cf * (2 * w) :=
    (hscore _ _).trans (mul_le_mul_of_nonneg_left hphase hc.C_pos.le)
  unfold pth_work_c
  rw [F.coef_eq_vel]
  obtain ⟨hω, hω₁⟩ := hFP.ω.2.1 (‖(F.rel s (Z s) i j F.α).2‖ / scBf N)
  change ‖F.P.ω (‖(F.rel s (Z s) i j F.α).2‖ / scBf N) •
    (F.E.s t (F.path s (Z s) i t) - F.E.s t (F.path s (Z s) j t))‖ ≤ 4 * |Cf| * w
  rw [norm_smul, Real.norm_of_nonneg hω]
  refine (mul_le_of_le_one_left (norm_nonneg _) hω₁).trans (hscore'.trans ?_)
  have hw₀ : 0 ≤ w := wdef ▸ norm_nonneg _
  rw [abs_of_pos hc.C_pos]
  nlinarith [mul_nonneg hc.C_pos.le hw₀]

end ChaosF.Proofs
