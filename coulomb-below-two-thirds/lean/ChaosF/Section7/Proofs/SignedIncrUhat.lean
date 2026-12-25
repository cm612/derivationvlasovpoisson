module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section7.Proofs.SquareInherit
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- A position impulse propagating from the right step endpoint has
the extra factor of the suffix length. The phase difference has no
such factor and controls the time derivative of the position. -/
theorem signed_incr_pinc_propagation {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
    (z w : Phase) (u : ℝ) (hu : u∈Icc L.I.b L.T') :
    let zb := F.E.φ L.I.b L.I.a z
    let z₁ := zb + (L.I.h • w.1,w.2)
    ‖pinc F L z u w‖ ≤ (1+Real.exp (max 1 Cf))*scTau N*‖w‖ ∧
      ‖F.E.φ u L.I.b z₁-F.E.φ u L.I.b zb‖ ≤ Real.exp (max 1 Cf)*‖w‖ := by
  dsimp only
  let zb := F.E.φ L.I.b L.I.a z
  let z₁ : Phase := zb+(L.I.h • w.1,w.2)
  let τ := scTau N
  have hτ₁ : τ ≤ 1 := (coarse_scale_bounds N h.two).2.2.2.1
  have hτ₀ : 0≤τ := by unfold τ scTau powScale; positivity
  have hN : (1:ℝ)≤N := by exact_mod_cast (show 1≤N from (by decide : 1≤2).trans h.two)
  have hh : 0≤L.I.h := by rw [hOut.1]; unfold sch1 powScale; positivity
  have hhτ : L.I.h≤τ := by
    rw [hOut.1]
    unfold τ sch1 scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])
  have hb₀ : 0≤L.I.b := h.ok.start.trans (h.mem.1.trans hL.order)
  have hbT : L.I.b≤T := hL.suffix.trans (hL.stop.trans (h.ok.stop.trans_eq h.time))
  have huT : u∈Icc 0 T := ⟨hb₀.trans hu.1,hu.2.trans (hL.stop.trans (h.ok.stop.trans_eq h.time))⟩
  have hδ : |u-L.I.b|≤τ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have hlen := hL.suffix_len
    rw [hOut.2.2.1] at hlen
    unfold τ
    linarith [hL.order,hu.2]
  have hdiff : z₁-zb=(L.I.h • w.1,w.2) := by unfold z₁; abel
  have hpos : ‖z₁.1-zb.1‖ ≤ L.I.h*‖w‖ := by
    rw [←Prod.fst_sub,hdiff,norm_smul,Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (norm_fst_le _) hh
  have hphase : ‖z₁-zb‖ ≤ ‖w‖ := by
    rw [hdiff,Prod.norm_def]
    exact max_le
      ((by rw [norm_smul,Real.norm_of_nonneg hh]; exact
        (mul_le_of_le_one_left (norm_nonneg _) (hhτ.trans hτ₁)).trans (norm_fst_le _)))
      (norm_snd_le w)
  have hK : 0 ≤ max 1 Cf := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hδ.trans hτ₁) hK)
  rw [mul_one] at hexp
  constructor
  · change ‖(F.E.φ u L.I.b z₁).1-(F.E.φ u L.I.b zb).1‖ ≤ _
    refine (reference_position_propagation T pad Cf cf F.E h.env h.time L.I.b u
      ⟨hb₀,hbT⟩ huT z₁ zb).trans ?_
    calc
      _ ≤ L.I.h*‖w‖ + ‖w‖*Real.exp (max 1 Cf)*τ := add_le_add hpos
        (mul_le_mul (mul_le_mul hphase hexp (by positivity) (norm_nonneg _))
          hδ (abs_nonneg _) (by positivity))
      _ ≤ τ*‖w‖+‖w‖*Real.exp (max 1 Cf)*τ := by gcongr
      _ = _ := by unfold τ; ring
  · change ‖F.E.φ u L.I.b z₁-F.E.φ u L.I.b zb‖ ≤ _
    exact (nc_phase_propagation T pad Cf cf F.E h.env h.time L.I.b u
      ⟨hb₀,hbT⟩ huT z₁ zb).trans
      ((mul_le_mul hphase hexp (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _))

end ChaosF.S7
