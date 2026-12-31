module
public import RieszChaos.ProofsB.SignCore.SgePathMarkDerivative
public import RieszChaos.ProofsB.SignCore.SgePathRequired
public import RieszChaos.ProofsB.SignCore.SgePathTrial
public import RieszChaos.ProofsB.SignCore.SgeCollapseHull
public import RieszChaos.ProofsB.SignCore.SgmInputs

@[expose] public section
open Filter Set Finset

namespace RieszChaos.ProofsB

/-- The uniform path bounds in the varied marks, including the gain for a
derivative meeting another block. -/
theorem sge_path_target_of_nbhd (D : CutTrial) (hnbhd : sgm_nbhd D)
    (hcontract : ∀ {r N₀ : ℕ} (κ : ℝ) (p : SgmPar D r N₀) (x : SgmX r),
      sgmW₀ κ p x = fun e => 2 * sgeBlockWeight κ D.row p.N D.flow.Φ p.s (sgmZ p x) p.blocks e) :
    SgePathTarget D := by
  classical
  intro r hr J n
  let J' := max J 1
  let W := sgePathBudget J' (n+n)
  have hJ' : 1 ≤ J' := le_max_right _ _
  refine ⟨W, fun m hm => ?_⟩
  obtain ⟨κb, hκb, hnb⟩ := hnbhd r hr
  refine ⟨min κb (predictionKappa / 2), lt_min hκb (by norm_num [predictionKappa]), ?_⟩
  intro κ hκ
  have hκK : κ < predictionKappa := by
    have hh := hκ.2.trans (min_le_right _ _)
    have hp : 0 < predictionKappa := by norm_num [predictionKappa]
    linarith
  have hκL : κ / 2 < predictionKappa := by linarith [hκ.1]
  obtain ⟨B, hB, hraw⟩ := sge_path_trial_all D J' n hJ' (div_nonneg hκ.1.le (by norm_num)) hκL
  obtain ⟨C, hC, hcollapse⟩ := sge_labelAn_le_block W
  obtain ⟨Nraw, hNraw⟩ := eventually_atTop.1
    (hraw.and ((sge_label_edge (flow := D.flow) (χ := D.χ) D.hrow hκL (C := 1) zero_le_one).and
      (sge_label_edge (flow := D.flow) (χ := D.χ) D.hrow hκK (C := 1) zero_le_one)))
  refine ⟨1, zero_lt_one, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨δ₂, hδ₂, hgood⟩ := hnb κ ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩ δ₀ hδ₀.1
  refine ⟨δ₂, hδ₂, fun δ hδ => ?_⟩
  obtain ⟨Ngood, hNgood⟩ := hgood δ hδ
  refine ⟨max Nraw Ngood, B*C, mul_nonneg (zero_le_one.trans hB) hC, ?_⟩
  intro p e k hk
  refine ⟨(sge_path_mark_smooth n p e hk).contDiffOn, ?_⟩
  intro x hx j hj hjJ a
  let q : SgmPar D r Ngood :=
    ⟨p.N, ⟨(le_max_right Nraw Ngood).trans p.hN.1, p.hN.2⟩,
      p.s, p.hs, p.blocks, p.disj, p.u, p.hu, p.Z⟩
  have hq := (hNgood q x (show x ∈ sgmU δ δ₀ q from hx)).1
  have hg : PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow p.s p.N (sgmZ p x) := hq.1
  obtain ⟨hpath, hlow, hhigh⟩ := hNraw p.N ((le_max_left Nraw Ngood).trans p.hN.1)
  have hlow' := hlow p.s (sgmZ p x) hg
  have hhigh' := hhigh p.s (sgmZ p x) hg
  have hρ : (p.N : ℝ) ^ (-(predictionKappa - κ/2) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.hN.2) (by linarith)
  let A := insert k (sgeDirLabels (sgePathDirections p a))
  let E := insert e (sgeDirLabels a)
  let gain : ℝ := if ∀ i, (a i).1 = e then 1 else (p.N : ℝ) ^ (-(κ / 2))
  have hA := hcollapse p.hN.2 p.blocks hκ.1.le D.row D.flow.Φ p.s (sgmZ p x)
    hρ hlow' hhigh'.le_one A E (sge_path_required_image p hk a)
  have he : E.card ≤ 1 ↔ ∀ i, (a i).1 = e := sge_path_required_small e a
  have hgain : (if E.card ≤ 1 then 1 else (p.N : ℝ) ^ (-(κ / 2))) = gain := by
    unfold gain
    by_cases h : E.card ≤ 1
    · rw [if_pos h, if_pos (he.mp h)]
    · rw [if_neg h, if_neg fun h' => h (he.mpr h')]
  rw [hgain] at hA
  have hW : sgwBlock (sgeBlockWeight κ D.row p.N D.flow.Φ p.s (sgmZ p x) p.blocks) W E ≤
      sgmW κ m p E x := by
    have hω (f : Sym2 (Fin r ⊕ SgeOther p.blocks)) :
        0 ≤ sgeBlockWeight κ D.row p.N D.flow.Φ p.s (sgmZ p x) p.blocks f :=
      sge_collapse_nonneg p.blocks (sge_labelWeight_nonneg κ D.row p.hN.2 D.flow.Φ p.s (sgmZ p x)) f
    rw [sgmW, hcontract]
    exact sge_block_mono_hull hω (fun f => le_mul_of_one_le_left (hω f) (by norm_num)) hm E
  have hGAIN : 0 ≤ gain := by
    unfold gain
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDeriv := hpath p.s p.hs _ _ (sgmZ p x) (sgaLeft_ne_right _) hg k hk
    (p.u e) (p.hu e) j hj (hjJ.trans (le_max_left J 1)) (sgePathDirections p a)
  rw [sge_path_mark_deriv n p e hk x j a]
  refine hDeriv.trans ((mul_le_mul_of_nonneg_left (hA.trans
    (mul_le_mul_of_nonneg_left hW (mul_nonneg hC hGAIN))) (zero_le_one.trans hB)).trans_eq ?_)
  change B * (C * gain * sgmW κ m p E x) = B * C * gain * sgmW κ m p E x
  ring

#print axioms sge_path_target_of_nbhd

end RieszChaos.ProofsB
