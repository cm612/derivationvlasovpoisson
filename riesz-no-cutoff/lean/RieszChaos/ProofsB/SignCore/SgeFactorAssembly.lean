module

public import RieszChaos.ProofsB.SignCore.SgeFactorTrial
public import RieszChaos.ProofsB.SignCore.SgeSymbolTarget
public import RieszChaos.ProofsB.SignCore.SgeRestrict
public import RieszChaos.ProofsB.SignCore.SgeWeightTrial
public import RieszChaos.ProofsB.SignCore.SgmInputs

@[expose] public section

open Set Filter
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The symbol input in the sign argument follows from the path majorant and
the good-neighbourhood input. -/
theorem sge_factor_of_bounds (D : CutTrial) (hp : SgePathTarget D) (hb : sgm_nbhd D)
    (hS : ∀ J κ, 0 < κ → SgeSymbolTarget D J κ) :
    sgm_factor D := by
  intro r hr M
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨m₀,hm₀⟩ := hp r hr (M+1) n
  obtain ⟨κb,hκb,hnbhd⟩ := hb r hr
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨κp,hκp,hpath⟩ := hm₀ m hm
  refine ⟨min (min κp κb) predictionKappa, lt_min (lt_min hκp hκb) (by norm_num [predictionKappa]), ?_⟩
  intro κ hκ
  obtain ⟨δp,hδp,hpath⟩ := hpath κ ⟨hκ.1,hκ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨hsm,δs,hδs,C,hC,hjets⟩ := show SgeSymbolTarget D (M+1) κ from hS (M+1) κ hκ.1
  obtain ⟨Ns,hjets⟩ := eventually_atTop.mp hjets
  refine ⟨min δp δs,lt_min hδp hδs,fun δ₀ hδ₀ => ?_⟩
  obtain ⟨δb,hδb,hnb⟩ :=
    hnbhd κ ⟨hκ.1,hκ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ δ₀ hδ₀.1
  obtain ⟨δp',hδp',hpt⟩ := hpath δ₀ ⟨hδ₀.1,hδ₀.2.trans (min_le_left _ _)⟩
  refine ⟨min δb δp',lt_min hδb hδp',fun δ hδ => ?_⟩
  obtain ⟨Nb,hg⟩ := hnb δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨Np,B,hB,hP⟩ := hpt δ ⟨hδ.1,hδ.2.trans (min_le_right _ _)⟩
  obtain ⟨Nw,hw⟩ := eventually_atTop.mp (sge_trial_weight D r m hκ.1 δ δ₀)
  let N₀ := max (max Nb Np) (max Ns Nw)
  have hNb : Nb ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hNp : Np ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hNs : Ns ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hNw : Nw ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hgood (p : SgmPar D r N₀) (x : SgmX r) (hx : x ∈ sgmU δ δ₀ p) :=
    hg (sgeRestrict p hNb) x hx
  have w := hw N₀ hNw (fun p x hx => (hgood p x hx).2)
  refine ⟨N₀, fun a => sge_factor_trial D hκ.1.le (hκ.2.trans (min_le_right _ _)) a w ?_ hsm hC ?_⟩
  · intro e v
    have hside (p : SgmPar D r N₀) : (if v then sgaLeft (p.blocks e) else sgaRight (p.blocks e)) =
        sgaLeft (p.blocks e) ∨ (if v then sgaLeft (p.blocks e) else sgaRight (p.blocks e)) =
        sgaRight (p.blocks e) := by cases v <;> simp
    have hloc (p : SgmPar D r N₀) :=
      hP (sgeRestrict p hNp) e _ (hside p)
    refine ⟨fun p => (hloc p).1,B,hB,fun j hj hjM a p x hx => ?_⟩
    refine ((hloc p).2 x hx j (by omega) hjM a).trans ?_
    have hpow : (p.N : ℝ)^(-(κ/2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.hN.2) (by linarith [hκ.1])
    apply mul_le_mul_of_nonneg_right _ (w.nonneg _ _ _)
    exact mul_le_of_le_one_right hB (by split_ifs <;> first | exact le_rfl | exact hpow)
  · intro p e k hk x hx j hj
    exact hjets p.N (hNs.trans p.hN.1) δ₀ (hδ₀.2.trans (min_le_right _ _)) p.s p.hs n
      (by omega) _ _ k (sgmZ p x) (sgaLeft_ne_right (p.blocks e)) hk (hgood p x hx).1 (p.u e) (p.hu e) j hj

#print axioms sge_factor_of_bounds

end RieszChaos.ProofsB
