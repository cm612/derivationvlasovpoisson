module

public import RieszChaos.ProofsB.SignCore.SgmCDefs

/-! # C2, part (b): the multipliers do not depend on the varied marks -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

variable {N r : ℕ}

/-- Labels which are not right marks keep their background value. -/
theorem sgmc2_config_off (row : ScalesRow) (blocks : Fin r → SignBlock N)
    (hdisj : SignBlocksDisjoint blocks) (Z : Config N) (w : Fin r → Phase) (e : Fin r)
    (m : Fin N) (hm : m ∈ (blocks e).indices) (hne : m ≠ sgaRight (blocks e)) :
    sgaConfig row blocks Z w m = Z m := by
  unfold sgaConfig
  apply Function.extend_apply'
  rintro ⟨f, hf⟩
  change sgaRight (blocks f) = m at hf
  by_cases hfe : f = e
  · subst hfe
    exact hne hf.symm
  · have hd := hdisj hfe
    exact Finset.disjoint_left.mp hd (sgaRight_mem (blocks f))
      (by rw [hf]; exact hm)

/-- The multiplier of a block is unchanged by the varied right marks. -/
theorem sgmc2_mult_config (row : ScalesRow) (blocks : Fin r → SignBlock N)
    (hdisj : SignBlocksDisjoint blocks) (Z : Config N) (w : Fin r → Phase) (e : Fin r) :
    (blocks e).multiplierApply (sgaConfig row blocks Z w) = (blocks e).multiplierApply Z := by
  cases hb : blocks e with
  | pair i j hij => simp [SignBlock.multiplierApply]
  | triple i j k hij hik hjk Θ =>
    have hi : sgaConfig row blocks Z w i = Z i :=
      sgmc2_config_off row blocks hdisj Z w e i (by rw [hb]; simp [SignBlock.indices])
        (by rw [hb]; exact hij)
    have hk : sgaConfig row blocks Z w k = Z k :=
      sgmc2_config_off row blocks hdisj Z w e k (by rw [hb]; simp [SignBlock.indices])
        (by rw [hb]; exact hjk.symm)
    simp only [SignBlock.multiplierApply]
    rw [hi, hk]

/-- The product of the multipliers at the varied configuration is the background product,
for every varied point: this is the constancy in `x` of the multiplier factor. -/
theorem sgmc2_T_eq {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀) (x : SgmX r) :
    sgmcT p.blocks (sgmZ p x) = sgmcT p.blocks p.Z := by
  unfold sgmcT sgmZ
  simp only [sgmc2_mult_config D.row p.blocks p.disj p.Z _]

end RieszChaos.ProofsB
