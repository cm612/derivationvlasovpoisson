module
public import RieszChaos.ProofsB.Mid.MidMutualSoftOuterFacts
public import RieszChaos.ProofsB.Mid.MidAnnulusDifference
public import RieszChaos.ProofsB.Mid.MidAnnulusChain
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- Exact decomposition of the physical mutual force respecting BOTH
soft spatial transitions. No sharp-outer substitution is made. -/
theorem mid_mutual_soft_split {α c B ν : ℝ} {χ : ℝ→ℝ} (hc : 0<c) (hcB : c≤B)
    (i k : Phase) :
    let Y := i.1-k.1
    let W := i.2-k.2
    rieszKernel α Y =
      midAnnulusRaw α χ c B ν i k+regularisedKernel α χ B Y+
      χ (‖Y‖/c)•rieszKernel α Y+χ (‖W‖/ν)•midAnnulusSpace α χ c B Y := by
  intro Y W
  rw [mid_annulus_raw_factor hc hcB,regularisedKernel_of_pos (hc.trans_le hcB)]
  change (rieszKernel α Y)=
    (1-χ (‖W‖/ν))•midAnnulusSpace α χ c B Y+
    (1-χ (‖Y‖/B))•rieszKernel α Y+χ (‖Y‖/c)•rieszKernel α Y+
    χ (‖W‖/ν)•midAnnulusSpace α χ c B Y
  rw [mid_annulus_space_eq hc hcB]
  simp only [smul_smul,←add_smul]
  have he : (1-χ (‖W‖/ν))*(χ (‖Y‖/B)-χ (‖Y‖/c))+(1-χ (‖Y‖/B))+
    χ (‖Y‖/c)+χ (‖W‖/ν)*(χ (‖Y‖/B)-χ (‖Y‖/c))=1 := by ring
  rw [he,one_smul]

/-- Pointwise exact supports for the unretained inner and slow terms.
Their first-row costs are estimated separately, retaining ν³. -/
theorem mid_mutual_small_support {α c B ν : ℝ} {χ : ℝ→ℝ} (hχ : SmoothCutoff χ)
    (hc : 0<c) (hcB : c≤B) (hν : 0<ν) (i k : Phase) :
    let Y := i.1-k.1
    let W := i.2-k.2
    ‖χ (‖Y‖/c)•rieszKernel α Y‖≤‖ind_Kin α (2*c) Y‖ ∧
    ‖χ (‖W‖/ν)•midAnnulusSpace α χ c B Y‖≤
      (if c≤‖Y‖ ∧ ‖Y‖≤2*B ∧ ‖W‖≤2*ν then ‖Y‖^(-α) else 0) := by
  intro Y W
  constructor
  · unfold ind_Kin
    split_ifs with hy
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.nonneg (by positivity))]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one (by positivity))
    · have ht : 2≤‖Y‖/c := (le_div_iff₀ hc).mpr (by linarith [lt_of_not_ge hy])
      rw [hχ.eq_zero _ ht,zero_smul,norm_zero]
  · have hk := mid_annulus_space_local_norm (α:=α) hχ hc hcB Y
    by_cases hw : ‖W‖≤2*ν
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.nonneg (by positivity))]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one (by positivity))).trans ?_
      simpa [hw] using hk
    · have ht : 2≤‖W‖/ν := (le_div_iff₀ hν).mpr (by linarith [lt_of_not_ge hw])
      rw [hχ.eq_zero _ ht,zero_smul,norm_zero]
      simp [hw]
end RieszChaos.ProofsB
