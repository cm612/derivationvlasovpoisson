module
public import RieszChaos.ProofsB.InfoData.PerturbJointPotential
public import RieszChaos.ProofsB.InfoData.PerturbActualPicardLimit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Restrict rescaled joint fourth jets to the physical phase point
and original parameter. Exactly m^(9j) is incurred at order j,
with no dimension factor and no dependence on the chosen phase point. -/
theorem w1_rescaled_jet_extract (m ell : ℕ) (hm : 1≤m) (a K : ℝ) (hK : 1≤K)
    (g : ParameterSpace ell×Phase→ParameterSpace ell×Phase)
    (hg : ContDiffOn ℝ 4 g ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0))
    (hb : ∀ j : ℕ,1≤j→j≤4→∀ q∈((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0),
      ‖iteratedFDeriv ℝ j g q‖≤K^j) :
    ∀ z,(ContDiffOn ℝ 4 (fun η : ParameterSpace ell=>(g (((m:ℝ)^9) • η,z)).2) (w1ReserveBox a ell 0)) ∧
      ∀ j : ℕ,1≤j→j≤4→∀ η∈w1ReserveBox a ell 0,‖iteratedFDeriv ℝ j
        (fun ξ : ParameterSpace ell=>(g (((m:ℝ)^9) • ξ,z)).2) η‖≤(K*(m:ℝ)^9)^j := by
  let P := ParameterSpace ell
  let V := P×Phase
  let S := w1_jointParamScale m ell
  let U := S ⁻¹' w1ReserveBox a ell 0
  let R := w1ReserveBox a ell 0
  let c := (m:ℝ)^9
  have hc : 0<c := pow_pos (by exact_mod_cast (show 0<m by omega)) _
  have hU : IsOpen U := (w1_reserve_open a ell 0).preimage S.continuous
  have hR : IsOpen R := w1_reserve_open a ell 0
  intro z
  let L : P→L[ℝ] V := c • ContinuousLinearMap.inl ℝ P Phase
  let b : V := (0,z)
  let M : V→L[ℝ] Phase := ContinuousLinearMap.snd ℝ P Phase
  let f := fun q : V=>g (b+q)
  have hLq (q : P) : L q=(c • q,(0:Phase)) := by
    simp only [L]
    change c • (q,(0:Phase))=(c • q,0)
    rw [Prod.smul_def,smul_zero]
  have hL : ‖L‖≤c := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro q
    rw [hLq]
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  have he (q : P) : b+L q=(c • q,z) := by
    rw [hLq]
    change ((0:P),z)+(c • q,(0:Phase))=_
    simp
  have hSL (q : P) : S (b+L q)=q := by
    rw [he]
    change c⁻¹ • (c • q)=q
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hpre : L ⁻¹' ((fun q : V=>b+q) ⁻¹' U)=R := by
    ext q
    change S (b+L q)∈R ↔ q∈R
    rw [hSL]
  let U' := (fun q : V=>b+q) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hf : ContDiffOn ℝ 4 f U' := hg.comp (contDiff_const.add contDiff_id).contDiffOn
    (mapsTo_preimage _ _)
  have hcomp : ContDiffOn ℝ 4 (f ∘ L) R := hf.comp L.contDiff.contDiffOn (hpre ▸ mapsTo_preimage L U')
  have heq : (fun η : P=>(g (c • η,z)).2)=M ∘ (f ∘ L) := by funext q; change _=(g (b+L q)).2; rw [he]
  refine ⟨heq.symm ▸ M.contDiff.comp_contDiffOn hcomp,?_⟩
  intro j hj hj4 η hη
  have hη' : L η∈U' := by rw [←Set.mem_preimage,hpre]; exact hη
  have hη'' : b+L η∈U := hη'
  rw [heq,M.iteratedFDeriv_comp_left (hcomp.contDiffAt (hR.mem_nhds hη)) (by exact_mod_cast hj4)]
  rw [←iteratedFDerivWithin_of_isOpen j hR hη,←hpre,
    L.iteratedFDerivWithin_comp_right hf hU'.uniqueDiffOn (hpre ▸ hR.uniqueDiffOn) hη' (by exact_mod_cast hj4),
    iteratedFDerivWithin_of_isOpen j hU' hη']
  unfold f
  rw [iteratedFDeriv_comp_add_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin, mul_pow]
  exact mul_le_mul (hb j hj hj4 _ hη'') (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity)

end RieszChaos.ProofsB
