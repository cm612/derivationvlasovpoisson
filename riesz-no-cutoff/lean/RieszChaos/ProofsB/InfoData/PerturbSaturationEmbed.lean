module
public import RieszChaos.ProofsB.InfoData.PerturbParameterSaturation

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Positive derivatives of a continuous linear map have uniformly
bounded norm, including the identically vanishing higher jets. -/
theorem w1_linear_positive_jet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E→L[ℝ] F) (j : ℕ) (hj : 1≤j) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y=>L y) x‖≤‖L‖ := by
  rcases eq_or_lt_of_le hj with rfl|hlt
  · rw [norm_iteratedFDeriv_one,L.fderiv]
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    subst j
    rw [iteratedFDeriv_succ_eq_comp_right,show fderiv ℝ (fun y=>L y)=fun _=>L from funext fun _=>L.fderiv]
    simp only [Function.comp_apply,iteratedFDeriv_const_of_ne (by omega : r≠0),LinearIsometryEquiv.norm_map,Pi.zero_apply]
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro v
    simp
    positivity

/-- Pairing two multilinear maps preserves a simultaneous norm bound
(up to max), with the product norm on the target. -/
theorem w1_multilinear_prod_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j=>E) F)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin j=>E) G) :
    ‖A.prod B‖≤max ‖A‖ ‖B‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (le_trans (norm_nonneg _) (le_max_left _ _))
  intro v
  change max ‖A v‖ ‖B v‖≤max ‖A‖ ‖B‖*∏ i,‖v i‖
  exact max_le ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Embed a parameter saturation into the joint position/velocity
space. All its positive jets are bounded; the position map is linear,
so the unbounded translational coordinate causes no difficulty. -/
theorem w1_saturation_embed_jets (ell k : ℕ) (σ : ParameterSpace ell→ParameterSpace ell)
    (hc : ContDiff ℝ k σ) (hσ : ∃ R : ℝ,∀ j≤k,1≤j→∀ p,‖iteratedFDeriv ℝ j σ p‖≤R) :
    let L := fun p : ParameterSpace ell×Phase=>(σ p.1,position p.2)
    ContDiff ℝ k L ∧ ∃ R : ℝ,∀ j≤k,1≤j→∀ p,‖iteratedFDeriv ℝ j L p‖≤R := by
  dsimp only
  obtain ⟨R,hR⟩ := hσ
  let V := ParameterSpace ell×Phase
  let A := ContinuousLinearMap.fst ℝ (ParameterSpace ell) Phase
  let B := (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ (ParameterSpace ell) Phase)
  have hA : ‖A‖≤1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hB : ‖B‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))
  have hAc : ContDiff ℝ k (σ ∘ A) := hc.comp A.contDiff
  have hBc : ContDiff ℝ k B := B.contDiff
  refine ⟨hAc.prodMk hBc, max R 1,?_⟩
  intro j hj hj1 p
  have hEq : (fun p : V=>(σ p.1,position p.2))=fun p=>(σ (A p),B p) := rfl
  rw [hEq]
  change ‖iteratedFDeriv ℝ j (fun x => ((σ ∘ A) x,B x)) p‖≤_
  rw [iteratedFDeriv_prodMk (hAc.contDiffAt) hBc.contDiffAt (by exact_mod_cast hj)]
  refine (w1_multilinear_prod_bound _ _).trans (max_le ?_ ?_)
  · change ‖iteratedFDeriv ℝ j (σ ∘ A) p‖≤_
    rw [A.iteratedFDeriv_comp_right hc p (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans
      ((hR j hj hj1 _).trans (le_max_left _ _))
  · exact (w1_linear_positive_jet B j hj1 p).trans (hB.trans (le_max_right _ _))

end RieszChaos.ProofsB
