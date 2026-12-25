module

public import RieszChaos.ProofsB.InfoData.PerturbThirdJetLimit
public import RieszChaos.ProofsB.InfoData.PerturbTimedLinearJets

/-! # Position-only derivatives of the rescaled joint Picard iterates -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter Topology

theorem dense_phase_jet_from_joint_rank {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set P} (hs : IsOpen s) {p : P} (hp : p∈s)
    (U : ℕ→P×Phase→P×Phase) (φ : Phase→Phase) {K : ℝ} (hK : 1 ≤ K)
    (hReg : ∀ n,ContDiffOn ℝ 4 (U n) (s ×ˢ (univ : Set Phase)))
    (hBound : ∀ n j,1 ≤ j → j ≤ 4 → ∀ z : Phase,‖iteratedFDeriv ℝ j (U n) (p,z)‖ ≤ K^j)
    (hConv : TendstoUniformly (fun n z=>(U n (p,z)).2) φ atTop) :
    ContDiff ℝ 3 φ ∧ ∀ j : ℕ,1 ≤ j → j ≤ 3 → ∀ z,‖iteratedFDeriv ℝ j φ z‖ ≤ K^j := by
  let A (z : Phase) : P×Phase := (p,z)
  let L := ContinuousLinearMap.inr ℝ P Phase
  let M := ContinuousLinearMap.snd ℝ P Phase
  let f (n : ℕ) (z : Phase) := (U n (p,z)).2
  have hA : ContDiff ℝ 4 A := contDiff_const.prodMk contDiff_id
  have hMap : MapsTo A (univ : Set Phase) (s ×ˢ (univ : Set Phase)) :=
    fun z _=>⟨hp,mem_univ z⟩
  have hF (n : ℕ) : ContDiff ℝ 4 (f n) :=
    contDiffOn_univ.mp (M.contDiff.comp_contDiffOn ((hReg n).comp hA.contDiffOn hMap))
  have hJ (n j : ℕ) (hj₀ : 1 ≤ j) (hj₄ : j ≤ 4) (z : Phase) :
      ‖iteratedFDeriv ℝ j (f n) z‖ ≤ K^j := by
    let V := (fun q : P×Phase=>(p,0)+q) ⁻¹' (s ×ˢ (univ : Set Phase))
    have hV : IsOpen V := (hs.prod isOpen_univ).preimage (continuous_const.add continuous_id)
    let g := fun q : P×Phase=>U n ((p,0)+q)
    have hg : ContDiffOn ℝ 4 g V :=
      (hReg n).comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
    have hEqL (z : Phase) : ((p,0):P×Phase)+L z=(p,z) := by simp [L]
    have hZ (z : Phase) : L z∈V := by
      change ((p,0):P×Phase)+L z∈s ×ˢ (univ : Set Phase)
      rw [hEqL]
      exact ⟨hp,mem_univ z⟩
    have hz : L z∈V := hZ z
    have hpre : L ⁻¹' V=univ := eq_univ_of_forall hZ
    have hEq : f n = M ∘ (g ∘ L) := by
      funext z
      change _=(U n (((p,0):P×Phase)+L z)).2
      rw [hEqL]
    have hC : ContDiff ℝ 4 (g ∘ L) :=
      contDiffOn_univ.mp (hg.comp L.contDiff.contDiffOn (hpre ▸ mapsTo_preimage L V))
    rw [hEq,M.iteratedFDeriv_comp_left hC.contDiffAt (by exact_mod_cast hj₄)]
    rw [← iteratedFDerivWithin_univ,← hpre,
      L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn (hpre ▸ uniqueDiffOn_univ) hz
        (by exact_mod_cast hj₄),iteratedFDerivWithin_of_isOpen j hV hz]
    unfold g
    rw [iteratedFDeriv_comp_add_left]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P Phase
    have hL' : ‖L‖^j ≤ 1 := pow_le_one₀ (norm_nonneg L) hL
    rw [hEqL]
    exact (mul_le_of_le_one_right (norm_nonneg _) hL').trans (hBound n j hj₀ hj₄ z)
  obtain ⟨H₁,H₂⟩ := w1_third_jet_limit f φ (fun _=>univ) (fun _ _ _=>Subset.rfl)
    (fun _=>isOpen_univ) (fun _=>convex_univ) 1 one_pos
    (fun _ _ _=>subset_univ _) K hK (fun n=>(hF n).contDiffOn)
    (fun j hj hj' n x _=>hJ n j hj hj' x) hConv.tendstoUniformlyOn
  exact ⟨contDiffOn_univ.mp H₁,fun j hj hj' z=>H₂ j hj hj' z (mem_univ _)⟩

end RieszChaos.ProofsB
