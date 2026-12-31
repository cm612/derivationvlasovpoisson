module

public import RieszChaos.ProofsB.SignCore.SgeDataLocal
public import RieszChaos.ProofsB.SignCore.SgeMarkEndpoint
public import RieszChaos.ProofsB.SignCore.SgeDetFinal
public import RieszChaos.ProofsB.SignCore.SgeDensity

/-! # Differential and density for the endpoint change of variables -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Metric
open scoped ContDiff

theorem sge_data_of_path (D : CutTrial) (hl : SgeLogBounds D) (hp : SgePathTarget D) (hb : sgm_nbhd D) :
    sgm_data D := by
  intro r hr M
  filter_upwards [sge_det_neighbourhood_rate_trial D r, sge_det_margin_trial D r]
    with n ht hd
  obtain ⟨m₀,hm₀⟩ := hp r hr (3*(M+1)+1) n
  obtain ⟨κb,hκb,hnbhd⟩ := hb r hr
  refine ⟨max m₀ 1,?_⟩
  intro m hm
  obtain ⟨κp,hκp,hpath⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  refine ⟨min (min κp κb) predictionKappa,
    lt_min (lt_min hκp hκb) (by norm_num [predictionKappa]), ?_⟩
  intro κ hκ
  have hk := le_min_iff.mp hκ.2
  obtain ⟨δp,hδp,hp'⟩ := hpath κ ⟨hκ.1,(le_min_iff.mp hk.1).1⟩
  obtain ⟨δs,hδs,hρ⟩ := sge_density D hl r M hκ.1
  refine ⟨min δp δs,lt_min hδp hδs,?_⟩
  intro δ₀ hδ₀
  obtain ⟨δb,hδb,hb'⟩ := hnbhd κ ⟨hκ.1,(le_min_iff.mp hk.1).2⟩ δ₀ hδ₀.1
  obtain ⟨δt,hδt,hpt⟩ := hp' δ₀ ⟨hδ₀.1,(le_min_iff.mp hδ₀.2).1⟩
  refine ⟨min δb δt / 2,by positivity,?_⟩
  intro δ hδ
  have hδ' : 0 < 2 * δ := by linarith [hδ.1]
  have hle : 2 * δ ≤ min δb δt := by linarith [hδ.2]
  obtain ⟨Nb,hg⟩ := hb' (2*δ) ⟨hδ',(le_min_iff.mp hle).1⟩
  obtain ⟨Np,C,hC,hP⟩ := hpt (2*δ) ⟨hδ',(le_min_iff.mp hle).2⟩
  obtain ⟨hy,B,hB,hcap⟩ := sge_mark_endpoint hC hP
  let N := max Nb Np
  have hg' (p : SgmPar D r N) (x) (hx : x ∈ sgmU (2*δ) δ₀ p) :=
    (hg (sgeRestrict p (le_max_left _ _)) x hx).1
  have hy' (p : SgmPar D r N) (x) (hx : x ∈ sgmU (2*δ) δ₀ p) :
      DifferentiableAt ℝ (sgmY n p) x :=
    ((hy (sgeRestrict p (le_max_right _ _))).contDiffAt
      (isOpen_thickening.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨Nt,hNt,K,hK,ht'⟩ := ht δ δ₀ N hg' hy'
  obtain ⟨Nd,hNd,hd'⟩ := hd δ δ₀ N hg' hy'
  have hN : N ≤ max Nt Nd := hNt.trans (le_max_left _ _)
  have hsmall : Np ≤ max Nt Nd := (le_max_right Nb Np).trans hN
  exact sge_data_local (D := D) (n := n) (M := M) (N₁ := max Nt Nd) (δ₀ := δ₀)
    hr ((le_max_right _ _).trans hm) hκ.1 hk.2 hδ.1
    (fun p => hg (sgeRestrict p ((le_max_left Nb Np).trans hN)))
    (fun p => hy (sgeRestrict p hsmall)) hB (fun p => hcap (sgeRestrict p hsmall))
    hK (fun p => hd' (sgeRestrict p (le_max_right _ _)))
    (fun p => ht' (sgeRestrict p (le_max_left _ _)))
    (hρ δ₀ ⟨hδ₀.1,(le_min_iff.mp hδ₀.2).2⟩ δ m)

#print axioms sge_data_of_path
end RieszChaos.ProofsB
