module

public import RieszChaos.ProofsB.SignCore.SgeContract
public import RieszChaos.ProofsB.SignCore.SgeMarks
public import RieszChaos.ProofsB.SignCore.SgeWeightStable
public import RieszChaos.ProofsB.Cut.PathTrial

/-! # Neighbourhood of the strict good set -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set Metric

theorem sge_nbhd (D : CutTrial) : sgm_nbhd D := by
  obtain ⟨ε,hε,he⟩ := sge_good_row_near D.hα D.hχ (cut_path_trial D)
    D.flow D.row D.hrow D.hd
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  intro r _
  refine ⟨predictionKappa / 4, by norm_num [predictionKappa], ?_⟩
  intro κ hκ δ₀ _
  have hb := sge_basis_pos
  refine ⟨min ε (1 / 4) / sgeBasisCost, by positivity, ?_⟩
  intro δ hδ
  obtain ⟨N₀,hN₀,hc⟩ := ((eventually_ge_atTop n).and
    (sge_contract_good D hκ.1 hκ.2)).exists
  refine ⟨N₀, fun p x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  have h := (le_div_iff₀ hb).mp (hxy.le.trans hδ.2)
  have hg : sgmZ p x ∈ cut_chart_good D p.s p.N :=
    hn p.N (hN₀.trans p.hN.1) p.s p.hs (sgmZ p y) (sgmZ p x) hy.1
      (fun i => (sge_config_lip p x y i).trans (le_min_iff.mp h).1)
  exact ⟨⟨hg, sge_config_bracket p x y (le_min_iff.mp h).2 hy⟩, hc p x hg⟩

#print axioms sge_nbhd
end RieszChaos.ProofsB
