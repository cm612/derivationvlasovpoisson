module
public import ChaosF.Barrier.Flow.Glue

@[expose] public section
namespace ChaosF.BarrierProofs
open ChaosF CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

theorem bf_shifted_entire {N : ℕ} {K : Pos→Pos} {Z : Config N} {γ : ℝ→Config N}
    (hγ : General.IsEntire K Z γ) (s : ℝ) :
    General.IsEntire K (γ s) (fun t=>γ (t+s)) := by
  exact ⟨by simp,fun t=>hγ.2.1 _,fun t=>(hγ.2.2 (t+s)).comp_add_const t s⟩

theorem bf_group_of_unique {N : ℕ} (K : Pos→Pos)
    (hu : ∀ Z : Config N,Z∈General.goodInitial K→∃! γ,General.IsEntire K Z γ) :
    ∀ s t (Z : Config N),General.flow K s (General.flow K t Z)=General.flow K (s+t) Z := by
  classical
  intro s t Z
  by_cases hz : Z∈General.goodInitial K
  · have hshift := bf_shifted_entire (bf_chosen_entire hz) t
    have hz' := bf_flow_good hz t
    exact congrFun ((hu (General.flow K t Z) hz').unique (bf_chosen_entire hz') hshift) s
  · simp [General.flow,hz]

theorem bf_flow_joint_of_eventual {N : ℕ} (K : Pos→Pos) (Φ : ℕ→ℝ→Config N→Config N)
    (hm : MeasurableSet (General.goodInitial (N:=N) K))
    (hcont : ∀ n,Continuous (fun p : ℝ×Config N=>Φ n p.1 p.2))
    (hevent : ∀ Z : Config N,Z∈General.goodInitial K→∀ m : ℕ,∃ n₀ : ℕ,∀ n≥n₀,
      ∀ t∈Icc (-(m:ℝ)) m,Φ n t Z=General.flow K t Z) :
    Measurable (fun p : ℝ×Config N=>General.flow K p.1 p.2) := by
  classical
  let F := fun n (p : ℝ×Config N)=>if p.2∈General.goodInitial K then Φ n p.1 p.2 else p.2
  have hF : ∀ n,Measurable (F n) := fun n=>Measurable.ite (measurable_snd hm) (hcont n).measurable measurable_snd
  apply measurable_of_tendsto_metrizable hF
  apply tendsto_pi_nhds.mpr
  intro p
  apply Tendsto.congr' _ tendsto_const_nhds
  by_cases hz : p.2∈General.goodInitial K
  · obtain ⟨m,hm⟩ := exists_nat_ge |p.1|
    obtain ⟨n,hn⟩ := hevent p.2 hz m
    filter_upwards [eventually_ge_atTop n] with k hk
    simp only [F,if_pos hz]
    exact (hn k hk p.1 (abs_le.mp hm)).symm
  · exact Eventually.of_forall fun n=>by simp [F,General.flow,hz]

theorem bf_volume_le_of_eventual {N : ℕ} (K : Pos→Pos) (Φ : ℕ→ℝ→Config N→Config N)
    (hnull : volume (General.goodInitial (N:=N) K)ᶜ=0)
    (hmp : ∀ n t,MeasurePreserving (Φ n t) volume volume)
    (hevent : ∀ Z : Config N,Z∈General.goodInitial K→∀ m : ℕ,∃ n₀ : ℕ,∀ n≥n₀,
      ∀ t∈Icc (-(m:ℝ)) m,Φ n t Z=General.flow K t Z)
    (t : ℝ) (U : Set (Config N)) (hU : MeasurableSet U) :
    volume ((General.flow K t) ⁻¹' U)≤volume U := by
  let G := fun n=>Φ n t
  let E := fun k : ℕ=>{Z : Config N|∀ n≥k,G n Z=General.flow K t Z}
  have hm : Monotone E := fun a b hab z hz n hn=>hz n (hab.trans hn)
  obtain ⟨m,hm'⟩ := exists_nat_ge |t|
  have hgood : ∀ᵐ Z : Config N ∂(volume : Measure (Config N)),Z∈General.goodInitial K := ae_iff.mpr hnull
  have hae : ∀ᵐ z ∂(volume : Measure (Config N)),z∈⋃ k,E k := by
    filter_upwards [hgood] with z hz
    obtain ⟨k,hk⟩ := hevent z hz m
    exact mem_iUnion.mpr ⟨k,fun n hn=>hk n hn t (abs_le.mp hm')⟩
  have he : (⋃ k,((General.flow K t) ⁻¹' U)∩E k)=((General.flow K t) ⁻¹' U)∩⋃ k,E k :=
    (inter_iUnion _ _).symm
  rw [←Measure.measure_inter_eq_of_ae hae,inter_comm,←he]
  rw [(show Monotone (fun k=>((General.flow K t) ⁻¹' U)∩E k) from fun a b hab z hz=>⟨hz.1,hm hab hz.2⟩).measure_iUnion]
  refine iSup_le fun k=>?_
  have hsub : ((General.flow K t) ⁻¹' U)∩E k⊆(G k) ⁻¹' U := by
    intro z hz
    have h := hz.2 k le_rfl
    change G k z∈U
    rw [h]
    exact hz.1
  exact (measure_mono hsub).trans_eq ((hmp k t).measure_preimage hU.nullMeasurableSet)

theorem bf_flow_general (K : Pos→Pos) (hK : General.FlowKernel K) (N : ℕ) (hN : 1≤N) :
    MeasurableSet (General.goodInitial (N:=N) K)∧volume (General.goodInitial (N:=N) K)ᶜ=0∧
    (∀ Z : Config N,Z∈General.goodInitial K→∃! γ,General.IsEntire K Z γ)∧
    Measurable (fun p : ℝ×Config N=>General.flow K p.1 p.2)∧
    (∀ s t (Z : Config N),General.flow K s (General.flow K t Z)=General.flow K (s+t) Z)∧
    ∀ t,MeasurePreserving (General.flow (N:=N) K t) volume volume := by
  obtain ⟨k,hk0,hk⟩ := hK.radial
  obtain ⟨Φ,hΦ⟩ := bf_family_exists K k hk0 hk hK N
  obtain ⟨_,hm,hnull,hu⟩ := bf_good_characterize K k hk0 hk hK hN Φ hΦ
  have hevent (Z : Config N) (hZ : Z∈General.goodInitial K) (m : ℕ) :
      ∃ n₀ : ℕ,∀ n≥n₀,∀ t∈Icc (-(m:ℝ)) m,Φ n t Z=General.flow K t Z := by
    obtain ⟨n,hn⟩ := bf_entire_regular_eventually K k hk0 hk hK Φ hΦ (bf_chosen_entire hZ) m
    exact ⟨n,fun n' hn' t ht=>(hn n' hn').2 t ht⟩
  have hjoint := bf_flow_joint_of_eventual K Φ hm hΦ.cont hevent
  have hgrp := bf_group_of_unique K hu
  refine ⟨hm,hnull,hu,hjoint,hgrp,fun t=>?_⟩
  have hmeas : Measurable (General.flow (N:=N) K t) := hjoint.comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas,?_⟩
  ext U hU
  rw [Measure.map_apply hmeas hU]
  refine le_antisymm (bf_volume_le_of_eventual K Φ hnull hΦ.mp hevent t U hU) ?_
  have h := bf_volume_le_of_eventual K Φ hnull hΦ.mp hevent (-t) (General.flow K t ⁻¹' U) (hmeas hU)
  have he : (General.flow K (-t)) ⁻¹' (General.flow K t ⁻¹' U)=U := by
    ext z
    change General.flow K t (General.flow K (-t) z)∈U↔z∈U
    rw [hgrp,add_neg_cancel,bf_flow_zero]
  rwa [he] at h

end ChaosF.BarrierProofs
