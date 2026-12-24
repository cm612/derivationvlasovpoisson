module
public import ChaosF.Setting.General
public import CoulombCutoff.Infra.Flow.Density

@[expose] public section
namespace ChaosF.BarrierProofs
open ChaosF MeasureTheory Set
open scoped ENNReal

theorem bf_chosen_entire {N : ℕ} {K : Pos→Pos} {Z : Config N} (hZ : Z∈General.goodInitial K) :
    General.IsEntire K Z (fun t=>General.flow K t Z) := by
  classical
  simp only [General.flow,dif_pos hZ]
  exact Classical.choose_spec hZ

theorem bf_flow_zero {N : ℕ} (K : Pos→Pos) (Z : Config N) :
    General.flow K 0 Z=Z := by
  classical
  by_cases hZ : Z∈General.goodInitial K
  · exact (bf_chosen_entire hZ).1
  · simp [General.flow,hZ]

theorem bf_flow_good {N : ℕ} {K : Pos→Pos} {Z : Config N} (hZ : Z∈General.goodInitial K) (t : ℝ) :
    General.flow K t Z∈General.goodInitial K := by
  obtain ⟨h0,hd,hder⟩ := bf_chosen_entire hZ
  refine ⟨fun s=>General.flow K (s+t) Z,?_,fun s=>hd (s+t),?_⟩
  · simp
  · intro s
    exact (hder (s+t)).comp_add_const s t

theorem bf_density_of_flow (K : Pos→Pos) (N : ℕ) (f : ℝ→Phase→ℝ)
    (hf : Continuous (f 0)) (hf0 : ∀ z,0≤f 0 z) (hfi : Integrable (f 0) volume)
    (hf1 : ∫ z,f 0 z=1)
    (hm : MeasurableSet (General.goodInitial (N:=N) K))
    (hnull : volume (General.goodInitial (N:=N) K)ᶜ=0)
    (hjoint : Measurable (fun p : ℝ×Config N=>General.flow K p.1 p.2))
    (hgrp : ∀ s t (Z : Config N),General.flow K s (General.flow K t Z)=General.flow K (s+t) Z)
    (hpres : ∀ t,MeasurePreserving (General.flow (N:=N) K t) volume volume) :
    General.DensityVersion K f N := by
  classical
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := by
    refine ⟨?_⟩
    unfold CoulombCutoff.initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0),hf1,ENNReal.ofReal_one]
  refine ⟨?_,?_,?_,?_⟩
  · unfold General.particleDensity
    refine Measurable.ite (measurable_snd hm) (Finset.measurable_prod _ fun i _=>
      hf.measurable.comp ((measurable_pi_apply i).comp (hjoint.comp
        ((measurable_fst.neg).prodMk measurable_snd)))) measurable_const
  · intro t
    haveI : IsProbabilityMeasure (productLaw f 0 N) := by
      change IsProbabilityMeasure (CoulombCutoff.initialLaw (f 0) N)
      unfold CoulombCutoff.initialLaw
      infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (hpres t).measurable.aemeasurable).mpr inferInstance
  · intro t
    let Φ := General.flow (N:=N) K
    let e : Config N≃ᵐConfig N := {
      toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun z=>by dsimp [Φ];rw [hgrp,neg_add_cancel,bf_flow_zero]
      right_inv := fun z=>by dsimp [Φ];rw [hgrp,add_neg_cancel,bf_flow_zero]
      measurable_toFun := (hpres t).measurable
      measurable_invFun := (hpres (-t)).measurable }
    change (CoulombCutoff.initialLaw (f 0) N).map (Φ t)=_
    rw [CoulombCutoff.initialLaw_eq_withDensity hf.measurable,
      CoulombCutoff.map_withDensity_of_measurePreserving (hpres t) e.measurableEmbedding e.left_inv]
    apply withDensity_congr_ae
    have hae : ∀ᵐ z ∂(volume : Measure (Config N)),z∈General.goodInitial K := ae_iff.mpr hnull
    filter_upwards [hae] with z hz
    simp only [Function.comp_apply,General.particleDensity,if_pos hz]
    change (∏ i,ENNReal.ofReal (f 0 (Φ (-t) z i)))=ENNReal.ofReal (∏ i,f 0 (Φ (-t) z i))
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _=>hf0 _)).symm
  · intro t Z hZ
    have hz := bf_flow_good hZ t
    simp only [General.particleDensity,if_pos hz]
    rw [hgrp,neg_add_cancel,bf_flow_zero]

end ChaosF.BarrierProofs
