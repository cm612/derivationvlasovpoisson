module

public import ChaosF.Setting.General
public import ChaosF.Barrier.Flow.Assembly
public import CoulombCutoff.Infra.Probability.Entropy
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, main_result: densities, flow permutation equivariance (F1, F2, F3)

Data-agnostic statements for a general pair force `K` (`General.FlowKernel K`).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter Topology
open scoped ENNReal

/-- A one-particle density: measurable, strictly positive, integrable, of total mass one. -/
structure fin_Dens (f : ℝ → Phase → ℝ) (t : ℝ) : Prop where
  meas : Measurable (f t)
  pos : ∀ z, 0 < f t z
  int : Integrable (f t) volume
  one : ∫ z, f t z = 1

/-- **F1**: the slices of the datum in the padded window are densities. -/
theorem fin_dens_chaos {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : fin_Dens f t := by
  have hc : Continuous (f t) := by
    have hh := hf.smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => (show (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) from ⟨ht, mem_univ _⟩))
    exact hh
  exact ⟨hc.measurable, hf.positive t ht, (hf.probability t ht).1, (hf.probability t ht).2⟩

/-- **F2**: the density version of `F_N(t)` for a general force. -/
theorem fin_density {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {N : ℕ}
    (h0 : fin_Dens f 0) (hN : 1 ≤ N) : General.DensityVersion K f N := by
  classical
  obtain ⟨hm, hnull, _, hjoint, hgrp, hpres⟩ := BarrierProofs.bf_flow_general K hK N hN
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := by
    refine ⟨?_⟩
    unfold CoulombCutoff.initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h0.int (ae_of_all _ fun z => (h0.pos z).le), h0.one,
      ENNReal.ofReal_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold General.particleDensity
    refine Measurable.ite (measurable_snd hm) (Finset.measurable_prod _ fun i _ =>
      h0.meas.comp ((measurable_pi_apply i).comp (hjoint.comp
        ((measurable_fst.neg).prodMk measurable_snd)))) measurable_const
  · intro t
    haveI : IsProbabilityMeasure (productLaw f 0 N) := by
      change IsProbabilityMeasure (CoulombCutoff.initialLaw (f 0) N)
      unfold CoulombCutoff.initialLaw
      infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (hpres t).measurable.aemeasurable).mpr inferInstance
  · intro t
    let Φ := General.flow (N := N) K
    let e : Config N ≃ᵐ Config N := {
      toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun z => by dsimp [Φ]; rw [hgrp, neg_add_cancel, BarrierProofs.bf_flow_zero]
      right_inv := fun z => by dsimp [Φ]; rw [hgrp, add_neg_cancel, BarrierProofs.bf_flow_zero]
      measurable_toFun := (hpres t).measurable
      measurable_invFun := (hpres (-t)).measurable }
    change (CoulombCutoff.initialLaw (f 0) N).map (Φ t) = _
    rw [CoulombCutoff.initialLaw_eq_withDensity h0.meas,
      CoulombCutoff.map_withDensity_of_measurePreserving (hpres t) e.measurableEmbedding e.left_inv]
    apply withDensity_congr_ae
    have hae : ∀ᵐ z ∂(volume : Measure (Config N)), z ∈ General.goodInitial K := ae_iff.mpr hnull
    filter_upwards [hae] with z hz
    simp only [Function.comp_apply, General.particleDensity, if_pos hz]
    change (∏ i, ENNReal.ofReal (f 0 (Φ (-t) z i))) = ENNReal.ofReal (∏ i, f 0 (Φ (-t) z i))
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => (h0.pos _).le)).symm
  · intro t Z hZ
    have hz := BarrierProofs.bf_flow_good hZ t
    simp only [General.particleDensity, if_pos hz]
    rw [hgrp, neg_add_cancel, BarrierProofs.bf_flow_zero]

/-- Relabelling the particles: the force field is equivariant. -/
theorem fin_field_perm {K : Pos → Pos} {N : ℕ} (π : Equiv.Perm (Fin N)) (Z : Config N) (i : Fin N) :
    CoulombCutoff.particleField K (fun j => Z (π j)) i = CoulombCutoff.particleField K Z (π i) := by
  unfold CoulombCutoff.particleField CoulombCutoff.particleForce
  refine Prod.ext rfl ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, K ((Z (π i)).1 - (Z (π j)).1) =
      ∑ j ∈ Finset.univ.erase (π i), K ((Z (π i)).1 - (Z j).1) := by
    refine Finset.sum_nbij π ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (π.injective h), Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact π.injective hab
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_erase] at hb
      refine ⟨π.symm b, ?_, by simp⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => hb.1 (by rw [← π.apply_symm_apply b, h]), Finset.mem_univ _⟩
    · intro j _
      rfl
  simp only [hsum]

/-- The entire solution, relabelled. -/
theorem fin_entire_perm {K : Pos → Pos} {N : ℕ} (π : Equiv.Perm (Fin N)) {Z : Config N}
    {γ : ℝ → Config N} (hγ : General.IsEntire K Z γ) :
    General.IsEntire K (fun i => Z (π i)) (fun t i => γ t (π i)) := by
  obtain ⟨h0, hd, hder⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp [h0]
  · intro t i j hij
    exact hd t (π i) (π j) (fun h => hij (π.injective h))
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have hi := (hasDerivAt_pi.1 (hder t)) (π i)
    rw [fin_field_perm]
    exact hi

/-- The good set is invariant under relabelling of the particles. -/
theorem fin_good_perm {K : Pos → Pos} {N : ℕ} (π : Equiv.Perm (Fin N)) {Z : Config N}
    (hZ : Z ∈ General.goodInitial K) : (fun i => Z (π i)) ∈ General.goodInitial K := by
  obtain ⟨γ, hγ⟩ := hZ
  exact ⟨_, fin_entire_perm π hγ⟩

/-- The flow commutes with relabelling of the particles. -/
theorem fin_flow_perm {K : Pos → Pos} (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N)
    (π : Equiv.Perm (Fin N)) (t : ℝ) (Z : Config N) :
    General.flow K t (fun i => Z (π i)) = fun i => General.flow K t Z (π i) := by
  classical
  by_cases hZ : Z ∈ General.goodInitial K
  · have hZ' := fin_good_perm (K := K) π hZ
    have hu := (BarrierProofs.bf_flow_general K hK N hN).2.2.1
    have hγ : General.IsEntire K (fun i => Z (π i)) (fun s i => General.flow K s Z (π i)) :=
      fin_entire_perm π (BarrierProofs.bf_chosen_entire hZ)
    have h := (hu _ hZ').unique (BarrierProofs.bf_chosen_entire hZ') hγ
    exact congrFun h t
  · have hZ' : (fun i => Z (π i)) ∉ General.goodInitial K := by
      intro h
      apply hZ
      have h2 := fin_good_perm (K := K) π.symm h
      convert h2 using 1
      funext i
      simp
    simp [General.flow, hZ, hZ']

/-- **F3**: the law `F_N(t)` is invariant under permutations of the labels. -/
theorem fin_exch {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) (π : Equiv.Perm (Fin N)) :
    (General.particleLaw (N := N) K f t).map (fun Z i => Z (π i)) = General.particleLaw (N := N) K f t := by
  have hflow : Measurable (General.flow (N := N) K t) :=
    (BarrierProofs.bf_flow_general K hK N hN).2.2.2.1.comp (measurable_const.prodMk measurable_id)
  have hperm : Measurable (fun (Z : Config N) (i : Fin N) => Z (π i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (π i))
  have hpi : (productLaw f 0 N).map (fun Z i => Z (π i)) = productLaw f 0 N := by
    haveI : SigmaFinite (CoulombCutoff.initialMeasure (f 0)) := by
      unfold CoulombCutoff.initialMeasure; infer_instance
    exact CoulombCutoff.pi_map_perm (CoulombCutoff.initialMeasure (f 0)) π
  have hc : (fun Z i => Z (π i)) ∘ General.flow K t = General.flow K t ∘ (fun Z i => Z (π i)) :=
    funext fun Z => (fin_flow_perm hK hN π t Z).symm
  unfold General.particleLaw
  rw [Measure.map_map hperm hflow, hc, ← Measure.map_map hflow hperm, hpi]

end ChaosF
