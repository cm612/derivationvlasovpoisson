module

public import RieszChaos.ProofsB.StrongProfile.SFConvMain
public import RieszChaos.ProofsB.StrongProfile.SFLagrangian

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

set_option maxHeartbeats 400000 in
theorem sp_exists_classicalSolution (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ f : ℝ → Phase → ℝ, IsClassicalVlasovOnInterval α (spTau α hα hα2 - 1) f := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  obtain ⟨E, hbound, hlip, hcont, hfixed, hEd, hDbound, hDEcont, hTransC1, hself⟩ :=
    sp_exists_fixedField_transportContDiff α hα hα2
  obtain ⟨D, hD0, hDbound⟩ := hDbound
  let K : ℝ := D
  obtain ⟨φ, hflow, hinv, hmp, hlipflow, hbackdiff, hforwarddiff,
    hfcont, hf0, hfpos, hfint, hfmass, heq⟩ :=
    sp_exists_field_transport (E := E) (K := K) hcont hEd hDEcont hDbound
      spDatum_contDiff_one spDatum_pos spDatum_integrable spDatum_integral
  let f : ℝ → Phase → ℝ := fun t z => spDatum (φ 0 t z)
  have hφsp : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hcont hlip)
  have hφeq : φ = spFlow E :=
    CoulombCutoff.timedepFlow_unique (fun t => spVF_lipschitzWith hL0 hlip t) hflow hφsp
  have hfeq : f = spTransDens E := by
    funext t z
    change spDatum (φ 0 t z) = spDatum (spFlow E 0 t z)
    rw [hφeq]
  have hT : profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
    simp [profileTimeInterval]
  refine ⟨f, ?_⟩
  have hself' : ∀ t ∈ Set.Icc 0 τ, ∀ x : Pos, E t x = rieszField α f t x := by
    intro t ht x
    have h := hself t ht x
    rw [hfeq]
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    exact hfcont.contDiffOn
  · intro t ht
    exact hfint t
  · intro t ht x
    rw [hT] at ht
    have hfc : Continuous (fun v : Pos => f t (x, v)) := by
      have hfun : (fun v : Pos => f t (x, v)) =
          fun v : Pos => spDatum (φ 0 t (x, v)) := rfl
      rw [hfun]
      have hφp : Continuous (fun z : Phase => φ 0 t z) := by
        refine LipschitzWith.continuous (K :=
          Real.toNNReal (Real.exp ((max 1 K) * |0 - t|))) ?_
        refine LipschitzWith.of_dist_le_mul fun z z' => ?_
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
        simpa [dist_eq_norm] using hlipflow 0 t z z'
      have hz : Continuous (fun v : Pos => ((x, v) : Phase)) :=
        continuous_const.prodMk continuous_id
      exact spDatum_contDiff_one.continuous.comp (hφp.comp hz)
    have hbound : ∀ v : Pos, ‖f t (x, v)‖ ≤
        ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * phaseNormSq (x, v)) := by
      intro v
      rw [hfeq]
      exact spTransDens_point_bound (E := E) (M := spM α hα hα2)
        (L := spL α hα hα2) (τ := τ) hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2 (x, v)
    refine ((spGaussIntegrable (1 / 8 : ℝ) (by norm_num)).const_mul
      ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4))).mono' hfc.aestronglyMeasurable ?_
    filter_upwards with v
    have hsplit : Real.exp (-(1 / 8 : ℝ) * phaseNormSq (x, v)) ≤
        Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      have hQ : phaseNormSq (x, v) = ‖x‖ ^ 2 + ‖v‖ ^ 2 := rfl
      rw [hQ]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖x‖]
    exact (hbound v).trans (mul_le_mul_of_nonneg_left hsplit
      (mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le) (Real.exp_pos _).le))
  · intro t ht x
    rw [hT] at ht
    obtain ⟨Ck, hCk0, hKint, hKbd⟩ :=
      spKernelIntegralBound (α := α) (c := (1 / 8 : ℝ)) hα hα2 (by norm_num)
    have hρc : Continuous (fun y : Pos => spatialDensity f t y) := by
      rw [hfeq]
      exact sp_density_continuous_y (E := E) (M := spM α hα hα2) (L := spL α hα hα2) (τ := τ)
        hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2
    have hρb : ∀ y : Pos, ‖spatialDensity f t y‖ ≤
        spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
      intro y
      rw [hfeq]
      exact sp_density_bound_y (E := E) (M := spM α hα hα2) (L := spL α hα hα2) (τ := τ)
        hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2 y
    have hmeas : AEStronglyMeasurable (fun y : Pos =>
        spatialDensity f t y • rieszKernel α (x - y)) volume := by
      have hk : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
        (RieszChaos.ProofsB.measurable_rieszKernel α).comp
          (measurable_const.sub measurable_id)
      exact hρc.aestronglyMeasurable.smul hk.aestronglyMeasurable
    refine (hKint x).const_mul spDensConst |>.mono' hmeas ?_
    filter_upwards with y
    rw [norm_smul]
    calc ‖spatialDensity f t y‖ * ‖rieszKernel α (x - y)‖
        ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
            ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρb y) (norm_nonneg _)
      _ = spDensConst * (‖rieszKernel α (x - y)‖ *
            Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by ring
  · intro t ht z
    rw [hT] at ht
    have hcons : E t (position z) = rieszField α f t (position z) := hself' t ht (position z)
    have heq0 := heq t z
    rw [spVF_apply, hcons] at heq0
    have hUD : UniqueDiffWithinAt ℝ ((profileTimeInterval (τ - 1)) ×ˢ (Set.univ : Set Phase)) (t, z) := by
      rw [hT]
      exact ((uniqueDiffOn_Icc hτpos).prod uniqueDiffOn_univ) (t, z) ⟨ht, Set.mem_univ z⟩
    have hfd : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((profileTimeInterval (τ - 1)) ×ˢ Set.univ) (t, z) =
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) := by
      exact (hfcont.differentiable one_ne_zero (t, z)).hasFDerivAt.hasFDerivWithinAt.fderivWithin hUD
    rw [hfd]
    exact heq0
