module

public import VPFPChaos.Tracking.Interface.S1
public import VPFPChaos.Setting.Sanity
public import VPFPChaos.Infra.ODE.OnePath
public import VPFPChaos.Infra.ODE.Continuation

/-!
# Block S1: identification with Part C and zero-initialised noise

This module proves the interface-level identification of the frozen tracking objects
`kC`, `forceC` and `IsSol` with the whole-space repulsive `Interaction` of Part C, and
the Wiener zero-initialisation fact.  The completed existence theorem and the
deterministic `ν = 0` statements live in the companion S1 modules.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The whole-space interaction with unit strength, diffusivity `ν` and repulsion. -/
noncomputable def wholeI (ν : ℝ) (hν : 0 < ν) : Interaction :=
  wholeInteraction 1 ν 1 zero_lt_one hν (Or.inl rfl)

/-- The kernel of `wholeI ν hν` is the frozen Coulomb kernel `kC`. -/
theorem wholeI_K (ν : ℝ) (hν : 0 < ν) : (wholeI ν hν).K = kC := by
  funext x
  ext i
  simp [wholeI, wholeInteraction, kC, div_eq_mul_inv]

/-- `wholeI` has the required geometry, strength, diffusivity and sign. -/
theorem wholeI_spec (ν : ℝ) (hν : 0 < ν) :
    (wholeI ν hν).geom = Geometry.whole ∧ (wholeI ν hν).c = 1 ∧
      (wholeI ν hν).σ = ν ∧ (wholeI ν hν).ε = 1 ∧ (wholeI ν hν).K = kC :=
  ⟨rfl, rfl, rfl, rfl, wholeI_K ν hν⟩

/-- `trkS1_interactionSpec`: the frozen kernel `kC` is a whole-space repulsive interaction. -/
theorem interactionSpec_proof : trkS1_interactionSpec := by
  intro ν hν
  exact ⟨wholeI ν hν, wholeI_spec ν hν⟩

/-- `forceC` agrees with the Part C mean-field force of `wholeI`. -/
theorem forceC_eq_wholeI (ν : ℝ) (hν : 0 < ν) (N : ℕ) (z : Config N) (i : Fin N) :
    forceC N z i = force (wholeI ν hν) N z i := by
  unfold forceC force
  rw [wholeI_K ν hν]

/-- `trkS1_forceC_eq`: `forceC` is a Part C mean-field force for a whole-space interaction. -/
theorem forceC_eq_proof : trkS1_forceC_eq := by
  intro N _hN ν hν
  exact ⟨wholeI ν hν, wholeI_spec ν hν |>.1, wholeI_spec ν hν |>.2.1,
    wholeI_spec ν hν |>.2.2.1, wholeI_spec ν hν |>.2.2.2.1,
    wholeI_spec ν hν |>.2.2.2.2, fun z i => forceC_eq_wholeI ν hν N z i⟩

/-- The scaled interaction for an `n`-particle subsystem with force factor `1/N`. -/
theorem forceFactor_eq_proof : trkS1_forceFactor_eq := by
  intro N n hN hn ν hν
  have hc : 0 < (n : ℝ) / (N : ℝ) := by
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  let I : Interaction := wholeInteraction ((n : ℝ) / (N : ℝ)) ν 1 hc hν (Or.inl rfl)
  have hK : I.K = fun x : Pos => ((n : ℝ) / (N : ℝ)) • kC x := by
    funext x
    ext i
    simp [I, wholeInteraction, kC, div_eq_mul_inv, mul_smul]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  refine ⟨I, rfl, rfl, rfl, rfl, hK, fun z i => ?_⟩
  unfold force
  rw [hK]
  have hrew : (∑ j ∈ Finset.univ.erase i, ((n : ℝ) / (N : ℝ)) • kC ((z i).1 - (z j).1))
      = ((n : ℝ) / (N : ℝ)) • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1) := by
    rw [Finset.smul_sum]
  rw [hrew, smul_smul]
  have hcoef : ((n : ℝ)⁻¹ * ((n : ℝ) / (N : ℝ))) = (N : ℝ)⁻¹ := by
    field_simp [hNr]
  rw [hcoef]

/-- `trkS1_wienerZero`: Wiener paths start at `0`. -/
theorem wienerZero_proof : trkS1_wienerZero := by
  intro W hW
  filter_upwards [wiener_ae_zero hW] with w hw
  simpa [noiseAt] using hw

/-- `IsSol` and `IsParticleSol` coincide for `wholeI`, on zero-initialised noises. -/
theorem solEquiv_proof : trkS1_solEquiv := by
  intro N hN ν hν T z0 w Z hw0
  refine ⟨wholeI ν hν, wholeI_spec ν hν |>.1, wholeI_spec ν hν |>.2.1,
    wholeI_spec ν hν |>.2.2.1, wholeI_spec ν hν |>.2.2.2.1,
    wholeI_spec ν hν |>.2.2.2.2, ?_⟩
  have hforce : ∀ (z : Config N) (i : Fin N), force (wholeI ν hν) N z i = forceC N z i :=
    fun z i => (forceC_eq_wholeI ν hν N z i).symm
  constructor
  · intro h
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
    have hstart : Z 0 = z0 := by
      funext i
      have hp := h.position 0 ⟨le_rfl, hT0⟩ i
      have hv := h.velocity 0 ⟨le_rfl, hT0⟩ i
      simp only [intervalIntegral.integral_same, add_zero] at hp hv
      rw [hw0 i] at hv
      simp only [smul_zero, add_zero] at hv
      exact Prod.ext hp hv
    refine ⟨h.continuousOn, hstart, ?_, ?_, ?_, ?_⟩
    · intro t ht i j hij
      rw [show (wholeI ν hν).geom = Geometry.whole from rfl]
      simp only [Geometry.periods, mem_singleton_iff]
      exact sub_ne_zero.mpr (h.noCollision t ht i j hij)
    · intro i
      have hcont : ContinuousOn (fun s => force (wholeI ν hν) N (Z s) i) (Icc (0 : ℝ) (T : ℝ)) := by
        have hF : ContinuousOn (fun z : Config N => force (wholeI ν hν) N z i)
            (collisionFree (wholeI ν hν).geom N) :=
          (continuous_apply i).comp_continuousOn (force_contDiffOn (wholeI ν hν) N).continuousOn
        refine hF.comp h.continuousOn fun t ht => ?_
        rw [show (wholeI ν hν).geom = Geometry.whole from rfl]
        intro a b hab
        simp only [Geometry.periods, mem_singleton_iff]
        exact sub_ne_zero.mpr (h.noCollision t ht a b hab)
      exact hcont.intervalIntegrable_of_Icc hT0
    · intro i t ht
      simpa using h.position t ht i
    · intro i t ht
      have hv := h.velocity t ht i
      simp only [hforce] at hv ⊢
      simpa [wholeI, wholeInteraction] using hv
  · intro h
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
    refine ⟨h.continuousOn, ?_, fun t ht i => h.position i t ht, ?_⟩
    · intro t ht i j hij
      have hmem := h.mem_collisionFree t ht i j hij
      rw [show (wholeI ν hν).geom = Geometry.whole from rfl] at hmem
      simpa only [Geometry.periods, mem_singleton_iff, sub_eq_zero] using hmem
    · intro t ht i
      have hv := h.velocity i t ht
      simp only [hforce] at hv
      simpa [wholeI, wholeInteraction] using hv

end VPFPChaos.Tracking.S1
