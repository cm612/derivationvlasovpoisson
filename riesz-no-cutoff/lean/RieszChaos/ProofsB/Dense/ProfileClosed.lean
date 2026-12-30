module

public import RieszChaos.ProofsB.Dense.ProfileJets
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! # The bounded smooth profile space is a Baire space -/

@[expose] public section
namespace RieszChaos
open Set Filter Topology
open scoped Topology

/-- Coordinatewise uniform convergence preserves the derivative
relations, including the identifying zeroth coordinate. -/
theorem dense_profile_jets_isClosed : IsClosed (range dense_profile_jets) := by
  apply IsSeqClosed.isClosed
  intro z J hz hJ
  choose u hu using hz
  have hj : Tendsto (fun k=>dense_profile_jets (u k)) atTop (𝓝 J) := by
    simpa only [hu] using hJ
  have hu (n : ℕ) : TendstoUniformly
      (fun k x=>iteratedFDeriv ℝ n (u k:Phase→ℝ) x) (fun x=>J n x) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((tendsto_pi_nhds.mp hj) n)
  let p (x : Phase) : FormalMultilinearSeries ℝ Phase ℝ := fun n=>J n x
  let f (x : Phase) := (p x 0).curry0
  have hTaylor : HasFTaylorSeriesUpTo (⊤ : ℕ∞) f p := by
    refine ⟨fun _=>rfl,?_ ,fun n _=> (J n).continuous⟩
    intro n hn x
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>Phase) ℝ
    have H₁ : TendstoUniformly
        (fun k y=>e (iteratedFDeriv ℝ (n+1) (u k:Phase→ℝ) y))
        (fun y=>e (J (n+1) y)) atTop := by
      exact e.isometry.uniformContinuous.comp_tendstoUniformly (hu (n+1))
    have H₂ (k : ℕ) (y : Phase) : HasFDerivAt (iteratedFDeriv ℝ n (u k:Phase→ℝ))
        (e (iteratedFDeriv ℝ (n+1) (u k:Phase→ℝ) y)) y := by
      have hf := (((u k).2.1.differentiable_iteratedFDeriv (m := n) hn) y).hasFDerivAt
      rwa [fderiv_iteratedFDeriv] at hf
    exact hasFDerivAt_of_tendstoUniformly H₁ H₂ (fun y => (hu n).tendsto_at y) x
  have hf : IsCbSmooth f := by
    refine ⟨hTaylor.contDiff,fun n=>⟨‖J n‖,by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg,?_⟩⟩
    intro y
    rw [← hTaylor.eq_iteratedFDeriv (by simp) y]
    exact (J n).norm_coe_le_norm y
  let v : CbSmoothProfile := ⟨f,hf⟩
  refine ⟨v,?_⟩
  funext n
  apply BoundedContinuousFunction.ext
  intro y
  rw [dense_profile_jets_apply]
  exact (hTaylor.eq_iteratedFDeriv (m := n) (by simp) y).symm

/-- The closed jet embedding equips the *given* topology, not only
an equivalent smooth topology, with the Baire property. -/
theorem dense_profile_baire : BaireSpace CbSmoothProfile := by
  have h : IsClosedEmbedding dense_profile_jets :=
    ⟨dense_profile_jets_embedding,dense_profile_jets_isClosed⟩
  letI (n : ℕ) : CompleteSpace (DenseJet n) := ContinuousMultilinearMap.instCompleteSpace
  letI (n : ℕ) : T2Space (DenseJet n) :=
    T2Space.of_injective_continuous (f := fun F : DenseJet n => fun x : Fin n → Phase => F x)
      DFunLike.coe_injective (continuous_pi fun x => continuous_eval_const x)
  letI (n : ℕ) : T2Space (BoundedContinuousFunction Phase (DenseJet n)) :=
    T2Space.of_injective_continuous
      (f := fun F : BoundedContinuousFunction Phase (DenseJet n) => fun x : Phase => F x)
      DFunLike.coe_injective (continuous_pi fun x => continuous_eval_const x)
  letI (n : ℕ) : TopologicalSpace.IsCompletelyMetrizableSpace
      (BoundedContinuousFunction Phase (DenseJet n)) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  letI : TopologicalSpace.IsCompletelyMetrizableSpace DenseJetSpace :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  letI : TopologicalSpace.IsCompletelyMetrizableSpace CbSmoothProfile := h.IsCompletelyMetrizableSpace
  infer_instance

end RieszChaos
