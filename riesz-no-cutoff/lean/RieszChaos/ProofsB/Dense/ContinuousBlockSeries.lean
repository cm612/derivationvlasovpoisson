module

public import RieszChaos.ProofsB.Dense.ProfileSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # A measurable perturbation map from a single continuous series -/

@[expose] public section
namespace RieszChaos
open Set Filter Topology

/-- If each parameter block is continuous and summably controlled in every
bounded derivative norm, the infinite profile perturbation depends
continuously on the whole parameter vector. -/
theorem dense_profile_series_continuous {Ω : Type*} [TopologicalSpace Ω]
    (f : ℕ→Ω→CbSmoothProfile) (B : ℕ→ℕ→ℝ)
    (hB : ∀ d, Summable (B d))
    (hBound : ∀ d j p, ‖dense_profile_jets (f j p) d‖≤B d j)
    (hf : ∀ j, Continuous (f j)) :
    Continuous (fun p=>∑' j,f j p) := by
  letI (d : ℕ) : CompleteSpace (DenseJet d) := ContinuousMultilinearMap.instCompleteSpace
  letI (d : ℕ) : T2Space (DenseJet d) :=
    T2Space.of_injective_continuous (f := fun F : DenseJet d => fun x : Fin d → Phase => F x)
      DFunLike.coe_injective (continuous_pi fun x => continuous_eval_const x)
  letI (d : ℕ) : T2Space (BoundedContinuousFunction Phase (DenseJet d)) :=
    T2Space.of_injective_continuous
      (f := fun F : BoundedContinuousFunction Phase (DenseJet d) => fun x : Phase => F x)
      DFunLike.coe_injective (continuous_pi fun x => continuous_eval_const x)
  have hS (p : Ω) (d : ℕ) : Summable (fun j=>‖dense_profile_jets (f j p) d‖) :=
    (hB d).of_nonneg_of_le (fun j=>by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg) (fun j=>hBound d j p)
  have hF (p : Ω) : Summable (fun j=>f j p) :=
    dense_profile_series_summable _ (hS p)
  have hC (d : ℕ) : Continuous (fun u => dense_profile_jet_hom d u) :=
    (continuous_apply d).comp dense_profile_jets_embedding.continuous
  have he (p : Ω) (d : ℕ) :
      dense_profile_jets (∑' j,f j p) d = ∑' j,dense_profile_jets (f j p) d :=
    ((hF p).hasSum.map (dense_profile_jet_hom d) (hC d)).tsum_eq.symm
  apply dense_profile_jets_embedding.toIsInducing.continuous_iff.mpr
  apply continuous_pi
  intro d
  simp only [Function.comp_def, he]
  exact continuous_tsum (f := fun j p=>dense_profile_jets (f j p) d) (fun j=>(hC d).comp (hf j)) (hB d) (fun j p=>hBound d j p)

end RieszChaos
