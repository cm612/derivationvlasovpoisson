module

public import RieszChaos.ProofsB.ZeroSub.ZsbRemove

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace RieszChaos.ProofsB

/-- Continuous representatives agree simultaneously over time outside one initial-law null set. -/
theorem zst_adjoint_ae {α T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedData α T f}
    {φ : ProcessTest f T} (hT : 0 ≤ T) (ψ χ : AdjointRepresentative D φ) :
    ∀ᵐ z ∂vlasovMeasure f 0, ∀ t : processTimeInterval T, ψ.ψ t z = χ.ψ t z := by
  letI : Nonempty (processTimeInterval T) := ⟨⟨0, le_rfl, hT⟩⟩
  let a := TopologicalSpace.denseSeq (processTimeInterval T)
  have hd : DenseRange a := TopologicalSpace.denseRange_denseSeq _
  have h (k : ℕ) : ψ.ψ (a k) =ᵐ[vlasovMeasure f 0] χ.ψ (a k) :=
    (ψ.ae_eq (a k) (a k).2).trans (χ.ae_eq (a k) (a k).2).symm
  filter_upwards [ae_all_iff.mpr h] with z hz
  have hcont (θ : AdjointRepresentative D φ) :
      Continuous (fun t : processTimeInterval T => θ.ψ t z) :=
    θ.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
      (fun t => ⟨t.2, mem_univ _⟩)
  have he := hd.equalizer (hcont ψ) (hcont χ) (funext hz)
  exact congrFun he

/-- Changing representatives affects an asymptotically negligible set of mixture samples. -/
theorem zst_adjoint_samples {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    {D : LinearisedData α T f} {m : ℕ} {φ : Fin m → ProcessTest f T}
    (ψ χ : ∀ i, AdjointRepresentative D (φ i)) :
    Tendsto (fun n => initialProductLaw (F n 0) n
      {z | ¬ ∀ i j (t : processTimeInterval T), (ψ i).ψ t (z j) = (χ i).ψ t (z j)})
      atTop (𝓝 0) := by
  letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    isProbabilityMeasure_initialProductLaw_of_flat hf
  letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  let A (n : ℕ) : Set (Config n) :=
    {z | ¬ ∀ i j (t : processTimeInterval T), (ψ i).ψ t (z j) = (χ i).ψ t (z j)}
  have hA (n : ℕ) : initialProductLaw (f 0) n (A n) = 0 := by
    rw [← ae_iff]
    change ∀ᵐ z ∂initialProductLaw (f 0) n, ∀ i j (t : processTimeInterval T),
      (ψ i).ψ t (z j) = (χ i).ψ t (z j)
    haveI := hf.isProbabilityMeasure_vlasovMeasure_zero
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => vlasovMeasure f 0) (i := j))
        (zst_adjoint_ae hf.hT.le (ψ i) (χ i))
  refine zsb_outer_transfer (μ := fun n => initialProductLaw (F n 0) n)
    (ν := fun n => initialProductLaw (f 0) n) ?_ A ?_
  · simpa only [tvDistPaper_comm] using zsb_initial_tv H
  · simpa only [hA] using tendsto_const_nhds

#print axioms zst_adjoint_ae
#print axioms zst_adjoint_samples

end RieszChaos.ProofsB
