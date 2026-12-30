module

public import RieszChaos.ProofsB.VarSup.ProcessCriteria
public import RieszChaos.ProofsB.VarSup.ProcessModulus

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

private theorem varSup_adjoint_sample_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedData α T f} {φ : ProcessTest f T} (ψ : AdjointRepresentative D φ)
    {n : ℕ} (z : Config n) :
    Continuous (varSupAdjointSample ψ z) := by
  unfold varSupAdjointSample
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have hmap (i : Fin n) : Continuous (fun t : processTimeInterval T => (t.1, z i)) :=
    continuous_subtypeVal.prodMk continuous_const
  exact ψ.continuousOn.comp_continuous (hmap i) (fun t => ⟨t.2, mem_univ _⟩)

/-- The initial adjoint samples for a finite family of tests have a common
short-time modulus in probability, uniformly in the sample size. -/
theorem varSup_process_adjoint_modulus {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) {m : ℕ} {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative P.D (φ i))
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, initialProductLaw (f 0) n
      {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ∃ i,
        ε < |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s|} ≤ δ := by
  classical
  let μ (n : ℕ) := initialProductLaw (f 0) n
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
  let E (i : Fin m) (n : ℕ) (r : ℝ) : Set (Config n) :=
    {z | ∃ s t, s ≤ t ∧ dist s t < r ∧
      ε < |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s|}
  have hsingle (i : Fin m) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∃ r : ℝ, 0 < r ∧ ∀ n, μ n (E i n r) ≤ d := by
    obtain ⟨L, hL, hmom⟩ := varSup_adjoint_moment hf P.D (φ i) (ψ i)
    exact varSup_process_modulus hf.hT (fun _ z => varSupAdjointSample (ψ i) z)
      (fun _ z => varSup_adjoint_sample_continuous (ψ i) z) hL hmom he hd'
  have hfinite (A : Finset (Fin m)) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∃ r : ℝ, 0 < r ∧ ∀ n, μ n {z | ∃ i ∈ A, z ∈ E i n r} ≤ d := by
    induction A using Finset.induction_on generalizing d with
    | empty => exact ⟨1, zero_lt_one, fun n => by simp⟩
    | insert i A hi ih =>
      obtain ⟨r₁, hr₁, hb₁⟩ := hsingle i (d/2) (ENNReal.half_pos hd'.ne')
      obtain ⟨r₂, hr₂, hb₂⟩ := ih (d/2) (ENNReal.half_pos hd'.ne')
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun n => ?_⟩
      have hsub : {z | ∃ j ∈ insert i A, z ∈ E j n (min r₁ r₂)} ⊆
          E i n r₁ ∪ {z | ∃ j ∈ A, z ∈ E j n r₂} := by
        rintro z ⟨j, hj, s, t, hst, hr, hinc⟩
        rcases Finset.mem_insert.mp hj with rfl | hjA
        · exact Or.inl ⟨s,t,hst,hr.trans_le (min_le_left _ _),hinc⟩
        · exact Or.inr ⟨j,hjA,s,t,hst,hr.trans_le (min_le_right _ _),hinc⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add (hb₁ n) (hb₂ n)).trans_eq (ENNReal.add_halves _)))
  obtain ⟨r, hr, hb⟩ := hfinite Finset.univ δ hd
  refine ⟨r, hr, fun n => (measure_mono ?_).trans (hb n)⟩
  rintro z ⟨s,t,hst,hdist,i,hi⟩
  exact ⟨i,Finset.mem_univ i,s,t,hst,hdist,hi⟩

end RieszChaos.ProofsB
