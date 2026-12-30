module

public import RieszChaos.ProofsB.VarSup.ProcessSpectral
public import RieszChaos.Infra.Schatten

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The squared norm of an image of a spectral basis vector is its squared eigenvalue. -/
lemma varSup_process_eigen_norm_sq (P : VarSupExperiment hf)
    (t : processTimeInterval T) (i : (varSupProcessRes P t).ι) :
    ‖A_t P.D.Ufam t ((varSupProcessRes P t).b i)‖ ^ 2 = ((varSupProcessRes P t).lam i)^2 := by
  let res := varSupProcessRes P t
  change ‖A_t P.D.Ufam t (res.b i)‖ ^ 2 = (res.lam i)^2
  rw [res.eigen i, norm_smul, res.b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs, sq_abs]

/-- The endpoint spectral resolution supplies a Hilbert–Schmidt witness. -/
theorem varSup_process_mass_hs (P : VarSupExperiment hf) (t : processTimeInterval T) :
    IsHilbertSchmidt (A_t P.D.Ufam t) := by
  let res := varSupProcessRes P t
  let e := Equiv.ofInjective (fun i => res.b i) res.b.orthonormal.linearIndependent.injective
  refine ⟨Set.range (fun i => res.b i), res.b.reindex e, ?_⟩
  have hs : Summable (fun i => ‖A_t P.D.Ufam t (res.b i)‖ ^ 2) := by
    have hnorm (i : res.ι) : ‖A_t P.D.Ufam t (res.b i)‖ ^ 2 = (res.lam i)^2 :=
      varSup_process_eigen_norm_sq P t i
    simp_rw [hnorm]
    exact res.summable_sq
  simp_rw [HilbertBasis.reindex_apply]
  exact (e.symm.summable_iff).2 hs

/-- The finite threshold sums exhaust the squared Hilbert–Schmidt norm of
the endpoint covariance defect. -/
theorem varSup_process_mass_limit (P : VarSupExperiment hf) (t : processTimeInterval T) :
    let res := varSupProcessRes P t
    Tendsto (fun k => ∑ i ∈ thresholdFinset res k, (res.lam i)^2) atTop
      (𝓝 (hsNorm (A_t P.D.Ufam t) (varSup_process_mass_hs P t) ^ 2)) := by
  classical
  intro res
  let A := A_t P.D.Ufam t
  let hA := varSup_process_mass_hs P t
  have hnorm (i : res.ι) : ‖A (res.b i)‖ ^ 2 = (res.lam i)^2 :=
    varSup_process_eigen_norm_sq P t i
  have hs : Summable (fun i => ‖A (res.b i)‖ ^ 2) := by
    simp_rw [hnorm]
    exact res.summable_sq
  have hmass : hsNorm A hA ^ 2 = ∑' i, (res.lam i)^2 := by
    rw [hsNorm_sq]
    calc
      _ = hsNormSqAlong res.b A :=
        hsNormSqAlong_eq_of_basis _ _ _ (hsBasis_summable A hA) hs
      _ = _ := by unfold hsNormSqAlong; simp_rw [hnorm]
  change Tendsto _ atTop (𝓝 (hsNorm A hA ^ 2))
  rw [hmass, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨F, hF⟩ := eventually_atTop.mp (res.summable_sq.hasSum.eventually (Ioi_mem_nhds ha))
    let F₀ := F.filter (fun i => res.lam i ≠ 0)
    have hF₀ : ∑ i ∈ F₀, (res.lam i)^2 = ∑ i ∈ F, (res.lam i)^2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hn
      have hz : res.lam i = 0 := by
        by_contra hh
        exact hn (Finset.mem_filter.mpr ⟨hi, hh⟩)
      simp [hz]
    have hev : ∀ᶠ n in atTop, ∀ i ∈ F₀, i ∈ thresholdFinset res n := by
      rw [Finset.eventually_all]
      intro i hi
      have hip : 0 < |res.lam i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hip)]
        with n hn
      exact (mem_thresholdFinset res n i).mpr hn.le
    filter_upwards [hev] with n hn
    exact ((hF F le_rfl).trans_eq hF₀.symm).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => hn i hi) (fun i _ _ => sq_nonneg _))
  · intro a ha
    exact Eventually.of_forall fun n =>
      (res.summable_sq.sum_le_tsum (thresholdFinset res n) (fun i _ => sq_nonneg _)).trans_lt ha

end RieszChaos.ProofsB
