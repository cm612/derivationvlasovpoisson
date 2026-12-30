module

public import RieszChaos.ProofsB.ZeroSub.ZscSpectral
public import RieszChaos.ProofsB.VarSup.ProcessMoment

/-! # Joint linear coordinates and finite spectral polynomials on a time grid -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB

theorem zsc_grid_polynomial {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) {d m : ℕ}
    (φ : Fin m → ProcessTest f T) (g : Fin d → processTimeInterval T) (k : ℕ) :
    letI := W.mΩ
    letI := W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
      fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
    TendstoInDistribution
      (fun (n : ℕ) (z : Config n) i =>
        ((fun j => varSupProcSum (adjointTestClass D (φ j) (g i)) z),
          zsc_polynomial D rs (g i) k (fun x => varSupProcSum x z)))
      atTop
      (fun ω i => ((fun j => W.W (adjointTestClass D (φ j) (g i)) ω),
        zsc_polynomial D rs (g i) k (fun x => W.W x ω)))
      (fun n => initialProductLaw (F n 0) n) W.μ := by
  classical
  let _ := W.mΩ
  let _ := W.prob
  let _ := D.finiteMeasure
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  let I := (Fin d × Fin m) ⊕ (Σ i : Fin d, ↥(thresholdFinset (zsc_res D rs (g i)) k))
  let b : I → Lp ℝ 2 (vlasovMeasure f 0) :=
    Sum.elim (fun ij => adjointTestClass D (φ ij.2) (g ij.1))
      (fun ij => (zsc_res D rs (g ij.1)).b ij.2)
  have hb (i : I) : integralCLM₂ (vlasovMeasure f 0) (b i) = 0 := by
    rcases i with ij | ij
    · exact varSup_adjoint_centred D (φ ij.2) (g ij.1)
    · exact zsc_eigen_centred D rs (g ij.1) ij.2
        (thresholdFinset_subset_nonzero (zsc_res D rs (g ij.1)) k ij.2 ij.2.property)
  let L (x : I → ℝ) (i : Fin d) : (Fin m → ℝ) × ℝ :=
    ((fun j => x (Sum.inl (i, j))),
      1 / 2 * (∑ j : ↥(thresholdFinset (zsc_res D rs (g i)) k),
        (zsc_res D rs (g i)).lam j * (x (Sum.inr ⟨i, j⟩) ^ 2 - 1)) +
        RieszChaos.m (A_t D.Ufam (g i)))
  have hL : Continuous L := by
    apply continuous_pi
    intro i
    refine (continuous_pi (fun j => continuous_apply _)).prodMk ?_
    refine (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)).add continuous_const
    exact continuous_const.mul (((continuous_apply _).pow 2).sub continuous_const)
  have he (v : Lp ℝ 2 (vlasovMeasure f 0) → ℝ) :
      L (fun i => v (b i)) = fun i =>
        ((fun j => v (adjointTestClass D (φ j) (g i))), zsc_polynomial D rs (g i) k v) := by
    funext i
    apply Prod.ext
    · rfl
    · exact congrArg (fun u : ℝ => 1 / 2 * u + RieszChaos.m (A_t D.Ufam (g i)))
        (Finset.sum_coe_sort (thresholdFinset (zsc_res D rs (g i)) k)
          (fun j => (zsc_res D rs (g i)).lam j * (v ((zsc_res D rs (g i)).b j) ^ 2 - 1)))
  have hl : (fun (n : ℕ) (z : Config n) => L (fun i => varSupProcSum (b i) z)) =
      fun (n : ℕ) (z : Config n) i =>
        ((fun j => varSupProcSum (adjointTestClass D (φ j) (g i)) z),
          zsc_polynomial D rs (g i) k (fun x => varSupProcSum x z)) :=
    funext fun _ => funext fun z => he (fun x => varSupProcSum x z)
  have hr : (fun ω => L (fun i => W.W (b i) ω)) =
      fun ω i => ((fun j => W.W (adjointTestClass D (φ j) (g i)) ω),
        zsc_polynomial D rs (g i) k (fun x => W.W x ω)) :=
    funext fun ω => he (fun x => W.W x ω)
  simpa only [hl, hr] using zsc_grid_map hf H W b hb L hL

/-- Finite spectral truncations approximate all the likelihood coordinates on
a fixed time grid simultaneously in probability. -/
theorem zsc_gaussian_grid_limit {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) {m : ℕ}
    {φ : Fin m → ProcessTest f T}
    {Y : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hY : letI := W.mΩ; ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      Y ω t = processLimitAt D W rs φ ω t)
    {d : ℕ} (g : Fin d → processTimeInterval T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    letI := W.mΩ
    ∀ᶠ k in atTop, W.μ {z | ∃ i,
      ε < dist ((fun j => W.W (adjointTestClass D (φ j) (g i)) z),
        zsc_polynomial D rs (g i) k (fun x => W.W x z)) (Y z (g i))} ≤ δ := by
  let _ := W.mΩ
  let B (k : ℕ) (i : Fin d) : Set W.Ω := {z | ε ≤ dist
    (zsc_polynomial D rs (g i) k (fun x => W.W x z)) (zsc_gaussLog D W rs (g i) z)}
  have hB (i : Fin d) : Tendsto (fun k => W.μ (B k i)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (zsc_polynomial_limit D W rs (g i)) ε hε
  have hsum : Tendsto (fun k => ∑ i : Fin d, W.μ (B k i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hB i)
  have hgrid : ∀ᵐ z ∂W.μ, ∀ i : Fin d,
      Y z (g i) = ((fun j => W.W (adjointTestClass D (φ j) (g i)) z),
        zsc_gaussLog D W rs (g i) z) :=
    ae_all_iff.mpr (fun i => hY (g i))
  filter_upwards [hsum.eventually_lt_const hδ] with k hk
  have hsub : {z | ∃ i, ε < dist
      ((fun j => W.W (adjointTestClass D (φ j) (g i)) z),
        zsc_polynomial D rs (g i) k (fun x => W.W x z)) (Y z (g i))}
      ≤ᵐ[W.μ] ⋃ i, B k i := by
    filter_upwards [hgrid] with z hz
    rintro ⟨i, hi⟩
    rw [hz i, dist_prod_same_left] at hi
    exact mem_iUnion.mpr ⟨i, hi.le⟩
  exact (measure_mono_ae hsub).trans ((measure_iUnion_le (B k)).trans
    ((tsum_fintype (fun i => W.μ (B k i))).le.trans hk.le))

#print axioms zsc_grid_polynomial
#print axioms zsc_gaussian_grid_limit

end RieszChaos.ProofsB
