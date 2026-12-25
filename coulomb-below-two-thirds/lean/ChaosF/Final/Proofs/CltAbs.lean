module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # CLT: an abstract multivariate central limit theorem for finite products (prefix `clt_`)

`clt_abs`: if `V N` are measurable maps of the `N`-fold product `ν^{⊗N}` and the remainder `V N - U N` (with `U N` the normalised sum
of `G` over `N` i.i.d. labels) tends to `0` in probability, then `∫ h(V N) dν^{⊗N} → ∫ h d𝒩(0,S)` for every bounded continuous `h`,
where `S` is the covariance of `G` under `ν`.

Proof: Mathlib's multivariate CLT (`tendstoInDistribution_inv_sqrt_smul_sum_sub`) on the infinite product `infinitePi ν`, Slutsky
(`tendstoInDistribution_of_tendstoInMeasure_sub`), and the transfer of the laws through the restriction to the first `N` coordinates.
Both measure-theoretic identities (`clt_restrict_mp`, `clt_cov_transfer`) are proved here. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-- `(√N)⁻¹ (∑_{k<N} G(z_k) - N m)`: the normalised sum of `N` labels. -/
noncomputable def clt_U {Ph : Type*} {n : ℕ} (G : Ph → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    (N : ℕ) (z : Fin N → Ph) : EuclideanSpace ℝ (Fin n) :=
  (√(N : ℝ))⁻¹ • (∑ k, G (z k) - (N : ℝ) • m)

/-- The first `N` coordinates of the infinite product are the finite product (`infinitePi_map_restrict` and a relabelling). -/
theorem clt_restrict_mp {Ph : Type*} [MeasurableSpace Ph] (ν : Measure Ph) [IsProbabilityMeasure ν] (N : ℕ) :
    MeasurePreserving (fun ω : ℕ → Ph => fun k : Fin N => ω k) (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.pi fun _ : Fin N => ν) := by
  classical
  let I : Finset ℕ := Finset.range N
  let e : Fin N ≃ I :=
    { toFun := fun k => ⟨k.1, Finset.mem_range.2 k.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_range.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hres : MeasurePreserving I.restrict (Measure.infinitePi fun _ : ℕ => ν) (Measure.pi fun _ : I => ν) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict (fun _ : ℕ => ν)⟩
  have hMP : MeasurePreserving (fun x : I → Ph => fun k : Fin N => x (e k)) (Measure.pi fun _ : I => ν)
      (Measure.pi fun _ : Fin N => ν) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => ν) e.symm
  exact hMP.comp hres

/-- The covariance of `G(ω_0)` under the infinite product is the covariance of `G` under `ν`. -/
theorem clt_cov_transfer {Ph : Type*} [MeasurableSpace Ph] (ν : Measure Ph) [IsProbabilityMeasure ν] {n : ℕ}
    (G : Ph → EuclideanSpace ℝ (Fin n)) (hG : Measurable G) (hb : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) (i j : Fin n) :
    cov[(fun ω : ℕ → Ph => G (ω 0) i), (fun ω : ℕ → Ph => G (ω 0) j); Measure.infinitePi fun _ : ℕ => ν] =
      cov[(fun x => G x i), (fun x => G x j); ν] := by
  have hGi : ∀ i, Measurable (fun x => G x i) := fun i => by
    have hm : Measurable (fun x => (G x).ofLp) := by fun_prop
    exact (measurable_pi_apply i).comp hm
  have hB : ∀ i, ∃ C : ℝ, ∀ x, |G x i| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun x => by
      have := (PiLp.norm_apply_le (G x) i).trans (hC x)
      simpa [Real.norm_eq_abs] using this⟩
  have hI : ∀ g : Ph → ℝ, Measurable g → ∫ ω, g (ω 0) ∂(Measure.infinitePi fun _ : ℕ => ν) = ∫ x, g x ∂ν := by
    intro g hg
    have hev := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0
    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => ν) (measurable_pi_apply 0).aemeasurable
      hg.aestronglyMeasurable
    rw [hev.map_eq] at h
    exact h.symm
  have hmem : ∀ i, MemLp (fun x => G x i) 2 ν := fun i => by
    obtain ⟨C, hC⟩ := hB i
    exact MemLp.of_bound (hGi i).aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  have hmemP : ∀ i, MemLp (fun ω : ℕ → Ph => G (ω 0) i) 2 (Measure.infinitePi fun _ : ℕ => ν) := fun i => by
    obtain ⟨C, hC⟩ := hB i
    exact MemLp.of_bound ((hGi i).comp (measurable_pi_apply 0)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC (ω 0))
  have e1 : ∫ ω, G (ω 0) i ∂(Measure.infinitePi fun _ : ℕ => ν) = ∫ x, G x i ∂ν := hI (fun x => G x i) (hGi i)
  have e2 : ∫ ω, G (ω 0) j ∂(Measure.infinitePi fun _ : ℕ => ν) = ∫ x, G x j ∂ν := hI (fun x => G x j) (hGi j)
  have e3 : ∫ ω, (G (ω 0) i * G (ω 0) j) ∂(Measure.infinitePi fun _ : ℕ => ν) = ∫ x, G x i * G x j ∂ν :=
    hI (fun x => G x i * G x j) ((hGi i).mul (hGi j))
  rw [covariance_eq_sub (hmemP i) (hmemP j), covariance_eq_sub (hmem i) (hmem j)]
  simp only [Pi.mul_def]
  rw [e1, e2, e3]

set_option maxHeartbeats 400000 in
/-- **Abstract multivariate CLT in the finite-product form.** -/
theorem clt_abs {Ph : Type*} [MeasurableSpace Ph] (ν : Measure Ph) [IsProbabilityMeasure ν] {n : ℕ}
    (G : Ph → EuclideanSpace ℝ (Fin n)) (hG : Measurable G) (hb : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : ∀ i j, cov[(fun x => G x i), (fun x => G x j); ν] = S i j)
    (V : (N : ℕ) → (Fin N → Ph) → EuclideanSpace ℝ (Fin n)) (hVm : ∀ N, Measurable (V N))
    (hrem : ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => ν)
        {z | δ ≤ ‖V N z - clt_U G (∫ x, G x ∂ν) N z‖}) atTop (𝓝 0))
    (h : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ z, h (V N z) ∂(Measure.pi fun _ : Fin N => ν)) atTop
      (𝓝 (∫ y, h y ∂(multivariateGaussian 0 S))) := by
  set P := Measure.infinitePi fun _ : ℕ => ν with hPdef
  have hPmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → Ph => ω k) P ν := fun k => measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
  have hXm : ∀ k : ℕ, Measurable (fun ω : ℕ → Ph => G (ω k)) := fun k => hG.comp (measurable_pi_apply k)
  have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → Ph) => G (ω k)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => G) (fun _ => hG)
  have hmap : ∀ k : ℕ, Measure.map (fun ω : ℕ → Ph => G (ω k)) P = Measure.map G ν := fun k => by
    rw [show (fun ω : ℕ → Ph => G (ω k)) = G ∘ (fun ω : ℕ → Ph => ω k) from rfl, ← Measure.map_map hG (measurable_pi_apply k),
      (hPmp k).map_eq]
  have hident : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → Ph => G (ω k)) (fun ω : ℕ → Ph => G (ω 0)) P P := fun k =>
    ⟨(hXm k).aemeasurable, (hXm 0).aemeasurable, by rw [hmap k, hmap 0]⟩
  obtain ⟨C, hC⟩ := hb
  have hMem : MemLp (fun ω : ℕ → Ph => G (ω 0)) 2 P := by
    refine MemLp.of_bound (hXm 0).aestronglyMeasurable C (Eventually.of_forall fun ω => hC _)
  have hmean : ∫ ω, G (ω 0) ∂P = ∫ x, G x ∂ν := by
    have h1 := integral_map (μ := P) (measurable_pi_apply (0 : ℕ)).aemeasurable hG.aestronglyMeasurable
    rw [(hPmp 0).map_eq] at h1
    exact h1.symm
  have hcov : ∀ i j, cov[(fun ω : ℕ → Ph => G (ω 0) i), (fun ω : ℕ → Ph => G (ω 0) j); P] = S i j := fun i j => by
    rw [clt_cov_transfer ν G hG ⟨C, hC⟩ i j, hS i j]
  have hY : HasLaw (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (multivariateGaussian 0 S)
      (multivariateGaussian 0 S) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  -- the Mathlib CLT on the infinite product
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub (P := P) (P' := multivariateGaussian 0 S)
    (X := fun k ω => G (ω k)) (Y := id) hY hcov hMem hindep hident
  rw [hmean] at hclt
  -- remainder in probability on the infinite product (transfer of the events by the restriction maps)
  have hUm : ∀ N : ℕ, Measurable (clt_U G (∫ x, G x ∂ν) N) := fun N => by
    unfold clt_U; fun_prop
  have hTIM : TendstoInMeasure P (fun N ω => V N (fun k : Fin N => ω k) -
      (√(N : ℝ))⁻¹ • (∑ k ∈ Finset.range N, G (ω k) - (N : ℝ) • ∫ x, G x ∂ν)) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine Tendsto.congr (fun N => ?_) (hrem ε hε)
    have hNull : NullMeasurableSet {z : Fin N → Ph | ε ≤ ‖V N z - clt_U G (∫ x, G x ∂ν) N z‖}
        (Measure.pi fun _ : Fin N => ν) :=
      (measurableSet_le measurable_const (((hVm N).sub (hUm N)).norm)).nullMeasurableSet
    have key := (clt_restrict_mp ν N).measure_preimage hNull
    rw [← key]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, clt_U, Finset.sum_range, Pi.zero_apply, sub_zero]
  have hVP : ∀ N : ℕ, Measurable (fun ω : ℕ → Ph => V N (fun k : Fin N => ω k)) := fun N =>
    (hVm N).comp (clt_restrict_mp ν N).measurable
  have hclt2 : TendstoInDistribution (fun (N : ℕ) (ω : ℕ → Ph) => (√(N : ℝ))⁻¹ • (∑ k ∈ Finset.range N,
      G (ω k) - (N : ℝ) • ∫ x, G x ∂ν)) atTop id (fun _ : ℕ => P) (multivariateGaussian 0 S) := hclt
  have hslut := tendstoInDistribution_of_tendstoInMeasure_sub (fun (N : ℕ) (ω : ℕ → Ph) => V N (fun k : Fin N => ω k))
    id hclt2 hTIM
    (fun N => (hVP N).aemeasurable)
  have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hslut.tendsto h
  simp only [Measure.map_id] at key
  refine Tendsto.congr (fun N => ?_) key
  show ∫ ω, h ω ∂(Measure.map (fun ω : ℕ → Ph => V N (fun k : Fin N => ω k)) P) = _
  rw [integral_map (hVP N).aemeasurable h.continuous.aestronglyMeasurable, ← (clt_restrict_mp ν N).map_eq]
  exact (integral_map (clt_restrict_mp ν N).measurable.aemeasurable
    (h.continuous.measurable.comp (hVm N)).aestronglyMeasurable).symm

end ChaosF.Proofs
