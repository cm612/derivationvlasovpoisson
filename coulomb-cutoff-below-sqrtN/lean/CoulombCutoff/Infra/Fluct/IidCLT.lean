module

public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The Hilbert space CLT for the samples `μ^{⊗N}` (infrastructure I7)

Realises the application of the Hilbert space central limit theorem in rev3 §7 (L2307-2308:
"At finitely many times the independent summands defining `Y^♯` satisfy the Hilbert space
central limit theorem") to the sampling model of the paper: the `N` initial positions are i.i.d.
with law `μ` (`initialLaw fin N = μ^{⊗N}`), so the field at finitely many times is
`N^{-1/2} ∑_{i < N} X(Z_i)` for one fixed centred square-integrable `X : α → (ι → H)`.

Lean form (`iid_pi_clt`): for `X` measurable, `MemLp X 2 μ`, `∫ X dμ = 0`, there is a centred
Gaussian `γ` on `ι → H` (`ι` finite, sup norm) with the covariance of `X` (`covarianceBilinDual`)
such that `∫ g((√N)⁻¹ ∑_{i < N} X(Z_i)) dμ^{⊗N} → ∫ g dγ` for every bounded continuous `g`.
Proof: realise the samples on `(ℕ → α, μ^{⊗ℕ})` (`Measure.infinitePi`), where the coordinates
are independent (`iIndepFun_infinitePi`) with law `μ` (`Measure.infinitePi_map_eval`), apply
`hilbert_clt_pi`, and transfer back along the first `N` coordinates, whose law is `μ^{⊗N}`
(`infinitePi_map_fin_restrict`).

Main declarations: `infinitePi_map_fin_restrict`, `iid_pi_clt`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The first `N` coordinates of a `μ^{⊗ℕ}` sample have law `μ^{⊗N}` (B.7.7 helper). -/
theorem infinitePi_map_fin_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun x : ℕ → α => fun i : Fin N => x i) =
      Measure.pi fun _ : Fin N => μ := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
    (f := (Fin.val : Fin N → ℕ)) Fin.val_injective
  rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin N => μ)] at h
  exact h

/-- **Hilbert space CLT for i.i.d. samples** (rev3 L2307-2308, B.7.7; from `hilbert_clt_pi`,
B.I7.2): for `X : α → (ι → H)` measurable, square-integrable and centred under the probability
measure `μ`, there is a centred Gaussian `γ` with the covariance of `X` such that the laws of
`(√N)⁻¹ ∑_{i < N} X(Z_i)` under `μ^{⊗N}` converge weakly to `γ`. -/
theorem iid_pi_clt {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {X : α → (ι → H)} (hX : Measurable X) (hL2 : MemLp X 2 μ)
    (hmean : ∫ z, X z ∂μ = 0) :
    ∃ γ : ProbabilityMeasure (ι → H), IsGaussian (γ : Measure (ι → H)) ∧
      (∫ x, x ∂(γ : Measure (ι → H)) = 0) ∧
      covarianceBilinDual (γ : Measure (ι → H)) = covarianceBilinDual (μ.map X) ∧
      ∀ g : BoundedContinuousFunction (ι → H) ℝ,
        Tendsto (fun N : ℕ => ∫ Z, g ((Real.sqrt N)⁻¹ • ∑ i, X (Z i))
            ∂(Measure.pi fun _ : Fin N => μ)) atTop (𝓝 (∫ x, g x ∂(γ : Measure (ι → H)))) := by
  set P := Measure.infinitePi fun _ : ℕ => μ with hP
  set Xs : ℕ → (ℕ → α) → (ι → H) := fun k ω => X (ω k) with hXs
  have hmeas : ∀ k, Measurable (Xs k) := fun k => hX.comp (measurable_pi_apply k)
  have hmap : ∀ k, P.map (fun ω : ℕ → α => ω k) = μ := fun k => Measure.infinitePi_map_eval _ k
  have hindep : iIndepFun Xs P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => X) (fun _ => hX)
  have hlaw : ∀ k, P.map (Xs k) = μ.map X := fun k => by
    rw [show Xs k = X ∘ (fun ω : ℕ → α => ω k) from rfl,
      ← Measure.map_map hX (measurable_pi_apply k), hmap]
  have hident : ∀ k, IdentDistrib (Xs k) (Xs 0) P P := fun k =>
    { aemeasurable_fst := (hmeas k).aemeasurable
      aemeasurable_snd := (hmeas 0).aemeasurable
      map_eq := by rw [hlaw, hlaw] }
  have hmp : MeasurePreserving (fun ω : ℕ → α => ω 0) P μ := ⟨measurable_pi_apply 0, hmap 0⟩
  have hL2' : MemLp (Xs 0) 2 P := hL2.comp_measurePreserving hmp
  have hmean' : ∫ ω, Xs 0 ω ∂P = 0 := by
    rw [← hmean, ← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable
      hX.aestronglyMeasurable]
  obtain ⟨γ, hG, h0, hcov, hconv⟩ := hilbert_clt_pi (𝕜 := 𝕜) hmeas hindep hident hL2' hmean'
  refine ⟨γ, hG, h0, by rw [hcov, hlaw 0], fun g => ?_⟩
  have hT := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hconv.forall_aemeasurable aemeasurable_id).1 hconv g
  refine hT.congr fun N => ?_
  have hR : Measurable (fun x : ℕ → α => fun i : Fin N => x i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hSm : Measurable (fun Z : Fin N → α => ∑ i, X (Z i)) :=
    Finset.measurable_sum _ fun i _ => hX.comp (measurable_pi_apply i)
  have hgm : Measurable (fun Z : Fin N → α => g ((Real.sqrt N)⁻¹ • ∑ i, X (Z i))) :=
    g.continuous.measurable.comp ((continuous_const_smul _).measurable.comp hSm)
  rw [← infinitePi_map_fin_restrict μ N, integral_map hR.aemeasurable hgm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hXs]
  rw [Fin.sum_univ_eq_sum_range (fun k => X (ω k)) N]

end CoulombCutoff
