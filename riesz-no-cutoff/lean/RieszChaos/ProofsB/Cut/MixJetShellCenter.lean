module

public import RieszChaos.ProofsB.Cut.MixJetShellField
public import RieszChaos.ProofsB.Cut.MixJetMeas
public import RieszChaos.ProofsB.Cut.DiscardSliceCentring
public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Cut.MarkAddTransport
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- Separate centring of the physical mixture shell uses the sampling
density in the velocity integration by parts. -/
theorem cut_mix_shell_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) {r : ℝ} (hr : 0 < r)
    (hcd : ContDiff ℝ 2 (D.F N t)) (hpos : ∀ z, 0 < D.F N t z)
    {A S : ℝ} (hA : 0 ≤ A)
    (hD : ∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ A*japaneseBracket z^(-(8:ℝ)))
    (hscore : Continuous (velocityScore (D.F N) t))
    (hS : ∀ z, ‖velocityScore (D.F N) t z‖ ≤ S) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) t)
      (shellSymmetrisedKernel D.α D.χ r (D.F N) t) := by
  let μ := vlasovMeasure (D.F N) t
  let _ : IsProbabilityMeasure μ := D.prob N hN t ht
  let K := shellRieszKernel D.α D.χ r
  let E := shellRieszField D.α D.χ r (D.F N) t
  let ψ := velocityScore (D.F N) t
  obtain ⟨B,hB,HB⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨C,hC,HK⟩ := mthree_kernel_jet_bounds (α := D.α) D.hχ 0
  obtain ⟨F,hF,HE⟩ := cut_mix_shell_field_jets D hm
  have hKm : Continuous K := (mthree_kernel_smooth D.hχ hr).continuous
  have hEm : Continuous E := (HE N hN r hr t ht).1.continuous
  have hKb (x : Pos) : ‖K x‖ ≤ C*r^(-D.α) := by
    have h := HK r hr 0 le_rfl x
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero,sub_zero] at h
    by_cases hx : ‖x‖ ≤ 2*r
    · simpa [K,hx] using h
    · exact (by simpa [K,hx] using h : ‖K x‖ ≤ 0).trans (by positivity)
  have hEb (x : Pos) : ‖E x‖ ≤ F*r^(3-D.α) := by
    have h := (HE N hN r hr t ht).2 0 (by omega) x
    simpa only [E,norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using h
  have hB' z : ‖D.F N t z‖ ≤ B*japaneseBracket z^(-(8:ℝ)) := by
    rw [Real.norm_of_nonneg (hpos z).le]
    exact (HB N t ht z).2
  have hL (x : Phase) :
      Integrable (fun y => shellLinearisedKernel D.α D.χ r (D.F N) t x y) μ ∧
      Integrable (fun y => shellLinearisedKernel D.α D.χ r (D.F N) t y x) μ := by
    have hcont (u v : Phase → Phase) (hu : Continuous u) (hv : Continuous v) :
        Continuous (fun y => ⟪ψ (u y),K (position (u y)-position (v y))-E (position (u y))⟫_ℝ) :=
      (hscore.comp hu).inner ((hKm.comp ((continuous_fst.comp hu).sub (continuous_fst.comp hv))).sub
        (hEm.comp (continuous_fst.comp hu)))
    have hb (y z : Phase) :
        ‖shellLinearisedKernel D.α D.χ r (D.F N) t y z‖ ≤ S*(C*r^(-D.α)+F*r^(3-D.α)) := by
      change ‖⟪ψ y,K (position y-position z)-E (position y)⟫_ℝ‖ ≤ _
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul (hS y) ((norm_sub_le _ _).trans (add_le_add (hKb _) (hEb _)))
          (norm_nonneg _) ((norm_nonneg _).trans (hS y)))
    exact ⟨(integrable_const _).mono' (hcont _ _ continuous_const continuous_id).aestronglyMeasurable
      (ae_of_all _ (hb x)),(integrable_const _).mono'
      (hcont _ _ continuous_id continuous_const).aestronglyMeasurable (ae_of_all _ (fun y => hb y x))⟩
  have hfirst (x : Phase) :
      ∫ y, shellLinearisedKernel D.α D.χ r (D.F N) t x y ∂μ = 0 := by
    let G := fun y : Phase => K (position x-position y)
    have hmG : Continuous G := hKm.comp (continuous_const.sub continuous_fst)
    have hi : Integrable G μ :=
      (integrable_const (C*r^(-D.α))).mono' hmG.aestronglyMeasurable (ae_of_all _ (fun y => hKb _))
    have hmean : ∫ y, G y ∂μ = E (position x) :=
      cut_slice_kernel_fubini hcd.continuous.measurable (fun z => (hpos z).le)
        (fun y => K (position x-y)) hi
    have hvec : (∫ y, G y-E (position x) ∂μ) = 0 := by
      rw [integral_sub hi (integrable_const _),hmean,integral_const,probReal_univ,one_smul,sub_self]
    change (∫ y, ⟪ψ x,G y-E (position x)⟫_ℝ ∂μ) = 0
    have hinner := integral_inner (𝕜 := ℝ) (hi.sub (integrable_const (E (position x)))) (ψ x)
    change (∫ y, ⟪ψ x,G y-E (position x)⟫_ℝ ∂μ) =
      ⟪ψ x,(∫ y,G y-E (position x) ∂μ)⟫_ℝ at hinner
    rw [hinner,hvec,inner_zero_right]
  have hsecond (x : Phase) :
      ∫ y, shellLinearisedKernel D.α D.χ r (D.F N) t y x ∂μ = 0 := by
    let G := fun y : Pos => K (y-position x)-E y
    have hmG : Continuous G := (hKm.comp (continuous_id.sub continuous_const)).sub hEm
    have hGi : Integrable (fun y : Pos => ‖G y‖*(1+‖y‖)^(-(4:ℝ))) := by
      refine (pr_ipow4_integrable.const_mul (C*r^(-D.α)+F*r^(3-D.α))).mono'
        (hmG.measurable.norm.mul ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hKb _) (hEb _))) (by positivity)
    exact cut_velocity_centring_of_slice hcd hpos hB hA hB' hD hmG.measurable hGi
  constructor
  · intro x
    change (∫ y, shellLinearisedKernel D.α D.χ r (D.F N) t x y +
      shellLinearisedKernel D.α D.χ r (D.F N) t y x ∂μ) = 0
    rw [integral_add (hL x).1 (hL x).2,hfirst,hsecond,zero_add]
  · intro x
    change (∫ y, shellLinearisedKernel D.α D.χ r (D.F N) t y x +
      shellLinearisedKernel D.α D.χ r (D.F N) t x y ∂μ) = 0
    rw [integral_add (hL x).2 (hL x).1,hfirst,hsecond,zero_add]

end RieszChaos.ProofsB
