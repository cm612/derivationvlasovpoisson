module

public import RieszChaos.ProofsB.ZeroSub.Zsp9Ibp

/-! # Auxiliary identities for zsp_9 (centring, kernel integrability, Riesz field as an integral) -/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

theorem zsp9_beG_cent {μ : Measure Phase} [IsProbabilityMeasure μ] {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C)
    (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(μ) = 0) (x : Phase) :
    ∫ y, beG Q x y ∂(μ) = 0 := by
  have hPd : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := hQ.differentiable (by simp)
  have hPc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
  have hdc : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) := hQ.continuous_fderiv (by simp)
  -- the velocity-derivative kernel of the slice `v ↦ Q((x.1, v), y)`
  set F' : Pos → Phase → (Pos →L[ℝ] ℝ) := fun v y => fderiv ℝ (fun u : Pos => Q (x.1, u) y) v
    with hF'
  have hFb : ∀ v : Pos, ∀ y : Phase, ‖F' v y‖ ≤ C := by
    intro v y
    have hn : ‖fderiv ℝ (fun u : Pos => Q (x.1, u) y) v‖
        = ‖gradient (fun u : Pos => Q (x.1, u) y) v‖ := by
      unfold gradient
      exact ((InnerProductSpace.toDual ℝ Pos).symm.norm_map _).symm
    have := hQg (x.1, v) y
    simp only [beG] at this
    exact hn.trans_le this
  have hFc : ∀ v : Pos, Continuous (fun y : Phase => F' v y) := by
    intro v
    have e : (fun y : Phase => F' v y) = fun y : Phase =>
        (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) ((x.1, v), y)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
      funext y
      exact be_fderiv_slice2 hPd x.1 v y
    rw [e]
    exact (hdc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hFm : AEStronglyMeasurable (F' x.2) (μ) :=
    (hFc x.2).aestronglyMeasurable
  have hFi : Integrable (F' x.2) (μ) :=
    Integrable.mono' (integrable_const C) hFm (Filter.Eventually.of_forall fun y => hFb x.2 y)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun v y => Q (x.1, v) y) (F' := F') (x₀ := x.2) (s := Set.univ) (bound := fun _ => C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun v =>
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      refine Integrable.mono' (integrable_const C)
        (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      exact hQb _ _)
    hFm
    (Filter.Eventually.of_forall fun y v _ => hFb v y)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y v _ => by
      have h1 : DifferentiableAt ℝ (fun u : Pos => ((x.1, u), y)) v :=
        ((differentiableAt_const x.1).prodMk differentiableAt_id).prodMk (differentiableAt_const y)
      have h2 : DifferentiableAt ℝ (fun u : Pos => Q (x.1, u) y) v :=
        DifferentiableAt.comp (g := fun p : Phase × Phase => Q p.1 p.2) v
          (hPd ((x.1, v), y)) h1
      exact h2.hasFDerivAt)
  have hfun : (fun v : Pos => ∫ y, Q (x.1, v) y ∂(μ)) = fun _ => (0 : ℝ) :=
    funext fun v => hcent (x.1, v)
  rw [hfun] at hder
  have hI0 : ∫ y, F' x.2 y ∂(μ) = 0 :=
    ((hasFDerivAt_const (0 : ℝ) x.2).unique hder).symm
  have hcomp := LinearIsometry.integral_comp_comm (InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry
    (fun y => F' x.2 y) (μ := μ)
  have hg : (fun y : Phase => beG Q x y) = fun y : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm (F' x.2 y) := rfl
  rw [hg]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomp
  rw [hcomp, hI0, map_zero]


/-- Integrability of the Riesz kernel `K(x - ·)` against the one-particle measure, from the weight
bound at exponent `0`. -/
theorem zsp9_integrable_K {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (hm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hW : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-(0:ℝ))) * g (x - w.1) ∂vlasovMeasure f t ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hK : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ M) (x : Pos) :
    Integrable (fun z : Phase => rieszKernel α (x - z.1)) (vlasovMeasure f t) := by
  have hmeas : Measurable (fun z : Phase => rieszKernel α (x - z.1)) :=
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  have hmain := hW (fun u => ENNReal.ofReal ‖rieszKernel α u‖)
    (pr_rieszKernel_measurable α).norm.ennreal_ofReal x
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmain
  have hfin : ∫⁻ z, ENNReal.ofReal ‖rieszKernel α (x - z.1)‖ ∂vlasovMeasure f t < ⊤ :=
    lt_of_le_of_lt (hmain.trans (by gcongr; exact hK x)) (ENNReal.mul_ne_top hc hM).lt_top
  refine (integrable_norm_iff hmeas.aestronglyMeasurable).1
    ⟨hmeas.norm.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => norm_nonneg _)).2 hfin

/-- The Riesz field is the Riesz kernel averaged against the one-particle measure. -/
theorem zsp9_E_eq {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (hc : Continuous (f t))
    (hpos : ∀ z, 0 < f t z)
    (hint : ∀ x : Pos, Integrable (fun z : Phase => rieszKernel α (x - z.1))
      (vlasovMeasure f t)) (x : Pos) :
    ∫ z : Phase, rieszKernel α (x - z.1) ∂(vlasovMeasure f t) = rieszField α f t x := by
  have hnn : ∀ z, 0 ≤ f t z := fun z => (hpos z).le
  have hG : Integrable (fun z : Phase => f t z • rieszKernel α (x - z.1)) (volume : Measure Phase) := by
    have h := (integrable_withDensity_iff_integrable_smul' (f := fun z => ENNReal.ofReal (f t z))
      hc.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).1
      (hint x)
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h
  have hG' : Integrable (fun z : Phase => f t z • rieszKernel α (x - z.1))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hG
  rw [zsp9_vlasov_integral hc hnn, Measure.volume_eq_prod, integral_prod _ hG']
  unfold rieszField
  congr 1
  funext y
  dsimp only
  rw [integral_smul_const]
  rfl

end RieszChaos.ProofsB
