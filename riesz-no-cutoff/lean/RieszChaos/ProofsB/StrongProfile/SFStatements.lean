module

public import RieszChaos.Setting.ProfileDefs
public import CoulombCutoff.Infra.Flow.TimeDependent
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.VP.LocalFlow
public import CoulombCutoff.Infra.VP.Apriori.Reduction
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Given-field characteristics and density for the Riesz Vlasov equation

First precise sublemma of the strong-profile existence route: a bounded `C¹`
time-dependent spatial field `E` has a global smooth two-parameter
characteristic flow of `(v, E_t(x))`, preserving Lebesgue measure; the
pullback of any positive `C¹` probability density `g` along the backward
characteristic is a positive `C¹` probability density solving the transport
equation with field `E`.

The statement is elaborated first with `sorry`; the proof follows below.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.I1

open RieszChaos

/-- The Vlasov phase-space vector field `(v, E_t(x))` of a given spatial
field `E`. -/
abbrev spVF (E : ℝ → Pos → Pos) (t : ℝ) (z : Phase) : Phase :=
  (z.2, E t z.1)

lemma spVF_apply (E : ℝ → Pos → Pos) (t : ℝ) (z : Phase) :
    spVF E t z = (velocity z, E t (position z)) := rfl

/-- Given-field characteristics and the transported density.

For a time-dependent spatial field `E` which is jointly continuous, `C¹` in
the spatial variable with jointly continuous and uniformly bounded spatial
derivative, and a positive `C¹` probability density `g`, there is a global
two-parameter flow `φ` of the Vlasov vector field `(v, E_t(x))`, preserving
Lebesgue measure on phase space, such that `f t z = g (φ 0 t z)` is a
positive `C¹` probability density solving
`∂_t f + v·∇_x f + E_t(x)·∇_v f = 0` classically on all of `ℝ × Phase`
with `f 0 = g`. -/
theorem sp_exists_field_transport
    {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    {g : Phase → ℝ} (hg : ContDiff ℝ 1 g) (hgpos : ∀ z : Phase, 0 < g z)
    (hgint : Integrable g) (hgm1 : (∫ z : Phase, g z) = 1) :
    ∃ φ : ℝ → ℝ → Phase → Phase,
      CoulombCutoff.IsTimeDepFlow (spVF E) φ ∧
      (∀ (t s : ℝ) (z : Phase), φ t s (φ s t z) = z) ∧
      (∀ (t s : ℝ), MeasurePreserving (φ t s) (volume : Measure Phase) volume) ∧
      (∀ (t s : ℝ) (z z' : Phase),
        ‖φ t s z - φ t s z'‖ ≤ Real.exp ((max 1 K) * |t - s|) * ‖z - z'‖) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (fun z : Phase => φ 0 t z)) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (fun z : Phase => φ t 0 z)) ∧
      let f : ℝ → Phase → ℝ := fun t z => g (φ 0 t z)
      ContDiff ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) ∧
      f 0 = g ∧
      (∀ (t : ℝ) (z : Phase), 0 < f t z) ∧
      (∀ t : ℝ, Integrable (f t)) ∧
      (∀ t : ℝ, (∫ z : Phase, f t z) = 1) ∧
      (∀ (t : ℝ) (z : Phase),
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z)
          (1, spVF E t z) = 0) := by

  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  let Kl : NNReal := ⟨max 1 K, le_trans zero_le_one (le_max_left _ _)⟩
  have hKl_coe : (Kl : ℝ) = max 1 K := rfl
  have hKl1 : (1 : NNReal) ≤ Kl := by
    rw [← NNReal.coe_le_coe]
    change (1 : ℝ) ≤ max 1 K
    exact le_max_left _ _
  have hEnnLip : ∀ t : ℝ, LipschitzWith Kl (E t) := by
    intro t
    refine CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hEd (fun t x => ?_) t
    rw [hKl_coe]
    exact (hK t x).trans (le_max_right 1 K)
  -- The Vlasov field and its regularity.
  have hFc : Continuous (Function.uncurry (spVF E)) := by
    have hmap : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    have h1 : Continuous (fun p : ℝ × Phase => E p.1 p.2.1) := hEc.comp hmap
    have hfun : Function.uncurry (spVF E) =
        fun p : ℝ × Phase => (p.2.2, E p.1 p.2.1) := by
      funext p
      simp [Function.uncurry, spVF]
    rw [hfun]
    exact continuous_snd.snd.prodMk h1
  have hF_lip : ∀ t : ℝ, LipschitzWith Kl (spVF E t) := by
    intro t
    have h := CoulombCutoff.lipschitzWith_hamField hEnnLip t
    have h' : LipschitzWith (max 1 Kl) (CoulombCutoff.hamField E t) := h
    rw [max_eq_right hKl1] at h'
    exact h'
  have hFd : ∀ t : ℝ, Differentiable ℝ (spVF E t) := by
    intro t z
    have h1 : DifferentiableAt ℝ (fun w : Phase => w.2) z := differentiableAt_snd
    have h2 : DifferentiableAt ℝ (fun w : Phase => E t w.1) z :=
      (((hEd t) z.1).hasFDerivAt.comp z hasFDerivAt_fst).differentiableAt
    have hp : DifferentiableAt ℝ (fun w : Phase => (w.2, E t w.1)) z := h1.prodMk h2
    simpa [spVF] using hp
  have hDcont : Continuous (fun p : ℝ × Phase => fderiv ℝ (E p.1) p.2.1) := by
    have hmap : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    exact hDEc.comp hmap
  let D : ℝ × Phase → (Phase →L[ℝ] Phase) := fun p =>
    (ContinuousLinearMap.snd ℝ Pos Pos).prod
      ((fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))
  have hD_cont : Continuous D := by
    have hcomp : Continuous (fun p : ℝ × Phase =>
        (fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) :=
      hDcont.clm_comp continuous_const
    have hpair : Continuous (fun p : ℝ × Phase =>
        (ContinuousLinearMap.snd ℝ Pos Pos,
          (fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) :=
      continuous_const.prodMk hcomp
    let e := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Phase) (F := Pos) (G := Pos) ℝ
    have hfun : (⇑e : (Phase →L[ℝ] Pos) × (Phase →L[ℝ] Pos) → (Phase →L[ℝ] Pos × Pos))
        = fun q => q.1.prod q.2 := by
      funext q
      rfl
    have hprod : Continuous ((⇑e) ∘ fun p : ℝ × Phase =>
        (ContinuousLinearMap.snd ℝ Pos Pos,
          (fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) :=
      e.continuous.comp hpair
    simpa [D, hfun, Function.comp_def] using hprod
  have hDF : Continuous (fun p : ℝ × Phase => fderiv ℝ (spVF E p.1) p.2) := by
    have e : (fun p : ℝ × Phase => fderiv ℝ (spVF E p.1) p.2) = D := by
      funext p
      obtain ⟨t, z⟩ := p
      have h1 : HasFDerivAt (fun w : Phase => w.2)
          (ContinuousLinearMap.snd ℝ Pos Pos) z := hasFDerivAt_snd
      have h2 : HasFDerivAt (fun w : Phase => E t w.1)
          ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) z :=
        ((hEd t) z.1).hasFDerivAt.comp z hasFDerivAt_fst
      have hpair : HasFDerivAt (fun w : Phase => (w.2, E t w.1))
          ((ContinuousLinearMap.snd ℝ Pos Pos).prod
            ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z :=
        h1.prodMk h2
      have hsp : HasFDerivAt (spVF E t)
          ((ContinuousLinearMap.snd ℝ Pos Pos).prod
            ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z := by
        simpa [spVF] using hpair
      exact hsp.fderiv
    rw [e]
    exact hD_cont
  have hFfderiv_bound : ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (spVF E t) z‖ ≤ Kl := by
    intro t z
    rw [hKl_coe]
    have h1 : HasFDerivAt (fun w : Phase => w.2)
        (ContinuousLinearMap.snd ℝ Pos Pos) z := hasFDerivAt_snd
    have h2 : HasFDerivAt (fun w : Phase => E t w.1)
        ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) z :=
      ((hEd t) z.1).hasFDerivAt.comp z hasFDerivAt_fst
    have hsp : HasFDerivAt (spVF E t)
        ((ContinuousLinearMap.snd ℝ Pos Pos).prod
          ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z := by
      simpa [spVF] using h1.prodMk h2
    rw [hsp.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    have hw2 : ‖w.2‖ ≤ (max 1 K) * ‖w‖ := by
      have : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      exact this.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 K))
    have hw1 : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hfst : ‖(fderiv ℝ (E t) z.1) w.1‖ ≤ K * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hK t z.1) hw1 (norm_nonneg _) hK0)
    exact max_le hw2 (hfst.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (norm_nonneg _)))
  -- Existence of the global flow.
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hF_lip
  have hcont_ab : ∀ a b : ℝ, Continuous (φ a b) := by
    intro a b
    have hlip := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ a b
    have hc : LipschitzWith (Real.toNNReal (Real.exp ((max 1 K) * |a - b|))) (φ a b) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      simpa [dist_eq_norm, hKl_coe] using hlip x y
    exact hc.continuous
  have hinv : ∀ (t s : ℝ) (z : Phase), φ t s (φ s t z) = z := by
    intro t s z
    have h := CoulombCutoff.timedepFlow_comp hFc hF_lip hφ t s t z
    rw [hφ.self] at h
    exact h.symm
  have hback : ContDiff ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hFfderiv_bound hφ 0).1
  have hback_deriv : ∀ (t : ℝ) (z : Phase),
      HasFDerivAt (fun p : ℝ × Phase => φ 0 p.1 p.2)
        (((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(fderiv ℝ (φ 0 t) z) (spVF E t z))).coprod
          (fderiv ℝ (φ 0 t) z)) (t, z) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hFfderiv_bound hφ 0).2
  have hforward_diff : ∀ r s : ℝ, Differentiable ℝ (φ r s) := by
    intro r s z
    exact (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hFfderiv_bound hφ r s).1 z
  -- The transported density.
  let f : ℝ → Phase → ℝ := fun t z => g (φ 0 t z)
  have hf_contDiff : ContDiff ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) := by
    have hfun : (fun p : ℝ × Phase => f p.1 p.2) =
        g ∘ (fun p : ℝ × Phase => φ 0 p.1 p.2) := rfl
    rw [hfun]
    exact hg.comp hback
  have hf0 : f 0 = g := by
    funext z
    simp [f, hφ.self]
  have hmp : ∀ (t s : ℝ), MeasurePreserving (φ t s) (volume : Measure Phase) volume := by
    intro t s
    have hφh : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.hamField E) φ := hφ
    exact CoulombCutoff.hamFlow_measurePreserving hEc hEnnLip hφh t s
  refine ⟨φ, hφ, hinv, hmp, ?_, ?_, ?_, hf_contDiff, hf0, ?_, ?_, ?_, ?_⟩
  · intro t s z z'
    have hlip := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ t s z z'
    simpa [hKl_coe, dist_eq_norm] using hlip
  · intro t
    have h := hback.comp (contDiff_const (c := t) (n := 1) |>.prodMk contDiff_id)
    simpa [Function.comp_def] using h
  · intro t
    refine contDiff_one_iff_fderiv.2 ⟨fun z => hforward_diff t 0 z, ?_⟩
    have hc := CoulombCutoff.continuous_fderiv_timedepFlow_final hFc hFd hDF hFfderiv_bound hφ 0
    exact hc.comp (continuous_const.prodMk continuous_id)
  · intro t z
    exact hgpos (φ 0 t z)
  · intro t
    exact (hmp 0 t).integrable_comp_of_integrable hgint
  · intro t
    let e : Phase ≃ₜ Phase :=
      { toFun := φ 0 t
        invFun := φ t 0
        left_inv := hinv t 0
        right_inv := hinv 0 t
        continuous_toFun := hcont_ab 0 t
        continuous_invFun := hcont_ab t 0 }
    have hcomp := (hmp 0 t).integral_comp e.toMeasurableEquiv.measurableEmbedding g
    have hcomp' : (∫ z : Phase, g (φ 0 t z)) = ∫ y : Phase, g y := by
      simpa [e] using hcomp
    calc (∫ z : Phase, f t z) = ∫ z : Phase, g (φ 0 t z) := rfl
      _ = ∫ y : Phase, g y := hcomp'
      _ = 1 := hgm1
  · intro t z
    have hDφ := hback_deriv t z
    have hDg : DifferentiableAt ℝ g (φ 0 t z) :=
      ((hg.differentiable one_ne_zero) (φ 0 t z))
    have hcomp := hDg.hasFDerivAt.comp (t, z) hDφ
    have hcomp' : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
        ((ContinuousLinearMap.comp (fderiv ℝ g (φ 0 t z))
          (((1 : ℝ →L[ℝ] ℝ).smulRight
              (-(fderiv ℝ (φ 0 t) z) (spVF E t z))).coprod
            (fderiv ℝ (φ 0 t) z)))) (t, z) := by
      simpa [f, Function.comp_def, ContinuousLinearMap.comp] using hcomp
    rw [hcomp'.fderiv]
    have hzero :
        ((((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(fderiv ℝ (φ 0 t) z) (spVF E t z))).coprod
          (fderiv ℝ (φ 0 t) z)) (1, spVF E t z)) = 0 := by
      simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply]
    simp [hzero]

end RieszChaos.I1
