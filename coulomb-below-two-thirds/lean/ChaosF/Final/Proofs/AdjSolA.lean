module

public import ChaosF.Final.Proofs.AdjPic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # ADJ, J5: calculus lemmas (continuity, differentiation under the integral, joint `C^1` from partials). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_sol_jet_fderiv {ι V W : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {w : V → ℝ} {β : ℝ} {m : ℕ} {g : ι → V → W}
    (hg : JetH w β (m + 1) W g) : JetH w β m (V →L[ℝ] W) (fun i y => fderiv ℝ (g i) y) := by
  rw [JetH] at hg
  exact hg.2.2.2

theorem adj_sol_contOn {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {s : Set ℝ} {F : ℝ → V → W}
    (h : Continuous (fun p : ↥s × V => F p.1 p.2)) :
    ContinuousOn (fun p : ℝ × V => F p.1 p.2) (s ×ˢ (univ : Set V)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (((continuous_fst.comp continuous_subtypeVal).subtype_mk
    (fun q : ↥(s ×ˢ (univ : Set V)) => q.2.1)).prodMk (continuous_snd.comp continuous_subtypeVal))

theorem adj_sol_compOn {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {s : Set ℝ} {F : ℝ → Y → Z}
    (hF : ContinuousOn (fun p : ℝ × Y => F p.1 p.2) (s ×ˢ (univ : Set Y))) {X : ℝ → Y} (hX : ContinuousOn X s) :
    ContinuousOn (fun u => F u (X u)) s :=
  hF.comp (continuousOn_id.prodMk hX) fun _ hu => ⟨hu, mem_univ _⟩

/-- Increments of a family with jointly continuous derivative. -/
theorem adj_sol_isLittleO {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : ℝ → V → ℝ}
    {φ' : ℝ → V → V →L[ℝ] ℝ} {s : ℝ} {y : V} {X : ℝ → V} (hX : Tendsto X (𝓝 s) (𝓝 y))
    (hd : ∀ᶠ r in 𝓝 s, ∀ x, HasFDerivAt (φ r) (φ' r x) x)
    (hc : ContinuousAt (fun p : ℝ × V => φ' p.1 p.2) (s, y)) :
    (fun r => φ r (X r) - φ r y - φ' s y (X r - y)) =o[𝓝 s] (fun r => X r - y) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ p : ℝ × V in 𝓝 s ×ˢ 𝓝 y, ‖φ' p.1 p.2 - φ' s y‖ < ε := by
    rw [← nhds_prod_eq]
    have := (Metric.tendsto_nhds.1 hc.tendsto) ε hε
    simpa only [dist_eq_norm] using this
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hb
  filter_upwards [ha, hd, hX.eventually (Metric.ball_mem_nhds y hδ)] with r hr hdr hXr
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (s := Metric.ball y δ)
    (f := φ r) (f' := φ' r) (φ := φ' s y) (fun x _ => (hdr x).hasFDerivWithinAt)
    (fun x hx => (hab hr (hball x hx)).le) (convex_ball y δ) (Metric.mem_ball_self hδ) hXr

/-- Differentiation under the interval integral, for jointly continuous data. -/
theorem adj_sol_fderiv_integral {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {f : ℝ → V → W} {f' : ℝ → V → V →L[ℝ] W}
    {a b : ℝ} (hd : ∀ r ∈ uIcc a b, ∀ v, HasFDerivAt (f r) (f' r v) v)
    (hf : ContinuousOn (fun p : ℝ × V => f p.1 p.2) (uIcc a b ×ˢ (univ : Set V)))
    (hf' : ContinuousOn (fun p : ℝ × V => f' p.1 p.2) (uIcc a b ×ˢ (univ : Set V))) (v : V) :
    HasFDerivAt (fun v => ∫ r in a..b, f r v) (∫ r in a..b, f' r v) v := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hsec : ∀ {X : Type} [TopologicalSpace X] (g : ℝ → V → X),
      ContinuousOn (fun p : ℝ × V => g p.1 p.2) (uIcc a b ×ˢ (univ : Set V)) → ∀ x,
      ContinuousOn (fun r => g r x) (uIcc a b) := by
    intro X _ g hg x
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall v 1)).exists_bound_of_continuousOn
    (hf'.mono (prod_mono Subset.rfl (subset_univ _)))
  have hm : ∀ {X : Type} [NormedAddCommGroup X] (g : ℝ → X), ContinuousOn g (uIcc a b) →
      AEStronglyMeasurable g (volume.restrict (uIoc a b)) := fun g hg =>
    (hg.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun v r => f r v) (F' := fun v r => f' r v) (bound := fun _ => C)
    (s := Metric.ball v 1) (Metric.ball_mem_nhds v one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun x => hm _ (hsec f hf x)
  · exact (hsec f hf v).intervalIntegrable
  · exact hm _ (hsec f' hf' v)
  · exact ae_of_all _ fun r hr x hx =>
      hC (r, x) ⟨uIoc_subset_uIcc hr, Metric.ball_subset_closedBall hx⟩
  · exact ae_of_all _ fun r hr x _ => hd r (uIoc_subset_uIcc hr) x

/-- A function with a jointly continuous time derivative and space derivative is jointly differentiable. -/
theorem adj_sol_partial {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set ℝ} (hU : IsOpen U) {g gt : ℝ → V → W}
    {gy : ℝ → V → V →L[ℝ] W} (ht : ∀ s ∈ U, ∀ y, HasDerivAt (fun r => g r y) (gt s y) s)
    (hy : ∀ s ∈ U, ∀ y, HasFDerivAt (g s) (gy s y) y)
    (hct : ContinuousOn (fun p : ℝ × V => gt p.1 p.2) (U ×ˢ (univ : Set V)))
    (hcy : ContinuousOn (fun p : ℝ × V => gy p.1 p.2) (U ×ˢ (univ : Set V))) :
    (∀ s ∈ U, ∀ y, HasFDerivAt (fun p : ℝ × V => g p.1 p.2)
        ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (gt s y) +
          (gy s y).comp (ContinuousLinearMap.snd ℝ ℝ V)) (s, y)) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × V => g p.1 p.2) (U ×ˢ (univ : Set V)) := by
  have hop : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  have hder : ∀ s ∈ U, ∀ y, HasFDerivAt (fun p : ℝ × V => g p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (gt s y) +
        (gy s y).comp (ContinuousLinearMap.snd ℝ ℝ V)) (s, y) := by
    intro s hs y
    have hmem : ∀ᶠ q : ℝ × V in 𝓝 (s, y), q ∈ U ×ˢ (univ : Set V) := hop.mem_nhds ⟨hs, mem_univ _⟩
    have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s, y)) (f := g)
      (f₁ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (gt s y)) (f₂ := gy)
      (hmem.mono fun q hq => (ht q.1 hq.1 q.2).hasFDerivAt)
      (hmem.mono fun q hq => hy q.1 hq.1 q.2)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := W)).continuous.continuousAt.comp
        (hct.continuousAt (hop.mem_nhds ⟨hs, mem_univ _⟩)))
      (hcy.continuousAt (hop.mem_nhds ⟨hs, mem_univ _⟩))
    have h' := h.hasFDerivAt
    have e : (ContinuousLinearMap.toSpanSingleton ℝ (gt s y)).coprod (gy s y) =
        (ContinuousLinearMap.fst ℝ ℝ V).smulRight (gt s y) +
          (gy s y).comp (ContinuousLinearMap.snd ℝ ℝ V) := by
      refine ContinuousLinearMap.ext fun p => ?_
      simp
    exact e ▸ h'
  refine ⟨hder, ?_⟩
  have h1 : (1 : WithTop ℕ∞) = 0 + 1 := by simp
  rw [h1, contDiffOn_succ_iff_fderiv_of_isOpen hop]
  refine ⟨fun p hp => (hder p.1 hp.1 p.2).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (fun p : ℝ × V => (ContinuousLinearMap.fst ℝ ℝ V).smulRight (gt p.1 p.2) +
      (gy p.1 p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) (U ×ˢ (univ : Set V)) := by
    refine ContinuousOn.add ?_ (hcy.clm_comp continuousOn_const)
    exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ℝ × V) (F := W)).continuous.comp_continuousOn
      (continuousOn_const.prodMk hct)
  exact hc.congr fun p hp => (hder p.1 hp.1 p.2).fderiv

/-- The bilinear map `B ↦ (m ↦ B (m 0) (m 1))`. -/
noncomputable def adj_sol_Psi : (Pos →L[ℝ] Pos →L[ℝ] ℝ) →L[ℝ] (Pos [×2]→L[ℝ] ℝ) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) (Pos [×1]→L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ Pos ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem adj_sol_Psi_apply (B : Pos →L[ℝ] Pos →L[ℝ] ℝ) (m : Fin 2 → Pos) : adj_sol_Psi B m = B (m 0) (m 1) := rfl

theorem adj_sol_hess (g : Pos → ℝ) (v : Pos) : iteratedFDeriv ℝ 2 g v = adj_sol_Psi (fderiv ℝ (fderiv ℝ g) v) := by
  refine ContinuousMultilinearMap.ext fun m => ?_
  rw [iteratedFDeriv_two_apply, adj_sol_Psi_apply]

set_option maxSynthPendingDepth 3

/-- Restriction of a `Phase`-covector to the velocity directions. -/
noncomputable def adj_sol_pre : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
  ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ Pos Pos)

/-- Restriction of a `Phase` bilinear form to the velocity directions. -/
noncomputable def adj_sol_res : (Phase →L[ℝ] Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.postcomp Pos adj_sol_pre).comp
    (ContinuousLinearMap.precomp (Phase →L[ℝ] ℝ) (ContinuousLinearMap.inr ℝ Pos Pos))

theorem adj_sol_res_apply (A : Phase →L[ℝ] Phase →L[ℝ] ℝ) (h k : Pos) :
    adj_sol_res A h k = A (0, h) (0, k) := rfl

/-- The flip of bilinear forms on `Phase`. -/
noncomputable def adj_sol_flip : (Phase →L[ℝ] Phase →L[ℝ] ℝ) →L[ℝ] (Phase →L[ℝ] Phase →L[ℝ] ℝ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ Phase Phase ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem adj_sol_flip_apply (A : Phase →L[ℝ] Phase →L[ℝ] ℝ) (h k : Phase) : adj_sol_flip A h k = A k h := rfl

/-- Cyclic symmetry of the third derivative of a `C^4` function. -/
theorem adj_sol_sym {g : Phase → ℝ} (hg : ContDiff ℝ 4 g) (y a b c : Phase) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y b c a := by
  have sm1 : ContDiff ℝ 3 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have sm2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ g)) := sm1.fderiv_right (by norm_num)
  have d2 : HasFDerivAt (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y) y :=
    (sm2.differentiable (by norm_num) y).hasFDerivAt
  set Φ2 := fderiv ℝ (fderiv ℝ g) with hΦ2
  set Φ3 := fderiv ℝ Φ2 y with hΦ3
  have s12 : Φ3 a b = Φ3 b a := by
    rw [hΦ3, hΦ2]
    exact (sm1.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq a b
  have s0 : ∀ y' b c, Φ2 y' b c = Φ2 y' c b := fun y' b c =>
    ((hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt.isSymmSndFDerivAt (by simp)).eq b c
  have s23 : Φ3 b a c = Φ3 b c a := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ (Phase →L[ℝ] ℝ) a).hasFDerivAt.comp y d2)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ (Phase →L[ℝ] ℝ) c).hasFDerivAt.comp y d2)
    have e : ((ContinuousLinearMap.apply ℝ ℝ c) ∘ (ContinuousLinearMap.apply ℝ (Phase →L[ℝ] ℝ) a) ∘ Φ2) =
        ((ContinuousLinearMap.apply ℝ ℝ a) ∘ (ContinuousLinearMap.apply ℝ (Phase →L[ℝ] ℝ) c) ∘ Φ2) := by
      funext y'
      exact s0 y' a c
    have := h1.unique (e ▸ h2)
    exact congrArg (fun M => M b) this
  rw [s12, s23]

end ChaosF.Proofs
