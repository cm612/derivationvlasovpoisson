module

public import VPFPChaos.Remark3.Defs
public import VPFPChaos.Occupation.GeneratorBound
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import VPFPChaos.Stops.FirstGen

/-! # Integration by parts and the chain rule (Remark 3, R3.7 and R3.12)

Integration by parts in `x` on the torus (`cell_fderiv_torus`, from the Mathlib divergence theorem on a box)
and on the whole space (`cell_fderiv_whole`), in `v` for compactly supported test functions (`ibp_v_grad`,
`ibp_v_lap`), the pointwise chain rule for concave `Θ(h)` (`concave_chain`), and the adjoint identity
`ibp_pdeOp`. -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos
open scoped NNReal ENNReal

/-- Integral of a directional derivative over the unit box of `Fin 3 → ℝ`, for a function periodic in
each coordinate direction. -/
theorem box_periodic (G : (Fin 3 → ℝ) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hper : ∀ (x : Fin 2 → ℝ) (i : Fin 3), G (Fin.insertNth i (1 : ℝ) x) = G (Fin.insertNth i (0 : ℝ) x))
    (u : Fin 3 → ℝ) :
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, fderiv ℝ G y u = 0 := by
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => G y • u
  let f' : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := fun y => (fderiv ℝ G y).smulRight u
  have hG1 : ∀ y, HasFDerivAt G (fderiv ℝ G y) y := fun y =>
    ((hG.differentiable (by simp)) y).hasFDerivAt
  have hf : ∀ y, HasFDerivAt f (f' y) y := fun y => (hG1 y).smul_const u
  have hfc : ContinuousOn f (Icc (0 : Fin 3 → ℝ) 1) := (hG.continuous.smul continuous_const).continuousOn
  have hDF : ∀ y, ∑ j, f' y (Pi.single j 1) j = fderiv ℝ G y u := by
    intro y
    conv_rhs => rw [pi_eq_sum_univ' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f', mul_comm]
  have hcont : Continuous fun y => fderiv ℝ G y u :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : IntegrableOn (fun x => ∑ j, f' x (Pi.single j 1) j) (Icc (0 : Fin 3 → ℝ) 1) volume := by
    simp only [hDF]
    exact hcont.integrableOn_Icc
  have hint := integral_divergence_of_hasFDerivAt_off_countable (n := 2) (0 : Fin 3 → ℝ) 1
    (by intro j; simp) f f' ∅ Set.countable_empty hfc (fun x _ => hf x) hi
  simp only [hDF] at hint
  rw [hint]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [f, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply, hper, sub_self]

/-- The half-open unit box and the closed one agree up to a null set. -/
theorem pi_Ico_ae_Icc :
    (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1) =ᵐ[volume] Icc (0 : Fin 3 → ℝ) 1 := by
  rw [ae_eq_set]
  constructor
  · have hempty : (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1) \ Icc (0 : Fin 3 → ℝ) 1 = ∅ := by
      ext y
      simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro h1
      exact ⟨fun i => (h1 i (mem_univ i)).1, fun i => (h1 i (mem_univ i)).2.le⟩
    rw [hempty, measure_empty]
  · have hsub : Icc (0 : Fin 3 → ℝ) 1 \ (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1)
        ⊆ ⋃ i : Fin 3, {y : Fin 3 → ℝ | y i = 1} := by
      intro y hy
      obtain ⟨hyI, hyN⟩ := hy
      simp only [mem_iUnion, mem_setOf_eq]
      by_contra hne
      push_neg at hne
      apply hyN
      intro i _
      exact ⟨(Pi.le_def.1 hyI.1 i), lt_of_le_of_ne (Pi.le_def.1 hyI.2 i) (hne i)⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => ?_
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i 1

/-- Change of variables from the torus cell in `Pos` to the unit box in `Fin 3 → ℝ`. -/
theorem torus_cell_transfer (F : Pos → ℝ) :
    ∫ x in Geometry.cell Geometry.torus, F x
      = ∫ y in Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1), F (WithLp.toLp 2 y) := by
  have hcell : (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) ⁻¹' Geometry.cell Geometry.torus
      = Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1) := by
    ext x
    simp [Geometry.cell, Set.mem_Ico]
  rw [← hcell]
  exact ((PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.measurableEmbedding F _).symm

/-- The integral of a directional derivative over the torus cell vanishes for a `ℤ³`-periodic `C¹`
function. -/
theorem cell_fderiv_torus (G : Pos → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hper : ∀ x : Pos, ∀ y ∈ Geometry.lattice, G (x + y) = G x) (u : Pos) :
    ∫ x in Geometry.cell Geometry.torus, fderiv ℝ G x u = 0 := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] Pos := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hL : ∀ y, L y = WithLp.toLp 2 y := fun y => rfl
  let g : (Fin 3 → ℝ) → ℝ := fun y => G (L y)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hG.comp L.contDiff
  have hgd : ∀ y v, fderiv ℝ g y v = fderiv ℝ G (L y) (L v) := by
    intro y v
    have h1 : HasFDerivAt G (fderiv ℝ G (L y)) (L y) :=
      ((hG.differentiable (by simp)) _).hasFDerivAt
    have h2 : HasFDerivAt g ((fderiv ℝ G (L y)).comp (L : (Fin 3 → ℝ) →L[ℝ] Pos)) y :=
      h1.comp y L.toContinuousLinearMap.hasFDerivAt
    rw [h2.fderiv]
    rfl
  have hperg : ∀ (x : Fin 2 → ℝ) (i : Fin 3),
      g (Fin.insertNth i (1 : ℝ) x) = g (Fin.insertNth i (0 : ℝ) x) := by
    intro x i
    have hv : L (Fin.insertNth i (1 : ℝ) x) = L (Fin.insertNth i (0 : ℝ) x) + L (Pi.single i 1) := by
      rw [← map_add]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Pi.single_apply, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hmem : L (Pi.single i 1) ∈ Geometry.lattice := by
      intro j
      refine ⟨if j = i then 1 else 0, ?_⟩
      by_cases hj : j = i
      · subst hj
        simp [hL]
      · simp [hL, hj]
    show G (L (Fin.insertNth i (1 : ℝ) x)) = G (L (Fin.insertNth i (0 : ℝ) x))
    rw [hv]
    exact hper _ _ hmem
  have key : ∫ x in Geometry.cell Geometry.torus, fderiv ℝ G x u
      = ∫ y in Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1), fderiv ℝ g y (L.symm u) := by
    rw [torus_cell_transfer (fun x => fderiv ℝ G x u)]
    have hLu : L (L.symm u) = u := L.apply_symm_apply u
    simp only [hgd, hLu, hL]
  rw [key, setIntegral_congr_set pi_Ico_ae_Icc]
  exact box_periodic g hg hperg (L.symm u)

/-- The integral of a directional derivative over `ℝ³` vanishes for a compactly supported `C¹` function. -/
theorem cell_fderiv_whole (G : Pos → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hcs : HasCompactSupport G) (u : Pos) :
    ∫ x, fderiv ℝ G x u = 0 := by
  have hcsD : HasCompactSupport (fun x => fderiv ℝ G x u) := by
    have h1 : HasCompactSupport (fderiv ℝ G) := hcs.fderiv (𝕜 := ℝ)
    exact h1.comp_left (g := fun L : Pos →L[ℝ] ℝ => L u) (by simp)
  have hcont : Continuous fun x => fderiv ℝ G x u :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : Integrable (fun x => fderiv ℝ (fun _ : Pos => (1 : ℝ)) x u * G x) := by
    have e : (fun x => fderiv ℝ (fun _ : Pos => (1 : ℝ)) x u * G x) = fun _ => 0 := by
      funext x
      simp
    rw [e]
    exact integrable_zero _ _ _
  have hint2 : Integrable (fun x => (fun _ : Pos => (1 : ℝ)) x * fderiv ℝ G x u) := by
    have e : (fun x => (fun _ : Pos => (1 : ℝ)) x * fderiv ℝ G x u) = fun x => fderiv ℝ G x u := by
      funext x
      simp
    rw [e]
    exact hcont.integrable_of_hasCompactSupport hcsD
  have hint3 : Integrable (fun x => (fun _ : Pos => (1 : ℝ)) x * G x) := by
    have e : (fun x => (fun _ : Pos => (1 : ℝ)) x * G x) = G := by
      funext x
      simp
    rw [e]
    exact hG.continuous.integrable_of_hasCompactSupport hcs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Pos => (1 : ℝ)) (g := G) (v := u) hint1 hint2 hint3
    (fun x _ => differentiableAt_const _) (fun x _ => (hG.differentiable (by simp)) x)
  simpa using h

/-- The inner product of a vector with the gradient is the directional derivative. -/
theorem inner_gradient_eq_fderiv (f : Pos → ℝ) (x v : Pos) :
    inner ℝ v (gradient f x) = fderiv ℝ f x v := by
  rw [real_inner_comm]
  exact inner_gradient_left

/-- The `x`-derivative of a partial function of a phase function. -/
theorem partial_fderiv_phase (Φ : Phase → ℝ) (hΦ : Differentiable ℝ Φ) (x v w : Pos) :
    fderiv ℝ (fun y => Φ (y, v)) x w = fderiv ℝ Φ (x, v) (w, 0) := by
  have hA : HasFDerivAt (fun y : Pos => (y, v)) ((ContinuousLinearMap.id ℝ Pos).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have h := (hΦ (x, v)).hasFDerivAt.comp x hA
  show fderiv ℝ (Φ ∘ fun y : Pos => (y, v)) x w = _
  rw [h.fderiv]
  simp

/-- If the partial function vanishes identically, its `x`-derivative vanishes. -/
theorem partial_fderiv_zero (Φ : Phase → ℝ) (v : Pos) (hv : ∀ y, Φ (y, v) = 0) (x w : Pos) :
    fderiv ℝ (fun y => Φ (y, v)) x w = 0 := by
  have e : (fun y => Φ (y, v)) = fun _ => 0 := funext hv
  rw [e]
  simp

/-- If the partial function vanishes for large `‖y‖`, its `x`-derivative vanishes there. -/
theorem partial_fderiv_zero_far (Φ : Phase → ℝ) (v : Pos) (R : ℝ) (hv : ∀ y : Pos, R < ‖y‖ → Φ (y, v) = 0)
    (x w : Pos) (hx : R < ‖x‖) :
    fderiv ℝ (fun y => Φ (y, v)) x w = 0 := by
  have hev : (fun y => Φ (y, v)) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) (fun y hy => hv y hy)
  rw [hev.fderiv_eq]
  simp

/-- Fubini on `s × ℝ³` with the outer integral over the velocity. -/
theorem cell_fubini_swap (F : Phase → ℝ) (s : Set Pos) (hF : IntegrableOn F (s ×ˢ univ)) :
    ∫ z in s ×ˢ univ, F z = ∫ v, ∫ x in s, F (x, v) := by
  have hF' : IntegrableOn F (s ×ˢ univ) (volume.prod volume) := hF
  show ∫ z in s ×ˢ univ, F z ∂(volume.prod volume) = _
  rw [setIntegral_prod F hF']
  simp only [Measure.restrict_univ]
  have hint : Integrable (Function.uncurry fun x y => F (x, y))
      ((volume.restrict s).prod (volume : Measure Pos)) := by
    have h2 : (volume.restrict s).prod (volume : Measure Pos)
        = ((volume : Measure Pos).restrict s).prod ((volume : Measure Pos).restrict univ) := by
      rw [Measure.restrict_univ]
    rw [h2, Measure.prod_restrict]
    exact hF
  exact integral_integral_swap hint

/-- The unit cell of the torus lies in the ball of radius `2`. -/
theorem cell_subset_closedBall : Geometry.cell Geometry.torus ⊆ Metric.closedBall (0 : Pos) 2 := by
  intro x hx
  have hx' : ∀ i, 0 ≤ x i ∧ x i < 1 := hx
  have key : ∀ i, ‖x i‖ ^ 2 ≤ 1 := fun i => by
    have h1 := hx' i
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    nlinarith [h1.2, h1.1]
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => key i
    _ ≤ 2 ^ 2 := by norm_num [Fin.sum_univ_three]

/-- **R3.12 Integration by parts in `x`.** For a periodic (torus) or compactly supported (whole) phase
function `W` against a phase test `Ψ`, the transport term integrates to zero over the domain. -/
theorem ibp_x (G : Geometry) (Ψ W : Phase → ℝ) (hΨ : IsPhaseTest G Ψ)
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hWp : IsPeriodicPhase G W) :
    ∫ z in G.domain, inner ℝ z.2 (gradient (fun x => Ψ (x, z.2) * W (x, z.2)) z.1) = 0 := by
  have hΦC : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => Ψ z * W z) := hΨ.1.mul hW
  have hΦd : Differentiable ℝ (fun z : Phase => Ψ z * W z) := hΦC.differentiable (by simp)
  have hFc : Continuous (fun z : Phase => fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0)) :=
    (hΦC.continuous_fderiv (by simp)).clm_apply (continuous_snd.prodMk continuous_const)
  have hpart : ∀ z : Phase, inner ℝ z.2 (gradient (fun x => Ψ (x, z.2) * W (x, z.2)) z.1)
      = fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0) := fun z => by
    rw [inner_gradient_eq_fderiv]
    exact partial_fderiv_phase _ hΦd z.1 z.2 z.2
  simp only [hpart]
  obtain ⟨R, hR⟩ := hΨ.2.2.1
  have hvzero : ∀ v : Pos, R < ‖v‖ → ∀ y : Pos, Ψ (y, v) * W (y, v) = 0 := fun v hv y => by
    rw [hR (y, v) hv, zero_mul]
  have hFzero : ∀ z : Phase, R < ‖z.2‖ →
      fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0) = 0 := fun z hz => by
    rw [← partial_fderiv_phase _ hΦd z.1 z.2 z.2]
    exact partial_fderiv_zero (fun z : Phase => Ψ z * W z) _ (fun y => hvzero z.2 hz y) _ _
  cases G with
  | whole =>
    obtain ⟨R', hR'⟩ := hΨ.2.2.2 rfl
    have hvzero' : ∀ v : Pos, ∀ y : Pos, R' < ‖y‖ → Ψ (y, v) * W (y, v) = 0 := fun v y hy => by
      rw [hR' (y, v) hy, zero_mul]
    have hFzero' : ∀ z : Phase, (R < ‖z.2‖ ∨ R' < ‖z.1‖) →
        fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0) = 0 := by
      intro z hz
      rcases hz with h | h
      · exact hFzero z h
      · rw [← partial_fderiv_phase _ hΦd z.1 z.2 z.2]
        exact partial_fderiv_zero_far (fun z : Phase => Ψ z * W z) _ R' (fun y hy => hvzero' z.2 y hy) _ _ h
    have hcs : HasCompactSupport (fun z : Phase => fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0)) := by
      refine HasCompactSupport.intro (K := Metric.closedBall (0 : Pos) (max R R') ×ˢ Metric.closedBall (0 : Pos) (max R R'))
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (fun z hz => hFzero' z ?_)
      by_contra hc
      push_neg at hc
      exact hz ⟨mem_closedBall_zero_iff.2 (le_max_of_le_right hc.2),
        mem_closedBall_zero_iff.2 (le_max_of_le_left hc.1)⟩
    have hint : Integrable (fun z : Phase => fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0)) (volume.prod volume) :=
      hFc.integrable_of_hasCompactSupport hcs
    unfold Geometry.domain Geometry.cell
    rw [Set.univ_prod_univ, Measure.restrict_univ]
    have hv : ∀ v : Pos, ∫ x, fderiv ℝ (fun z : Phase => Ψ z * W z) (x, v) (v, 0) = 0 := by
      intro v
      have hcsv : HasCompactSupport (fun y : Pos => Ψ (y, v) * W (y, v)) := by
        refine HasCompactSupport.intro (K := Metric.closedBall (0 : Pos) R') (isCompact_closedBall _ _) (fun y hy => ?_)
        have hy' : R' < ‖y‖ := not_le.1 (fun h => hy (mem_closedBall_zero_iff.2 h))
        exact hvzero' v y hy'
      have hcdv : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => Ψ (y, v) * W (y, v)) :=
        hΦC.comp (contDiff_id.prodMk contDiff_const)
      have e : ∀ x : Pos, fderiv ℝ (fun z : Phase => Ψ z * W z) (x, v) (v, 0)
          = fderiv ℝ (fun y : Pos => Ψ (y, v) * W (y, v)) x v := fun x =>
        (partial_fderiv_phase _ hΦd x v v).symm
      simp only [e]
      exact cell_fderiv_whole _ hcdv hcsv v
    rw [show (volume : Measure Phase) = volume.prod volume from rfl, integral_prod_symm _ hint]
    simp only [hv, integral_zero]
  | torus =>
    have hint : IntegrableOn (fun z : Phase => fderiv ℝ (fun z : Phase => Ψ z * W z) z (z.2, 0))
        (Geometry.cell Geometry.torus ×ˢ univ) := by
      apply IntegrableOn.of_forall_sdiff_eq_zero (s := Metric.closedBall (0 : Pos) 2 ×ˢ Metric.closedBall (0 : Pos) R)
      · exact (hFc.continuousOn).integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      · exact (measurableSet_cell _).prod MeasurableSet.univ
      · rintro z ⟨hz1, hz2⟩
        apply hFzero
        by_contra hc
        push_neg at hc
        exact hz2 ⟨cell_subset_closedBall hz1.1, mem_closedBall_zero_iff.2 hc⟩
    unfold Geometry.domain
    rw [cell_fubini_swap _ (Geometry.cell Geometry.torus) hint]
    have hv : ∀ v : Pos, ∫ x in Geometry.cell Geometry.torus,
        fderiv ℝ (fun z : Phase => Ψ z * W z) (x, v) (v, 0) = 0 := by
      intro v
      have hper : ∀ x : Pos, ∀ y ∈ Geometry.lattice,
          (fun y : Pos => Ψ (y, v) * W (y, v)) (x + y) = (fun y : Pos => Ψ (y, v) * W (y, v)) x := by
        intro x y hy
        show Ψ (x + y, v) * W (x + y, v) = Ψ (x, v) * W (x, v)
        rw [hΨ.2.1 (x, v) y hy, hWp (x, v) y hy]
      have hcdv : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => Ψ (y, v) * W (y, v)) :=
        hΦC.comp (contDiff_id.prodMk contDiff_const)
      have e : ∀ x : Pos, fderiv ℝ (fun z : Phase => Ψ z * W z) (x, v) (v, 0)
          = fderiv ℝ (fun y : Pos => Ψ (y, v) * W (y, v)) x v := fun x =>
        (partial_fderiv_phase _ hΦd x v v).symm
      simp only [e]
      exact cell_fderiv_torus _ hcdv hper v
    simp only [hv, integral_zero]

/-- One-direction integration by parts with compact support in the first factor. -/
theorem ibp_dir_gen (f g : Pos → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : Pos) :
    ∫ x, f x * fderiv ℝ g x b = -∫ x, fderiv ℝ f x b * g x := by
  have hcontg : Continuous fun x => fderiv ℝ g x b :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcontf : Continuous fun x => fderiv ℝ f x b :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcsf : HasCompactSupport (fun x => fderiv ℝ f x b) :=
    hfc.fderiv (𝕜 := ℝ) |>.comp_left (g := fun L : Pos →L[ℝ] ℝ => L b) (by simp)
  have hint1 : Integrable (fun x => fderiv ℝ f x b * g x) :=
    (hcontf.mul hg.continuous).integrable_of_hasCompactSupport hcsf.mul_right
  have hint2 : Integrable (fun x => f x * fderiv ℝ g x b) :=
    (hf.continuous.mul hcontg).integrable_of_hasCompactSupport hfc.mul_right
  have hint3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g) (v := b)
    hint1 hint2 hint3 (fun x _ => (hf.differentiable (by simp)) x)
    (fun x _ => (hg.differentiable (by simp)) x) |>.trans (by rfl)

/-- The directional derivative of a directional derivative: `∂_b (∂_b W) = ∂_b∂_b W`. -/
theorem fderiv_apply_self (W : Pos → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (x b : Pos) :
    fderiv ℝ (fun y => fderiv ℝ W y b) x b = fderiv ℝ (fderiv ℝ W) x b b := by
  have hd : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (m := 1) (by simp)
  have h1 : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) x) x :=
    (hd.differentiable (by simp) x).hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const b x)
  rw [h2.fderiv]
  simp

/-- The Laplacian as the sum of second directional derivatives in an orthonormal basis. -/
theorem laplacian_eq_sum_second (f : Pos → ℝ) (x : Pos) :
    Laplacian.laplacian f x
      = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The velocity integration by parts for a gradient: `∫ e · ∇(ΨW) = 0` (compact support). -/
theorem ibp_v_grad (e : Pos) (Ψ' W' : Pos → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ')
    (hΨc : HasCompactSupport Ψ') (hW : ContDiff ℝ (⊤ : ℕ∞) W') :
    ∫ v : Pos, inner ℝ e (gradient (fun v => Ψ' v * W' v) v) = 0 := by
  simp only [inner_gradient_eq_fderiv]
  exact cell_fderiv_whole (fun v => Ψ' v * W' v) (hΨ.mul hW) hΨc.mul_right e

/-- One-direction Green identity: `∫ Ψ ∂_b∂_b W = ∫ (∂_b∂_b Ψ) W`. -/
theorem ibp_dir_second (Ψ' W' : Pos → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ') (hΨc : HasCompactSupport Ψ')
    (hW : ContDiff ℝ (⊤ : ℕ∞) W') (b : Pos) :
    ∫ v, Ψ' v * fderiv ℝ (fderiv ℝ W') v b b = ∫ v, fderiv ℝ (fderiv ℝ Ψ') v b b * W' v := by
  have hgb : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ W' x b) :=
    (hW.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply (contDiff_const (c := b))
  have hab : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ Ψ' x b) :=
    (hΨ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply (contDiff_const (c := b))
  have habc : HasCompactSupport (fun x => fderiv ℝ Ψ' x b) :=
    hΨc.fderiv (𝕜 := ℝ) |>.comp_left (g := fun L : Pos →L[ℝ] ℝ => L b) (by simp)
  have s1 := ibp_dir_gen Ψ' (fun x => fderiv ℝ W' x b) hΨ hΨc hgb b
  have s2 := ibp_dir_gen (fun x => fderiv ℝ Ψ' x b) W' hab habc hW b
  simp only [fderiv_apply_self W' hW, fderiv_apply_self Ψ' hΨ] at s1 s2
  rw [s1, s2, neg_neg]

/-- Green's identity in `v` for compactly supported functions: `∫ Ψ ΔW = ∫ W ΔΨ`. -/
theorem ibp_v_lap (Ψ' W' : Pos → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ')
    (hΨc : HasCompactSupport Ψ') (hW : ContDiff ℝ (⊤ : ℕ∞) W') :
    ∫ v : Pos, Ψ' v * Laplacian.laplacian W' v = ∫ v : Pos, W' v * Laplacian.laplacian Ψ' v := by
  have hcont2 : ∀ (F : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ b : Pos,
      Continuous fun v => fderiv ℝ (fderiv ℝ F) v b b := fun F hF b => by
    have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by simp)
    exact ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const
  have hint1 : ∀ (F : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ b : Pos,
      Integrable (fun v => Ψ' v * fderiv ℝ (fderiv ℝ F) v b b) := fun F hF b =>
    (hΨ.continuous.mul (hcont2 F hF b)).integrable_of_hasCompactSupport hΨc.mul_right
  have hint2 : ∀ b : Pos, Integrable (fun v => fderiv ℝ (fderiv ℝ Ψ') v b b * W' v) := fun b => by
    have hcs : HasCompactSupport (fun v => fderiv ℝ (fderiv ℝ Ψ') v b b) :=
      (hΨc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ) |>.comp_left (g := fun L : Pos →L[ℝ] Pos →L[ℝ] ℝ => L b b)
        (by simp)
    exact ((hcont2 Ψ' hΨ b).mul hW.continuous).integrable_of_hasCompactSupport hcs.mul_right
  calc ∫ v : Pos, Ψ' v * Laplacian.laplacian W' v
      = ∫ v : Pos, ∑ i, Ψ' v * fderiv ℝ (fderiv ℝ W') v (stdOrthonormalBasis ℝ Pos i)
          (stdOrthonormalBasis ℝ Pos i) := by
        congr 1
        funext v
        rw [laplacian_eq_sum_second, Finset.mul_sum]
    _ = ∑ i, ∫ v : Pos, Ψ' v * fderiv ℝ (fderiv ℝ W') v (stdOrthonormalBasis ℝ Pos i)
          (stdOrthonormalBasis ℝ Pos i) :=
        integral_finsetSum _ fun i _ => hint1 W' hW _
    _ = ∑ i, ∫ v : Pos, fderiv ℝ (fderiv ℝ Ψ') v (stdOrthonormalBasis ℝ Pos i)
          (stdOrthonormalBasis ℝ Pos i) * W' v :=
        Finset.sum_congr rfl fun i _ => ibp_dir_second Ψ' W' hΨ hΨc hW _
    _ = ∫ v : Pos, ∑ i, fderiv ℝ (fderiv ℝ Ψ') v (stdOrthonormalBasis ℝ Pos i)
          (stdOrthonormalBasis ℝ Pos i) * W' v :=
        (integral_finsetSum _ fun i _ => hint2 _).symm
    _ = ∫ v : Pos, W' v * Laplacian.laplacian Ψ' v := by
        congr 1
        funext v
        rw [laplacian_eq_sum_second, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}

/-- **R3.7 Pointwise chain rule.** For smooth `Θ`, the transport, field and velocity-diffusion operator
applied to `Θ(h)` gives `-σ Θ''(h) |∇_v h|²` where `h` solves the equation at `z`. -/
theorem concave_chain (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ) (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (z : Phase)
    (hz : deriv (fun s => h s z) t + inner ℝ z.2 (gradient (fun x => h t (x, z.2)) z.1)
      + inner ℝ (fieldOf I h t z.1) (gradient (fun v => h t (z.1, v)) z.2)
      = I.σ * Laplacian.laplacian (fun v => h t (z.1, v)) z.2) :
    deriv (fun s => Θ (h s z)) t + inner ℝ z.2 (gradient (fun x => Θ (h t (x, z.2))) z.1)
      + inner ℝ (fieldOf I h t z.1) (gradient (fun v => Θ (h t (z.1, v))) z.2)
      - I.σ * Laplacian.laplacian (fun v => Θ (h t (z.1, v))) z.2
      = - I.σ * iteratedDeriv 2 Θ (h t z) * ‖gradient (fun v => h t (z.1, v)) z.2‖ ^ 2 := by
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hHc : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => h p.1 p.2) (t, z) :=
    hS.smooth.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ _⟩)
  have hHd : DifferentiableAt ℝ (fun p : ℝ × Phase => h p.1 p.2) (t, z) :=
    hHc.differentiableAt (by simp)
  have hΘd : ∀ r : ℝ, HasDerivAt Θ (deriv Θ r) r := fun r =>
    ((hΘ.differentiable (by simp)) r).hasDerivAt
  -- time derivative
  have hA1 : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : Phase)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have hsd0 : HasDerivAt ((fun p : ℝ × Phase => h p.1 p.2) ∘ fun s : ℝ => (s, z))
      (fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) (t, z) ((1 : ℝ), (0 : Phase))) t :=
    hHd.hasFDerivAt.comp_hasDerivAt t hA1
  have hsd : HasDerivAt (fun s => h s z) (deriv (fun s => h s z) t) t :=
    hsd0.differentiableAt.hasDerivAt
  have e1 : deriv (fun s => Θ (h s z)) t = deriv Θ (h t z) * deriv (fun s => h s z) t :=
    ((hΘd (h t z)).comp t hsd).deriv
  -- transport term
  have hA2 : HasFDerivAt (fun x : Pos => ((t : ℝ), (x, z.2)))
      ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod 0)) z.1 :=
    (hasFDerivAt_const t z.1).prodMk ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hgx := hHd.hasFDerivAt.comp z.1 hA2
  have hcx := (hΘd (h t z)).comp_hasFDerivAt z.1 hgx
  have hgx' : fderiv ℝ (fun x : Pos => h t (x, z.2)) z.1
      = (fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) (t, z)).comp
          ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod 0)) := hgx.fderiv
  have hcx' : fderiv ℝ (fun x : Pos => Θ (h t (x, z.2))) z.1
      = deriv Θ (h t z) • fderiv ℝ (fun x : Pos => h t (x, z.2)) z.1 := by
    rw [hgx']
    exact hcx.fderiv
  have e2 : inner ℝ z.2 (gradient (fun x => Θ (h t (x, z.2))) z.1)
      = deriv Θ (h t z) * inner ℝ z.2 (gradient (fun x => h t (x, z.2)) z.1) := by
    rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, hcx']
    simp [smul_eq_mul]
  -- field term
  have hA3 : HasFDerivAt (fun v : Pos => ((t : ℝ), (z.1, v)))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) z.2 :=
    (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hgv := hHd.hasFDerivAt.comp z.2 hA3
  have hcv := (hΘd (h t z)).comp_hasFDerivAt z.2 hgv
  have hgv' : fderiv ℝ (fun v : Pos => h t (z.1, v)) z.2
      = (fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) (t, z)).comp
          ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) := hgv.fderiv
  have hcv' : fderiv ℝ (fun v : Pos => Θ (h t (z.1, v))) z.2
      = deriv Θ (h t z) • fderiv ℝ (fun v : Pos => h t (z.1, v)) z.2 := by
    rw [hgv']
    exact hcv.fderiv
  have e3 : inner ℝ (fieldOf I h t z.1) (gradient (fun v => Θ (h t (z.1, v))) z.2)
      = deriv Θ (h t z) * inner ℝ (fieldOf I h t z.1) (gradient (fun v => h t (z.1, v)) z.2) := by
    rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, hcv']
    simp [smul_eq_mul]
  -- velocity Laplacian
  have hfc : ContDiffAt ℝ 2 (fun v => h t (z.1, v)) z.2 :=
    (hHc.comp z.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).of_le (by simp)
  have hgc : ContDiffAt ℝ 2 Θ ((fun v => h t (z.1, v)) z.2) :=
    (hΘ.contDiffAt).of_le (by simp)
  have e4 : Laplacian.laplacian (fun v => Θ (h t (z.1, v))) z.2
      = deriv Θ (h t z) * Laplacian.laplacian (fun v => h t (z.1, v)) z.2
        + deriv (deriv Θ) (h t z) * ‖gradient (fun v => h t (z.1, v)) z.2‖ ^ 2 :=
    occ_laplacian_comp hfc hgc
  have hid : iteratedDeriv 2 Θ (h t z) = deriv (deriv Θ) (h t z) := by
    simp [iteratedDeriv_succ]
  rw [e1, e2, e3, e4, hid]
  linear_combination (deriv Θ (h t z)) * hz

/-- Integrability over the domain of a continuous phase function vanishing for large velocities (and,
on the whole space, for large positions). -/
theorem integrableOn_domain_cont (G : Geometry) (F : Phase → ℝ) (hF : Continuous F) (R : ℝ)
    (hv : ∀ z : Phase, R < ‖z.2‖ → F z = 0)
    (hx : G = .whole → ∃ R' : ℝ, ∀ z : Phase, R' < ‖z.1‖ → F z = 0) :
    IntegrableOn F G.domain := by
  cases G with
  | whole =>
    obtain ⟨R', hR'⟩ := hx rfl
    have hcs : HasCompactSupport F := by
      refine HasCompactSupport.intro (K := Metric.closedBall (0 : Pos) (max R R') ×ˢ
        Metric.closedBall (0 : Pos) (max R R'))
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (fun z hz => ?_)
      by_cases h1 : R < ‖z.2‖
      · exact hv z h1
      by_cases h2 : R' < ‖z.1‖
      · exact hR' z h2
      exfalso
      exact hz ⟨mem_closedBall_zero_iff.2 (le_max_of_le_right (not_lt.1 h2)),
        mem_closedBall_zero_iff.2 (le_max_of_le_left (not_lt.1 h1))⟩
    have hint : Integrable F volume := hF.integrable_of_hasCompactSupport hcs
    unfold Geometry.domain Geometry.cell
    rw [Set.univ_prod_univ]
    exact hint.integrableOn
  | torus =>
    have hint : IntegrableOn F (Metric.closedBall (0 : Pos) 2 ×ˢ Metric.closedBall (0 : Pos) R) :=
      hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    unfold Geometry.domain
    refine IntegrableOn.of_forall_sdiff_eq_zero hint ((measurableSet_cell _).prod MeasurableSet.univ) ?_
    rintro z ⟨hz1, hz2⟩
    apply hv
    by_contra hc
    push_neg at hc
    exact hz2 ⟨cell_subset_closedBall hz1.1, mem_closedBall_zero_iff.2 hc⟩

/-- The product rule for the gradient in the `x` variable, paired with a direction. -/
theorem inner_gradient_mul_eq (f g : Pos → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x v : Pos) :
    inner ℝ v (gradient (fun y => f y * g y) x)
      = g x * inner ℝ v (gradient f x) + f x * inner ℝ v (gradient g x) := by
  have hm : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    fderiv_mul (hf x) (hg x)
  rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, hm]
  simp [smul_eq_mul]
  ring

/-- A gradient vanishes at a point where the function vanishes near that point. -/
theorem gradient_zero_of_eventually (f : Pos → ℝ) (x : Pos) (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    gradient f x = 0 := by
  have e : f =ᶠ[𝓝 x] fun _ => 0 := h
  unfold gradient
  rw [e.fderiv_eq]
  simp

/-- The velocity gradient of `z ↦ b(z.1, ·)` at `z.2` depends continuously on `z`. -/
theorem continuous_gradient_partial_v (b : Phase → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    Continuous fun z : Phase => gradient (fun v : Pos => b (z.1, v)) z.2 := by
  have key : ∀ z : Phase, gradient (fun v : Pos => b (z.1, v)) z.2
      = (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ b z).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) := by
    intro z
    have hA : HasFDerivAt (fun v : Pos => (z.1, v)) ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have h := ((hb.differentiable (by simp)) z).hasFDerivAt.comp z.2 hA
    have h' : fderiv ℝ (fun v : Pos => b (z.1, v)) z.2
        = (fderiv ℝ b z).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) := h.fderiv
    unfold gradient
    rw [h']
  have hc : Continuous fun z : Phase => (fderiv ℝ b z).comp
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) :=
    (hb.continuous_fderiv (by simp)).clm_comp continuous_const
  have e : (fun z : Phase => gradient (fun v : Pos => b (z.1, v)) z.2)
      = fun z : Phase => (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ b z).comp
          ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) := funext key
  rw [e]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hc

/-- A radius outside of which a phase test function vanishes in the velocity variable, and in the
position variable on the whole space. -/
theorem exists_radius_phase (G : Geometry) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest G Ψ) :
    ∃ ρ : ℝ, 2 ≤ ρ ∧ (∀ z : Phase, ρ < ‖z.2‖ → Ψ z = 0) ∧
      (G = .whole → ∀ z : Phase, ρ < ‖z.1‖ → Ψ z = 0) := by
  obtain ⟨R1, hR1⟩ := hΨ.2.2.1
  have hR2 : ∃ R2 : ℝ, G = .whole → ∀ z : Phase, R2 < ‖z.1‖ → Ψ z = 0 := by
    by_cases hG : G = .whole
    · obtain ⟨R2, hR2⟩ := hΨ.2.2.2 hG
      exact ⟨R2, fun _ => hR2⟩
    · exact ⟨0, fun h => absurd h hG⟩
  obtain ⟨R2, hR2⟩ := hR2
  refine ⟨max 2 (max R1 R2), le_max_left _ _, fun z hz => hR1 z ?_, fun hG z hz => hR2 hG z ?_⟩
  · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hz

/-- A function of the velocity that vanishes for large velocities has compact support. -/
theorem phase_slice_compact (Ψ : Phase → ℝ) (ρ : ℝ) (hΨv : ∀ z : Phase, ρ < ‖z.2‖ → Ψ z = 0)
    (x : Pos) : HasCompactSupport (fun v : Pos => Ψ (x, v)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) ρ) (fun v hv => hΨv (x, v) ?_)
  exact not_le.1 (fun h => hv (mem_closedBall_zero_iff.2 h))

/-- The Laplacian vanishes at a point where the function vanishes near that point. -/
theorem laplacian_zero_of_eventually (f : Pos → ℝ) (x : Pos) (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    Laplacian.laplacian f x = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 := by
    filter_upwards [h.eventually_nhds] with y hy
    have e : f =ᶠ[𝓝 y] fun _ => 0 := hy
    rw [e.fderiv_eq]
    simp
  have h2 : fderiv ℝ (fderiv ℝ f) x = 0 := by
    have e : fderiv ℝ f =ᶠ[𝓝 x] fun _ => 0 := h1
    rw [e.fderiv_eq]
    simp
  rw [laplacian_eq_sum_second]
  simp [h2]

/-- Local integrability of `E` makes `z ↦ ⟪E(z.1), g z⟫` integrable on a box, for continuous `g`. -/
theorem integrableOn_box_E (E : Pos → Pos) (hE : LocallyIntegrable E volume) (ρ : ℝ)
    (g : Phase → Pos) (hg : Continuous g) :
    IntegrableOn (fun z : Phase => inner ℝ (E z.1) (g z))
      (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) := by
  have hSc : IsCompact (Metric.closedBall (0 : Pos) ρ) := isCompact_closedBall _ _
  have hEi : IntegrableOn E (Metric.closedBall (0 : Pos) ρ) := hE.integrableOn_isCompact hSc
  have hEn : Integrable (fun x => ‖E x‖) (volume.restrict (Metric.closedBall (0 : Pos) ρ)) :=
    hEi.norm
  obtain ⟨M, hM⟩ := (hSc.prod hSc).exists_bound_of_continuousOn hg.continuousOn
  have hone : IntegrableOn (fun _ : Pos => M) (Metric.closedBall (0 : Pos) ρ) :=
    integrableOn_const (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := (0 : Pos)) (r := ρ)).ne
  have hone' : Integrable (fun _ : Pos => M) (volume.restrict (Metric.closedBall (0 : Pos) ρ)) := hone
  have hK : MeasurableSet (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hbd : Integrable (fun z : Phase => ‖E z.1‖ * M)
      ((volume.prod volume).restrict (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) := by
    rw [← Measure.prod_restrict]
    exact Integrable.mul_prod hEn hone'
  have hEm : AEStronglyMeasurable (fun z : Phase => E z.1)
      ((volume.prod volume).restrict (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) := by
    have h := (hEi.aestronglyMeasurable).comp_fst (ν := volume.restrict (Metric.closedBall (0 : Pos) ρ))
    rw [Measure.prod_restrict] at h
    exact h
  have hpair : AEStronglyMeasurable (fun z : Phase => (E z.1, g z))
      ((volume.prod volume).restrict (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) :=
    hEm.prodMk hg.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun z : Phase => inner ℝ (E z.1) (g z))
      ((volume.prod volume).restrict (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) :=
    continuous_inner.comp_aestronglyMeasurable hpair
  have hae : ∀ᵐ z ∂((volume.prod volume).restrict
      (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)),
      ‖inner ℝ (E z.1) (g z)‖ ≤ ‖E z.1‖ * M := by
    refine (ae_restrict_iff' hK).2 (ae_of_all _ fun z hz => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
  exact Integrable.mono' hbd hmeas hae

/-- Integrability over the domain of a function vanishing outside a ball in each variable. -/
theorem integrableOn_domain_of_box (G : Geometry) (F : Phase → ℝ) (ρ : ℝ) (hρ : 2 ≤ ρ)
    (hF : IntegrableOn F (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ))
    (hv : ∀ z : Phase, ρ < ‖z.2‖ → F z = 0)
    (hx : G = .whole → ∀ z : Phase, ρ < ‖z.1‖ → F z = 0) :
    IntegrableOn F G.domain := by
  unfold Geometry.domain
  refine IntegrableOn.of_forall_sdiff_eq_zero hF ((measurableSet_cell G).prod MeasurableSet.univ) ?_
  rintro z ⟨hz, hzb⟩
  by_cases h2 : ρ < ‖z.2‖
  · exact hv z h2
  have h2' : ‖z.2‖ ≤ ρ := not_lt.1 h2
  cases G with
  | whole =>
    apply hx rfl z
    by_contra h1
    exact hzb ⟨mem_closedBall_zero_iff.2 (not_lt.1 h1), mem_closedBall_zero_iff.2 h2'⟩
  | torus =>
    exfalso
    have h1 : ‖z.1‖ ≤ 2 := mem_closedBall_zero_iff.1 (cell_subset_closedBall hz.1)
    exact hzb ⟨mem_closedBall_zero_iff.2 (h1.trans hρ), mem_closedBall_zero_iff.2 h2'⟩

/-- Fubini on `s × univ` with the position variable outermost. -/
theorem fubini_x_outer (F : Phase → ℝ) (s : Set Pos) (hF : IntegrableOn F (s ×ˢ univ)) :
    ∫ z in s ×ˢ univ, F z = ∫ x in s, ∫ v, F (x, v) := by
  have hF' : IntegrableOn F (s ×ˢ univ) (volume.prod volume) := hF
  show ∫ z in s ×ˢ univ, F z ∂(volume.prod volume) = _
  rw [setIntegral_prod F hF']
  simp only [Measure.restrict_univ]

/-- Integration by parts in the velocity variable on a fixed position fiber, with a constant vector. -/
theorem fiber_ibp_grad (e : Pos) (Ψ' W' : Pos → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ')
    (hΨc : HasCompactSupport Ψ') (hW : ContDiff ℝ (⊤ : ℕ∞) W') :
    ∫ v : Pos, inner ℝ e ((-(Ψ' v)) • gradient W' v) = ∫ v : Pos, inner ℝ e (W' v • gradient Ψ' v) := by
  have hΨd : Differentiable ℝ Ψ' := hΨ.differentiable (by simp)
  have hWd : Differentiable ℝ W' := hW.differentiable (by simp)
  have hsum := ibp_v_grad e Ψ' W' hΨ hΨc hW
  have hgc : Continuous fun v : Pos => inner ℝ e (gradient Ψ' v) := by
    simp only [inner_gradient_eq_fderiv]
    exact (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hWgc : Continuous fun v : Pos => inner ℝ e (gradient W' v) := by
    simp only [inner_gradient_eq_fderiv]
    exact (hW.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero : ∀ v ∉ tsupport Ψ', gradient Ψ' v = 0 := fun v hv =>
    gradient_zero_of_eventually Ψ' v (notMem_tsupport_iff_eventuallyEq.1 hv)
  have hcs1 : HasCompactSupport (fun v : Pos => W' v * inner ℝ e (gradient Ψ' v)) :=
    HasCompactSupport.intro (K := tsupport Ψ') hΨc.isCompact (fun v hv => by simp [hzero v hv])
  have hcs2 : HasCompactSupport (fun v : Pos => Ψ' v * inner ℝ e (gradient W' v)) := hΨc.mul_right
  have i1 : Integrable (fun v : Pos => W' v * inner ℝ e (gradient Ψ' v)) volume :=
    (hW.continuous.mul hgc).integrable_of_hasCompactSupport hcs1
  have i2 : Integrable (fun v : Pos => Ψ' v * inner ℝ e (gradient W' v)) volume :=
    (hΨ.continuous.mul hWgc).integrable_of_hasCompactSupport hcs2
  have hpt : ∀ v : Pos, inner ℝ e (gradient (fun y => Ψ' y * W' y) v)
      = W' v * inner ℝ e (gradient Ψ' v) + Ψ' v * inner ℝ e (gradient W' v) :=
    fun v => inner_gradient_mul_eq Ψ' W' hΨd hWd v e
  simp only [hpt] at hsum
  rw [integral_add i1 i2] at hsum
  have hL : ∀ v : Pos, inner ℝ e ((-(Ψ' v)) • gradient W' v) = -(Ψ' v * inner ℝ e (gradient W' v)) :=
    fun v => by rw [real_inner_smul_right]; ring
  have hL2 : ∀ v : Pos, inner ℝ e (W' v • gradient Ψ' v) = W' v * inner ℝ e (gradient Ψ' v) :=
    fun v => by rw [real_inner_smul_right]
  simp only [hL, hL2, integral_neg]
  linarith [hsum]


/-- Slices of a smooth phase function in the position variable are smooth. -/
theorem contDiff_slice_fst (Ψ : Phase → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (v : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => Ψ (x, v)) :=
  hΨ.comp (contDiff_id.prodMk contDiff_const)

/-- Slices of a smooth phase function in the velocity variable are smooth. -/
theorem contDiff_slice_v (Ψ : Phase → ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => Ψ (x, v)) :=
  hΨ.comp (contDiff_const.prodMk contDiff_id)

/-- The position gradient vanishes for large velocities. -/
theorem grad_fst_zero_v (Ψ : Phase → ℝ) (ρ : ℝ) (hv : ∀ z : Phase, ρ < ‖z.2‖ → Ψ z = 0)
    (z : Phase) (h : ρ < ‖z.2‖) : gradient (fun x => Ψ (x, z.2)) z.1 = 0 :=
  gradient_zero_of_eventually _ _ (Filter.Eventually.of_forall fun y => hv (y, z.2) h)

/-- The position gradient vanishes for large positions (on the whole space). -/
theorem grad_fst_zero_x (Ψ : Phase → ℝ) (ρ : ℝ) (hx : ∀ z : Phase, ρ < ‖z.1‖ → Ψ z = 0)
    (z : Phase) (h : ρ < ‖z.1‖) : gradient (fun x => Ψ (x, z.2)) z.1 = 0 :=
  gradient_zero_of_eventually _ _
    (Filter.eventually_of_mem ((isOpen_Ioi (a := ρ)).preimage continuous_norm |>.mem_nhds h)
      fun y hy => hx (y, z.2) hy)

/-- The velocity gradient vanishes for large velocities. -/
theorem grad_snd_zero_v (Ψ : Phase → ℝ) (ρ : ℝ) (hv : ∀ z : Phase, ρ < ‖z.2‖ → Ψ z = 0)
    (z : Phase) (h : ρ < ‖z.2‖) : gradient (fun v => Ψ (z.1, v)) z.2 = 0 :=
  gradient_zero_of_eventually _ _
    (Filter.eventually_of_mem ((isOpen_Ioi (a := ρ)).preimage continuous_norm |>.mem_nhds h)
      fun y hy => hv (z.1, y) hy)

/-- The velocity gradient vanishes for large positions (on the whole space). -/
theorem grad_snd_zero_x (Ψ : Phase → ℝ) (ρ : ℝ) (hx : ∀ z : Phase, ρ < ‖z.1‖ → Ψ z = 0)
    (z : Phase) (h : ρ < ‖z.1‖) : gradient (fun v => Ψ (z.1, v)) z.2 = 0 :=
  gradient_zero_of_eventually _ _ (Filter.Eventually.of_forall fun v => hx (z.1, v) h)

/-- The velocity Laplacian vanishes for large velocities. -/
theorem lap_snd_zero_v (Ψ : Phase → ℝ) (ρ : ℝ) (hv : ∀ z : Phase, ρ < ‖z.2‖ → Ψ z = 0)
    (z : Phase) (h : ρ < ‖z.2‖) : Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2 = 0 :=
  laplacian_zero_of_eventually _ _
    (Filter.eventually_of_mem ((isOpen_Ioi (a := ρ)).preimage continuous_norm |>.mem_nhds h)
      fun y hy => hv (z.1, y) hy)

/-- The velocity Laplacian vanishes for large positions (on the whole space). -/
theorem lap_snd_zero_x (Ψ : Phase → ℝ) (ρ : ℝ) (hx : ∀ z : Phase, ρ < ‖z.1‖ → Ψ z = 0)
    (z : Phase) (h : ρ < ‖z.1‖) : Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2 = 0 :=
  laplacian_zero_of_eventually _ _ (Filter.Eventually.of_forall fun v => hx (z.1, v) h)


/-- The adjoint identity `∫ Ψ (-v·∇_x W - E·∇_v W + σ Δ_v W) = ∫ W pdeOp E Ψ`, for a locally integrable field `E`. -/
theorem ibp_pdeOp (I : Interaction) (E : Pos → Pos) (hE : LocallyIntegrable E volume)
    (Ψ W : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hWp : IsPeriodicPhase I.geom W) :
    ∫ z in I.geom.domain, Ψ z * (- inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1)
        - inner ℝ (E z.1) (gradient (fun v => W (z.1, v)) z.2)
        + I.σ * Laplacian.laplacian (fun v => W (z.1, v)) z.2)
      = ∫ z in I.geom.domain, W z * pdeOp I E Ψ z := by
  unfold Geometry.domain pdeOp
  obtain ⟨ρ, hρ, hΨv, hΨx⟩ := exists_radius_phase I.geom Ψ hΨ
  have hΨC : ContDiff ℝ (⊤ : ℕ∞) Ψ := hΨ.1
  have hΨc : Continuous Ψ := hΨC.continuous
  have hWc : Continuous W := hW.continuous
  have hL : ∀ z : Phase, Ψ z * (-inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1)
      - inner ℝ (E z.1) (gradient (fun v => W (z.1, v)) z.2)
      + I.σ * Laplacian.laplacian (fun v => W (z.1, v)) z.2)
      = (-(Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1))
        + inner ℝ (E z.1) ((-(Ψ z)) • gradient (fun v => W (z.1, v)) z.2))
        + I.σ * (Ψ z * Laplacian.laplacian (fun v => W (z.1, v)) z.2) := by
    intro z
    rw [real_inner_smul_right]
    ring
  have hR : ∀ z : Phase, W z * (inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)
      + inner ℝ (E z.1) (gradient (fun v => Ψ (z.1, v)) z.2)
      + I.σ * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2)
      = (W z * inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)
        + inner ℝ (E z.1) (W z • gradient (fun v => Ψ (z.1, v)) z.2))
        + I.σ * (W z * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2) := by
    intro z
    rw [real_inner_smul_right]
    ring
  -- integrability of the six pieces on the domain
  have hA : Continuous (fun z : Phase => -(Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1))) :=
    (hΨc.mul (continuous_snd.inner (Stops.partial_fst_cont W hW))).neg
  have hIA : IntegrableOn (fun z : Phase => -(Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1)))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_cont I.geom _ hA ρ (fun z hz => by simp [hΨv z hz])
      (fun hG => ⟨ρ, fun z hz => by simp [hΨx hG z hz]⟩)
  have hΨX : Continuous (fun z : Phase => Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1)) :=
    hΨc.mul (continuous_snd.inner (Stops.partial_fst_cont W hW))
  have hIΨX : IntegrableOn (fun z : Phase => Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_cont I.geom _ hΨX ρ (fun z hz => by simp [hΨv z hz])
      (fun hG => ⟨ρ, fun z hz => by simp [hΨx hG z hz]⟩)
  have hA' : Continuous (fun z : Phase => W z * inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)) :=
    hWc.mul (continuous_snd.inner (Stops.partial_fst_cont Ψ hΨC))
  have hIA' : IntegrableOn (fun z : Phase => W z * inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_cont I.geom _ hA' ρ (fun z hz => by simp [grad_fst_zero_v Ψ ρ hΨv z hz])
      (fun hG => ⟨ρ, fun z hz => by simp [grad_fst_zero_x Ψ ρ (hΨx hG) z hz]⟩)
  have hC : Continuous (fun z : Phase => I.σ * (Ψ z * Laplacian.laplacian (fun v => W (z.1, v)) z.2)) :=
    continuous_const.mul (hΨc.mul (Stops.lap_snd_cont W hW))
  have hIC : IntegrableOn (fun z : Phase => I.σ * (Ψ z * Laplacian.laplacian (fun v => W (z.1, v)) z.2))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_cont I.geom _ hC ρ (fun z hz => by simp [hΨv z hz])
      (fun hG => ⟨ρ, fun z hz => by simp [hΨx hG z hz]⟩)
  have hC' : Continuous (fun z : Phase => I.σ * (W z * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2)) :=
    continuous_const.mul (hWc.mul (Stops.lap_snd_cont Ψ hΨC))
  have hIC' : IntegrableOn (fun z : Phase => I.σ * (W z * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_cont I.geom _ hC' ρ (fun z hz => by simp [lap_snd_zero_v Ψ ρ hΨv z hz])
      (fun hG => ⟨ρ, fun z hz => by simp [lap_snd_zero_x Ψ ρ (hΨx hG) z hz]⟩)
  have hgB : Continuous (fun z : Phase => (-(Ψ z)) • gradient (fun v => W (z.1, v)) z.2) :=
    hΨc.neg.smul (Stops.partial_snd_cont W hW)
  have hIB : IntegrableOn (fun z : Phase => inner ℝ (E z.1) ((-(Ψ z)) • gradient (fun v => W (z.1, v)) z.2))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_of_box I.geom _ ρ hρ (integrableOn_box_E E hE ρ _ hgB)
      (fun z hz => by simp [hΨv z hz]) (fun hG z hz => by simp [hΨx hG z hz])
  have hgB' : Continuous (fun z : Phase => W z • gradient (fun v => Ψ (z.1, v)) z.2) :=
    hWc.smul (Stops.partial_snd_cont Ψ hΨC)
  have hIB' : IntegrableOn (fun z : Phase => inner ℝ (E z.1) (W z • gradient (fun v => Ψ (z.1, v)) z.2))
      (I.geom.cell ×ˢ univ) :=
    integrableOn_domain_of_box I.geom _ ρ hρ (integrableOn_box_E E hE ρ _ hgB')
      (fun z hz => by simp [grad_snd_zero_v Ψ ρ hΨv z hz])
      (fun hG z hz => by simp [grad_snd_zero_x Ψ ρ (hΨx hG) z hz])
  -- the x-term, from the position integration by parts
  have hAeq : ∫ z in I.geom.cell ×ˢ univ, -(Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1))
      = ∫ z in I.geom.cell ×ˢ univ, W z * inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1) := by
    have hx0 : ∫ z in I.geom.cell ×ˢ univ,
        inner ℝ z.2 (gradient (fun x => Ψ (x, z.2) * W (x, z.2)) z.1) = 0 :=
      ibp_x I.geom Ψ W hΨ hW hWp
    have hpt : ∀ z : Phase, inner ℝ z.2 (gradient (fun x => Ψ (x, z.2) * W (x, z.2)) z.1)
        = W z * inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)
          + Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1) := fun z =>
      inner_gradient_mul_eq (fun x => Ψ (x, z.2)) (fun x => W (x, z.2))
        ((contDiff_slice_fst Ψ hΨC z.2).differentiable (by simp))
        ((contDiff_slice_fst W hW z.2).differentiable (by simp)) z.1 z.2
    simp only [hpt] at hx0
    rw [integral_add hIA' hIΨX] at hx0
    rw [integral_neg]
    linarith
  -- the field term, by Fubini in `x` and the velocity integration by parts on each fiber
  have hBeq : ∫ z in I.geom.cell ×ˢ univ, inner ℝ (E z.1) ((-(Ψ z)) • gradient (fun v => W (z.1, v)) z.2)
      = ∫ z in I.geom.cell ×ˢ univ, inner ℝ (E z.1) (W z • gradient (fun v => Ψ (z.1, v)) z.2) := by
    rw [fubini_x_outer _ _ hIB, fubini_x_outer _ _ hIB']
    congr 1
    funext x
    exact fiber_ibp_grad (E x) (fun v => Ψ (x, v)) (fun v => W (x, v))
      (contDiff_slice_v Ψ hΨC x) (phase_slice_compact Ψ ρ hΨv x) (contDiff_slice_v W hW x)
  -- the Laplacian term, by Fubini in `x` and the velocity integration by parts on each fiber
  have hCeq : ∫ z in I.geom.cell ×ˢ univ, I.σ * (Ψ z * Laplacian.laplacian (fun v => W (z.1, v)) z.2)
      = ∫ z in I.geom.cell ×ˢ univ, I.σ * (W z * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2) := by
    rw [fubini_x_outer _ _ hIC, fubini_x_outer _ _ hIC']
    congr 1
    funext x
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact ibp_v_lap (fun v => Ψ (x, v)) (fun v => W (x, v))
      (contDiff_slice_v Ψ hΨC x) (phase_slice_compact Ψ ρ hΨv x) (contDiff_slice_v W hW x)
  simp only [hL, hR]
  have hIAB : IntegrableOn (fun z : Phase => -(Ψ z * inner ℝ z.2 (gradient (fun x => W (x, z.2)) z.1))
      + inner ℝ (E z.1) ((-(Ψ z)) • gradient (fun v => W (z.1, v)) z.2)) (I.geom.cell ×ˢ univ) :=
    hIA.add hIB
  have hIA'B' : IntegrableOn (fun z : Phase => W z * inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)
      + inner ℝ (E z.1) (W z • gradient (fun v => Ψ (z.1, v)) z.2)) (I.geom.cell ×ˢ univ) :=
    hIA'.add hIB'
  rw [integral_add hIAB hIC, integral_add hIA hIB, integral_add hIA'B' hIC', integral_add hIA' hIB',
    hAeq, hBeq, hCeq]

end VPFPChaos.Remark3
