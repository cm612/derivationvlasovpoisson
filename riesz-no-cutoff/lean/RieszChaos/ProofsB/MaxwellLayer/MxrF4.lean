module

public import RieszChaos.ProofsB.MaxwellLayer.MxrF3

/-! # Joint continuity of the Riesz field of a family and the jet bound

The convolution of a family of densities with the Riesz kernel has derivatives that are jointly
continuous in time and position, by dominated convergence on unit balls. Composition with the
position projection then gives `MxrField`, with the decay weight `s^j` kept in the bound. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- On a unit ball the decay weight at a nearby point is at most 81 times the weight at the centre. -/
theorem mxr_hfac {x x0 z : Pos} (hx : x ∈ Metric.ball x0 1) :
    (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) ≤ 81 * (1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ)) := by
  have hx1 : ‖x - x0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hx1' : ‖x0 - x‖ < 1 := by rwa [norm_sub_rev]
  have hdist : ‖x0 - z‖ ≤ ‖x - z‖ + 1 := by
    calc ‖x0 - z‖ = ‖(x0 - x) + (x - z)‖ := by congr 1; abel
      _ ≤ ‖x0 - x‖ + ‖x - z‖ := norm_add_le _ _
      _ ≤ ‖x - z‖ + 1 := by linarith
  set a := ‖x - z‖
  set b := ‖x0 - z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hle : 1 + b ^ 2 ≤ 3 * (1 + a ^ 2) := by nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have hposB : 0 < 1 + b ^ 2 := by positivity
  have hposA : 0 < 1 + a ^ 2 := by positivity
  have h1 : (3 * (1 + a ^ 2)) ^ (-(4 : ℝ)) ≤ (1 + b ^ 2) ^ (-(4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hposB hle (by norm_num)
  have h2 : (3 * (1 + a ^ 2)) ^ (-(4 : ℝ)) = 3 ^ (-(4 : ℝ)) * (1 + a ^ 2) ^ (-(4 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hposA.le]
  have h3 : (3 : ℝ) ^ (-(4 : ℝ)) = (1 / 81 : ℝ) := by
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [h2, h3] at h1
  have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 81 by norm_num)
  calc (1 + a ^ 2) ^ (-(4 : ℝ))
      = 81 * ((1 / 81 : ℝ) * (1 + a ^ 2) ^ (-(4 : ℝ))) := by field_simp
    _ ≤ 81 * (1 + b ^ 2) ^ (-(4 : ℝ)) := this

/-- The norm of a multilinear map precomposed with the position projection is at most its norm. -/
theorem mxr_norm_comp_fst_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => Pos) F) :
    ‖f.compContinuousLinearMap (fun _ : Fin n => ContinuousLinearMap.fst ℝ Pos Pos)‖ ≤ ‖f‖ := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin n, ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos)
  calc ‖f‖ * ∏ _ : Fin n, ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖
      ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖f‖ := mul_one _

/-- The pointwise domination of the Riesz convolution integrand on a unit ball. -/
theorem mxr_fam_ball_bound {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j) (m : ℕ) (x0 : Pos)
    (p : ℝ × Pos) (hp : p ∈ profileTimeInterval T ×ˢ Metric.ball x0 1) (z : Pos) :
    ‖(iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)).smulRight (rieszKernel 2 z)‖ ≤
      (Ci m * (T + 1) ^ j * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * 81)) *
        ((1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel 2 z‖) := by
  have hIv0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
    integral_nonneg fun v => by positivity
  have hTb : (0 : ℝ) ≤ (T + 1) ^ j := pow_nonneg (by linarith) j
  have hs : p.1 ∈ profileTimeInterval T := hp.1
  have hx : p.2 ∈ Metric.ball x0 1 := hp.2
  have hsT : p.1 ^ j ≤ (T + 1) ^ j := pow_le_pow_left₀ hs.1 (by linarith [hs.2]) j
  have hD := mxr_fam_density_decay hg hCi0 hCi hs m (p.2 - z)
  have hfac := mxr_hfac (z := z) hx
  rw [ContinuousMultilinearMap.norm_smulRight]
  have h1 : Ci m * p.1 ^ j ≤ Ci m * (T + 1) ^ j :=
    mul_le_mul_of_nonneg_left hsT (hCi0 m)
  have h2 : (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖p.2 - z‖ ^ 2) ^ (-(4 : ℝ)) ≤
      (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * (81 * (1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ))) :=
    mul_le_mul_of_nonneg_left hfac hIv0
  have h3 : (Ci m * p.1 ^ j * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))) *
      (1 + ‖p.2 - z‖ ^ 2) ^ (-(4 : ℝ)) ≤
      (Ci m * (T + 1) ^ j) * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
        (81 * (1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ)))) := by
    have hA : Ci m * p.1 ^ j * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
        (1 + ‖p.2 - z‖ ^ 2) ^ (-(4 : ℝ)) =
        (Ci m * p.1 ^ j) * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
        (1 + ‖p.2 - z‖ ^ 2) ^ (-(4 : ℝ))) := by ring
    rw [hA]
    exact mul_le_mul h1 h2 (mul_nonneg hIv0 (by positivity)) (mul_nonneg (hCi0 m) hTb)
  calc ‖iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)‖ * ‖rieszKernel 2 z‖
      ≤ (Ci m * p.1 ^ j * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
          (1 + ‖p.2 - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel 2 z‖ :=
        mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ ≤ ((Ci m * (T + 1) ^ j) * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
          (81 * (1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ))))) * ‖rieszKernel 2 z‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (Ci m * (T + 1) ^ j * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * 81)) *
        ((1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel 2 z‖) := by ring

/-- Measurability in the velocity-like variable of the Riesz convolution integrand. -/
theorem mxr_fam_ball_meas {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j) (m : ℕ) (x0 : Pos)
    (p : ℝ × Pos) (hp : p ∈ profileTimeInterval T ×ˢ Metric.ball x0 1) :
    AEStronglyMeasurable (fun z : Pos =>
      (iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)).smulRight (rieszKernel 2 z))
      (volume : Measure Pos) := by
  have hρ := mxr_fam_density_contDiff hg hCi0 hCi hp.1
  have hcont : Continuous (fun z : Pos => iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)) :=
    (hρ.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).comp
      (continuous_const.sub continuous_id)
  have hprod : AEStronglyMeasurable (fun z : Pos =>
      (iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z), rieszKernel 2 z))
      (volume : Measure Pos) :=
    hcont.aestronglyMeasurable.prodMk (measurable_rieszKernel 2).aestronglyMeasurable
  let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Pos) Pos
  have h := L.continuous₂.comp_aestronglyMeasurable hprod
  simpa [L, Function.uncurry, ContinuousMultilinearMap.smulRightL_apply] using h

/-- The Riesz convolution of a family, on a unit ball, is jointly continuous in time and position. -/
theorem mxr_fam_field_ball_cont {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hg : MxrDecay T j g)
    {Ci : ℕ → ℝ} (hCi0 : ∀ i, 0 ≤ Ci i)
    (hCi : ∀ i : ℕ, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i (g s) z‖ ≤ Ci i * s ^ j) (m : ℕ) (x0 : Pos) :
    ContinuousOn (fun p : ℝ × Pos => ∫ z : Pos,
        (iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)).smulRight (rieszKernel 2 z))
      (profileTimeInterval T ×ˢ Metric.ball x0 1) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hcontz : ∀ z : Pos, ContinuousOn (fun p : ℝ × Pos =>
      (iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)).smulRight (rieszKernel 2 z))
      (profileTimeInterval T ×ˢ Metric.ball x0 1) := by
    intro z
    have hmap : ContinuousOn (fun p : ℝ × Pos => ((p.1, p.2 - z) : ℝ × Pos))
        (profileTimeInterval T ×ˢ Metric.ball x0 1) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
    have hD : ContinuousOn (fun p : ℝ × Pos => iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z))
        (profileTimeInterval T ×ˢ Metric.ball x0 1) :=
      (mxr_fam_density_cont hg hCi0 hCi m).comp hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
    have h := (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Pos) Pos).continuous₂.comp_continuousOn
      (hD.prodMk (continuousOn_const (c := rieszKernel 2 z)))
    exact h
  have hint : Integrable (fun z : Pos =>
      (Ci m * (T + 1) ^ j * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * 81)) *
        ((1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel 2 z‖)) (volume : Measure Pos) :=
    (integrable_kernel_decay hα x0).const_mul _
  exact continuousOn_of_dominated (μ := (volume : Measure Pos)) (X := ℝ × Pos) (α := Pos)
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) Pos)
    (s := profileTimeInterval T ×ˢ Metric.ball x0 1)
    (F := fun (p : ℝ × Pos) (z : Pos) =>
      (iteratedFDeriv ℝ m (spatialDensity g p.1) (p.2 - z)).smulRight (rieszKernel 2 z))
    (bound := fun z : Pos => (Ci m * (T + 1) ^ j * ((∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * 81)) *
        ((1 + ‖x0 - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel 2 z‖))
    (fun p hp => mxr_fam_ball_meas hT hg hCi0 hCi m x0 p hp)
    (fun p hp => Filter.Eventually.of_forall fun z =>
      mxr_fam_ball_bound hT hg hCi0 hCi m x0 p hp z)
    hint
    (Filter.Eventually.of_forall fun z => hcontz z)

end RieszChaos.ProofsB.Mxw
