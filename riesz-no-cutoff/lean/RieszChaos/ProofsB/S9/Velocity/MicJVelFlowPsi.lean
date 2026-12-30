module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelFlowDet

/-!
# S9 velocity shell: bounds for the coordinate-change map

Derivative, injectivity and determinant bounds for `micJVelPsi`, the
small-set force estimate, and the relative-path evaluation lemmas.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Derivative and determinant bounds for the coordinate-change map
`micJVelPsi`: it is injective, `C¹`, and its Jacobian determinant is
between `1/2` and `8` when `u` is small. -/
lemma micJVel_psi_bounds
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧
      ∀ {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1),
        Lc * u ^ 2 ≤ 1 / 10 →
          Function.Injective (micJVelPsi Φ s u) ∧
          (∀ z : Phase, HasFDerivAt (micJVelPsi Φ s u)
            (fderiv ℝ (micJVelPsi Φ s u) z) z) ∧
          (∀ z : Phase,
            (1 / 2 : ℝ) ≤
                |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ∧
              |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ≤ 8) := by
  obtain ⟨Lv, hLv0, hvel⟩ := micJVel_vel_diff_bound hbase hframe hα
  refine ⟨Lv, hLv0, fun {s u} hs hu0 hu1 hLu => ?_⟩
  have hLu1 : Lv * u ^ 2 ≤ 1 := by linarith
  -- C¹ regularity of the map
  have hindcd : ContDiff ℝ 1 (fun z : Phase => independentPath Φ s u z) :=
    micJVel_indPath_contDiff hframe hs hu0 hu1
  have hvelcd : ContDiff ℝ 1 (fun z : Phase => velocity (independentPath Φ s u z)) := by
    have hcomp := (ContinuousLinearMap.snd ℝ Pos Pos).contDiff.comp hindcd
    simpa [velocity, Function.comp_def] using hcomp
  have hPsicd : ContDiff ℝ 1 (micJVelPsi Φ s u) := by
    have hfst : ContDiff ℝ 1 (fun z : Phase => position z) := by
      have h : ContDiff ℝ 1 (fun p : Phase => p.1) :=
        (ContinuousLinearMap.fst ℝ Pos Pos).contDiff
      simpa [position] using h
    unfold micJVelPsi
    exact hfst.prodMk hvelcd
  have hPsidiff : ∀ z : Phase, HasFDerivAt (micJVelPsi Φ s u)
      (fderiv ℝ (micJVelPsi Φ s u) z) z := fun z =>
    ((hPsicd.differentiable (by simp)) z).hasFDerivAt
  have hinj : Function.Injective (micJVelPsi Φ s u) := by
    intro z₁ z₂ hΨ
    have hΨ' : (position z₁, velocity (independentPath Φ s u z₁)) =
        (position z₂, velocity (independentPath Φ s u z₂)) := by
      simpa [micJVelPsi] using hΨ
    rcases (Prod.mk.injEq (position z₁) (velocity (independentPath Φ s u z₁))
        (position z₂) (velocity (independentPath Φ s u z₂))).mp hΨ' with ⟨hpos, hveq⟩
    have hv := hvel hs hu0 hu1 hLu1 z₁ z₂ hpos
    rw [hveq, sub_self, zero_sub, norm_neg] at hv
    have hzero : ‖velocity z₁ - velocity z₂‖ = 0 := by
      nlinarith [norm_nonneg (velocity z₁ - velocity z₂), hLu]
    have hvelEq : velocity z₁ = velocity z₂ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    exact Prod.ext hpos hvelEq
  -- derivative bounds at a point
  have hderiv : ∀ z : Phase,
      (1 / 2 : ℝ) ≤
          |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ∧
        |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ≤ 8 := by
    intro z
    rcases z with ⟨x, v⟩
    let W : Phase → Pos := fun z => velocity (independentPath Φ s u z)
    have hWcd : ContDiff ℝ 1 W := hvelcd
    have hWdiff : HasFDerivAt W (fderiv ℝ W (x, v)) (x, v) :=
      ((hWcd.differentiable (by simp)) (x, v)).hasFDerivAt
    have hfst_has : HasFDerivAt (fun z : Phase => position z)
        (ContinuousLinearMap.fst ℝ Pos Pos) (x, v) := by
      have h := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt (x := (x, v))
      simpa [position] using h
    have hPsi_has : HasFDerivAt (micJVelPsi Φ s u)
        ((ContinuousLinearMap.fst ℝ Pos Pos).prod (fderiv ℝ W (x, v))) (x, v) := by
      have h := hfst_has.prodMk hWdiff
      unfold micJVelPsi
      simpa [W, Function.comp_def] using h
    have hPsi_fderiv : fderiv ℝ (micJVelPsi Φ s u) (x, v) =
        (ContinuousLinearMap.fst ℝ Pos Pos).prod (fderiv ℝ W (x, v)) :=
      hPsi_has.fderiv
    let Dvel : Phase →L[ℝ] Pos := fderiv ℝ W (x, v)
    let A : Pos →L[ℝ] Pos :=
      Dvel.comp (ContinuousLinearMap.inl ℝ Pos Pos)
    let B : Pos →L[ℝ] Pos :=
      Dvel.comp (ContinuousLinearMap.inr ℝ Pos Pos)
    have hdecomp : Dvel = (A.comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
        (B.comp (ContinuousLinearMap.snd ℝ Pos Pos)) := by
      apply ContinuousLinearMap.ext
      intro p
      rcases p with ⟨px, pv⟩
      have hp : ((px, pv) : Phase) =
          (ContinuousLinearMap.inl ℝ Pos Pos px) +
            (ContinuousLinearMap.inr ℝ Pos Pos pv) := by
        simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [hp, map_add]
      simp [A, B, ContinuousLinearMap.comp_apply]
    have hdet_eq : LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) (x, v) : Phase →ₗ[ℝ] Phase) =
        LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
      calc LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) (x, v) : Phase →ₗ[ℝ] Phase)
          = LinearMap.det
              (((ContinuousLinearMap.fst ℝ Pos Pos).prod Dvel : Phase →L[ℝ] Phase) :
                Phase →ₗ[ℝ] Phase) := by rw [hPsi_fderiv]
        _ = LinearMap.det
              (((ContinuousLinearMap.fst ℝ Pos Pos).prod
                ((A.comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
                 (B.comp (ContinuousLinearMap.snd ℝ Pos Pos))) : Phase →L[ℝ] Phase) :
                Phase →ₗ[ℝ] Phase) := by rw [hdecomp]
        _ = LinearMap.det (B : Pos →ₗ[ℝ] Pos) := det_fst_prod_lin A B
    -- the vertical derivative `v' ↦ W(x,v') - v'`
    let Gv : Pos → Pos := fun w => W (x, w) - w
    let Cnn : NNReal := ⟨Lv * u ^ 2, mul_nonneg hLv0 (sq_nonneg u)⟩
    have hCnn_coe : (Cnn : ℝ) = Lv * u ^ 2 := rfl
    have hGv_lip : LipschitzWith Cnn Gv := by
      refine LipschitzWith.of_dist_le_mul (fun w₁ w₂ => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      have h := hvel hs hu0 hu1 hLu1 (x, w₁) (x, w₂) rfl
      have hEq : Gv w₁ - Gv w₂ =
          velocity (independentPath Φ s u (x, w₁)) -
            velocity (independentPath Φ s u (x, w₂)) - (w₁ - w₂) := by
        simp only [Gv, W]
        abel
      rw [hEq, hCnn_coe]
      simpa [velocity] using h
    have hCnorm : ‖fderiv ℝ Gv v‖ ≤ Lv * u ^ 2 := by
      have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (f := Gv) (x₀ := v) hGv_lip
      have h' : ‖fderiv ℝ Gv v‖ ≤ (Cnn : ℝ) := h
      simpa [hCnn_coe] using h'
    -- identify the vertical derivative with `B - 1`
    have hslice : HasFDerivAt (fun w : Pos => W (x, w)) B v := by
      have h := hWdiff.comp v (hasFDerivAt_prodMk_right x v)
      simpa [B, Dvel, Function.comp_def] using h
    have hGv_has : HasFDerivAt Gv (B - 1) v := by
      have h := hslice.sub (hasFDerivAt_id (𝕜 := ℝ) v)
      have hfun : (fun w : Pos => W (x, w) - w) = ((fun w : Pos => W (x, w)) - id) := by
        funext w; simp
      rw [show Gv = fun w : Pos => W (x, w) - w from rfl, hfun]
      exact h
    have hGv_fderiv : fderiv ℝ Gv v = B - 1 := hGv_has.fderiv
    have hB_eq : B = 1 + fderiv ℝ Gv v := by
      rw [hGv_fderiv]; abel
    have hC_le : ‖fderiv ℝ Gv v‖ ≤ 1 / 10 := by linarith
    have hdet_lower : (1 / 2 : ℝ) ≤ LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
      have h := det_one_add_lower (fderiv ℝ Gv v) hC_le
      have h' : LinearMap.det ((1 + fderiv ℝ Gv v : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) =
          LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
        rw [← hB_eq]
      exact h' ▸ h
    have hdet_abs_lower : (1 / 2 : ℝ) ≤ |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| := by
      rw [abs_of_nonneg (by linarith)]
      exact hdet_lower
    have hB_norm : ‖B‖ ≤ 11 / 10 := by
      have hBsum : B = 1 + fderiv ℝ Gv v := hB_eq
      calc ‖B‖ = ‖(1 : Pos →L[ℝ] Pos) + fderiv ℝ Gv v‖ := by rw [hBsum]
        _ ≤ ‖(1 : Pos →L[ℝ] Pos)‖ + ‖fderiv ℝ Gv v‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 10 := by
              have h1 : ‖(1 : Pos →L[ℝ] Pos)‖ = 1 := by simp
              rw [h1]; linarith
        _ = 11 / 10 := by norm_num
    have hdet_upper : |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| ≤ 8 := by
      have h := abs_det_le_of_opNorm_le B
      have hpow : ‖B‖ ^ 3 ≤ (11 / 10) ^ 3 := by gcongr
      have hpos : 0 ≤ ‖B‖ := norm_nonneg B
      calc |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| ≤ 6 * ‖B‖ ^ 3 := h
        _ ≤ 6 * (11 / 10) ^ 3 := by gcongr
        _ ≤ 8 := by norm_num
    constructor
    · simpa [hdet_eq] using hdet_abs_lower
    · simpa [hdet_eq] using hdet_upper
  exact ⟨hinj, hPsidiff, hderiv⟩


/-- Force estimate over a small spatial set of radius `4c`: for `α ≤ 2-d`
and `E ⊆ ball x₀ (4c)`, the Lebesgue integral of `|K(x-ζ)|` over `E` is at
most `C c^{1+d}`. -/
lemma micJVel_small_set_force_le
    {α d : ℝ} (hα0 : 0 < α) (hα3 : α < 3) (hd0 : 0 ≤ d) (hαβ : α ≤ 2 - d) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ (ζ x₀ : Pos) (E : Set Pos) (c : ℝ), MeasurableSet E → 0 < c → c ≤ 1 / 4 →
        E ⊆ Metric.closedBall x₀ (4 * c) →
        ∫⁻ x in E, ENNReal.ofReal ‖rieszKernel α (x - ζ)‖ ∂(volume : Measure Pos) ≤
          ENNReal.ofReal (Ck * c ^ (1 + d)) := by
  set β : ℝ := 2 - d with hβdef
  have hβ0 : 0 < β := by linarith
  have hβ2 : β ≤ 2 := by linarith
  have h1d : 1 + d = 3 - β := by rw [hβdef]; ring
  set V3 : ℝ := Real.pi * 4 / 3 with hV3def
  have hV30 : 0 ≤ V3 := by positivity
  set K0 : ℝ := 64 * V3 * (4 : ℝ) ^ (-β) with hK0def
  have hK00 : 0 ≤ K0 := by positivity
  set t : ℝ := ((2 : ℝ) ^ β) * (1 / 8) with htdef
  have ht0 : 0 ≤ t := by positivity
  set Ck : ℝ := (1 + 2 * (2 : ℝ) ^ β) * K0 with hCkdef
  have hCk0 : 0 ≤ Ck := by positivity
  refine ⟨Ck, hCk0, fun ζ x₀ E c hEmeas hcpos hc14 hEsub => ?_⟩
  have hRpos : 0 < 4 * c := by positivity
  have hR1 : 4 * c ≤ 1 := by linarith
  -- volume bound for `E`
  have hvolE : (volume : Measure Pos) E ≤ ENNReal.ofReal (64 * V3 * c ^ 3) := by
    calc (volume : Measure Pos) E ≤ volume (Metric.closedBall x₀ (4 * c)) :=
          measure_mono hEsub
      _ = ENNReal.ofReal ((4 * c) ^ 3) * ENNReal.ofReal V3 := by
          rw [EuclideanSpace.volume_closedBall_fin_three]
          rw [← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (64 * V3 * c ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  set R : ℝ := 4 * c with hRdef
  have hR_eq : R = 4 * c := rfl
  set S : ℕ → Set Pos := fun k => {x : Pos | ‖x - ζ‖ ≤ R * (1 / 2) ^ k} with hSdef
  set w : ℕ → ℝ := fun k => (R * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) with hwdef
  set c0 : ℝ := R ^ (-β) with hc0def
  have hw_nn : ∀ k, 0 ≤ w k := fun k => Real.rpow_nonneg (by positivity) _
  have hc0_nn : 0 ≤ c0 := Real.rpow_nonneg hRpos.le _
  have hSmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    have h1 : Measurable (fun x : Pos => ‖x - ζ‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    exact measurableSet_le h1 measurable_const
  -- pointwise dyadic bound
  have hpoint : ∀ x : Pos,
      E.indicator (fun x : Pos => ENNReal.ofReal ‖rieszKernel α (x - ζ)‖) x ≤
        E.indicator (fun _ : Pos => ENNReal.ofReal c0) x +
          ∑' k : ℕ, (E ∩ S k).indicator (fun _ : Pos => ENNReal.ofReal (w k)) x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have key := RieszChaos.ProofsB.shl_shell_pointwise (α := α) (β := β) (R := R)
        hα0 hαβ hβ0 hRpos hR1 (x - ζ)
      refine key.trans (add_le_add le_rfl (le_of_eq (tsum_congr fun k => ?_)))
      by_cases hk : x ∈ S k
      · have hk' : x - ζ ∈ {y : Pos | ‖y‖ ≤ R * (1 / 2) ^ k} := hk
        rw [Set.indicator_of_mem hk',
          Set.indicator_of_mem (show x ∈ E ∩ S k from ⟨hx, hk⟩)]
      · have hk' : x - ζ ∉ {y : Pos | ‖y‖ ≤ R * (1 / 2) ^ k} := hk
        rw [Set.indicator_of_notMem hk',
          Set.indicator_of_notMem (show x ∉ E ∩ S k from fun h' => hk h'.2)]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  -- integrate the pointwise bound
  have hfin : ∫⁻ x in E, ENNReal.ofReal ‖rieszKernel α (x - ζ)‖ ∂(volume : Measure Pos) ≤
      ENNReal.ofReal c0 * (volume : Measure Pos) E +
        ∑' k : ℕ, ENNReal.ofReal (w k) * (volume : Measure Pos) (E ∩ S k) := by
    rw [← lintegral_indicator hEmeas (fun x : Pos => ENNReal.ofReal ‖rieszKernel α (x - ζ)‖)]
    refine (lintegral_mono hpoint).trans (le_of_eq ?_)
    have hmeas_ts : ∀ k : ℕ,
        Measurable ((E ∩ S k).indicator (fun _ : Pos => ENNReal.ofReal (w k))) :=
      fun k => measurable_const.indicator (hEmeas.inter (hSmeas k))
    rw [lintegral_add_left (measurable_const.indicator hEmeas),
      lintegral_indicator_const hEmeas,
      lintegral_tsum (fun k => (hmeas_ts k).aemeasurable)]
    congr 1
    exact tsum_congr (fun k => lintegral_indicator_const (hEmeas.inter (hSmeas k)) _)
  -- measure of each shell
  have hvolS : ∀ k : ℕ, (volume : Measure Pos) (E ∩ S k) ≤
      ENNReal.ofReal (64 * V3 * c ^ 3 * (1 / 8 : ℝ) ^ k) := by
    intro k
    have hsub : E ∩ S k ⊆ Metric.closedBall ζ (R * (1 / 2) ^ k) := by
      intro x hx
      have hx2 : x ∈ S k := hx.2
      have hx2' : ‖x - ζ‖ ≤ R * (1 / 2) ^ k := hx2
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx2'
    calc (volume : Measure Pos) (E ∩ S k)
        ≤ volume (Metric.closedBall ζ (R * (1 / 2) ^ k)) := measure_mono hsub
      _ = ENNReal.ofReal ((R * (1 / 2) ^ k) ^ 3) * ENNReal.ofReal V3 := by
          rw [EuclideanSpace.volume_closedBall_fin_three]
          rw [← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (64 * V3 * c ^ 3 * (1 / 8 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hRc : R = 4 * c := hR_eq
          rw [hRc, mul_pow, show ((1 / 2 : ℝ) ^ k) ^ 3 = (1 / 8 : ℝ) ^ k by
            rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num]
          ring
  -- the geometric ratio `t = 2^β / 8` is at most `1/2`
  have ht_eq : t = (2 : ℝ) ^ (β - 3) := by
    rw [show t = ((2 : ℝ) ^ β) * (1 / 8) from rfl]
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_natCast]]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
  have ht_le : t ≤ 1 / 2 := by
    rw [ht_eq]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : β - 3 ≤ -1)
    simpa [Real.rpow_neg_one] using h
  have ht_lt1 : t < 1 := by linarith
  -- power algebra for each shell term
  have hpow_alg : ∀ k : ℕ, w k * (64 * V3 * c ^ 3 * (1 / 8 : ℝ) ^ k) =
      K0 * (2 : ℝ) ^ β * c ^ (1 + d) * t ^ k := by
    intro k
    have hw_eq : w k = (R * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) := rfl
    rw [hw_eq, RieszChaos.ProofsB.shl_weight_eq hRpos k]
    have hhalf : ((1 / 2 : ℝ) ^ (-β)) = (2 : ℝ) ^ β := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    rw [hhalf]
    have hc_pow : c ^ 3 * c ^ (-β) = c ^ (1 + d) := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_add hcpos]
      congr 1
      rw [hβdef]; ring
    calc (R ^ (-β)) * (((2 : ℝ) ^ β) ^ (k + 1)) *
          (64 * V3 * c ^ 3 * (1 / 8 : ℝ) ^ k)
        = (R ^ (-β)) * (((2 : ℝ) ^ β) ^ k * (2 : ℝ) ^ β) *
            (64 * V3 * c ^ 3 * (1 / 8 : ℝ) ^ k) := by rw [pow_succ]
      _ = ((4 : ℝ) ^ (-β) * c ^ (-β)) * (((2 : ℝ) ^ β) ^ k * (2 : ℝ) ^ β) *
            (64 * V3 * c ^ 3 * (1 / 8 : ℝ) ^ k) := by
            rw [hR_eq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hcpos.le]
      _ = (64 * V3 * (4 : ℝ) ^ (-β)) * (2 : ℝ) ^ β * (c ^ 3 * c ^ (-β)) *
            (((2 : ℝ) ^ β) ^ k * (1 / 8 : ℝ) ^ k) := by ring
      _ = K0 * (2 : ℝ) ^ β * c ^ (1 + d) * t ^ k := by
            rw [hc_pow, ← mul_pow]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (w k) * (volume : Measure Pos) (E ∩ S k) ≤
      ENNReal.ofReal (K0 * (2 : ℝ) ^ β * c ^ (1 + d) * t ^ k) := by
    intro k
    refine (mul_le_mul' (le_rfl : ENNReal.ofReal (w k) ≤ ENNReal.ofReal (w k))
      (hvolS k)).trans ?_
    rw [← ENNReal.ofReal_mul (hw_nn k)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (hpow_alg k))
  -- bound the outer term
  have houter : ENNReal.ofReal c0 * (volume : Measure Pos) E ≤
      ENNReal.ofReal (K0 * c ^ (1 + d)) := by
    refine (mul_le_mul' le_rfl hvolE).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc0_nn]
    congr 1
    have : c0 * (64 * V3 * c ^ 3) =
        (64 * V3 * (4 : ℝ) ^ (-β)) * (c ^ 3 * c ^ (-β)) := by
      rw [show c0 = R ^ (-β) from rfl, hR_eq,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hcpos.le]
      ring
    rw [this]
    have hc_pow : c ^ 3 * c ^ (-β) = c ^ (1 + d) := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_add hcpos]
      congr 1
      rw [hβdef]; ring
    rw [hc_pow]
  -- bound the geometric sum
  set Csum : ℝ := K0 * (2 : ℝ) ^ β * c ^ (1 + d) with hCsumdef
  have hCsum_nn : 0 ≤ Csum := by positivity
  have hsum_bound : (∑' k : ℕ, ENNReal.ofReal (Csum * t ^ k)) ≤
      ENNReal.ofReal (2 * Csum) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg hCsum_nn (pow_nonneg ht0 k))
      ((summable_geometric_of_lt_one ht0 ht_lt1).mul_left Csum)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htsum_eq : (∑' k : ℕ, Csum * t ^ k) = Csum * (1 - t)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 ht_lt1]
    rw [htsum_eq]
    have hinv : (1 - t)⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - t)
      simpa using h
    calc Csum * (1 - t)⁻¹ ≤ Csum * 2 := mul_le_mul_of_nonneg_left hinv hCsum_nn
      _ = 2 * Csum := by ring
  -- assemble
  have hsum_le : (∑' k : ℕ, ENNReal.ofReal (w k) * (volume : Measure Pos) (E ∩ S k)) ≤
      (∑' k : ℕ, ENNReal.ofReal (Csum * t ^ k)) := by
    refine tsum_le_tsum (fun k => ?_)
    have h := hterm k
    simpa [Csum] using h
  calc ∫⁻ x in E, ENNReal.ofReal ‖rieszKernel α (x - ζ)‖ ∂(volume : Measure Pos)
      ≤ ENNReal.ofReal c0 * (volume : Measure Pos) E +
          ∑' k : ℕ, ENNReal.ofReal (w k) * (volume : Measure Pos) (E ∩ S k) := hfin
    _ ≤ ENNReal.ofReal (K0 * c ^ (1 + d)) + ENNReal.ofReal (2 * Csum) :=
        add_le_add houter (hsum_le.trans hsum_bound)
    _ = ENNReal.ofReal (K0 * c ^ (1 + d) + 2 * Csum) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = ENNReal.ofReal (Ck * c ^ (1 + d)) := by
        congr 1
        rw [hCsumdef, hCkdef]
        ring


lemma micJVel_pos_indRel (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) (z z' : Phase) :
    position (independentRel Φ s u z z') =
      position (independentPath Φ s u z) - position (independentPath Φ s u z') := by
  simp [independentRel, independentPath, position]

lemma micJVel_vel_indRel (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) (z z' : Phase) :
    velocity (independentRel Φ s u z z') =
      velocity (independentPath Φ s u z) - velocity (independentPath Φ s u z') := by
  simp [independentRel, independentPath, velocity]

/-- Membership in the image set `micJVelPsi '' {|Y| ≤ b}` in coordinates
`(x', w)`: there is an initial velocity `v'` with final velocity `w`. -/
lemma micJVelB_mem_iff (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) (z : Phase)
    (b : ℝ) (x' w : Pos) :
    (x', w) ∈ micJVelPsi Φ s u ''
        {z' : Phase | ‖position (independentRel Φ s u z z')‖ ≤ b} ↔
      ∃ v' : Pos, velocity (independentPath Φ s u (x', v')) = w ∧
        ‖position (independentRel Φ s u z (x', v'))‖ ≤ b := by
  constructor
  · rintro ⟨z', hz', hz'eq⟩
    have hpair := (Prod.mk.injEq (position z') (velocity (independentPath Φ s u z')) x' w).mp hz'eq
    obtain ⟨hpos, hvel⟩ := hpair
    refine ⟨velocity z', ?_, ?_⟩
    · have hz_eq : (x', velocity z') = z' := by
        rw [← hpos]
        rfl
      rw [hz_eq]
      exact hvel
    · have hz_eq : (x', velocity z') = z' := by
        rw [← hpos]
        rfl
      rw [hz_eq]
      exact hz'
  · rintro ⟨v', hv', hY⟩
    refine ⟨(x', v'), hY, ?_⟩
    simp [micJVelPsi, position, hv']

end RieszChaos
