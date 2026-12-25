module

public import RieszChaos.ProofsB.N2Deriv.N2DerivKernel

/-!
# N2: shifted-flow and raw-kernel derivative bounds

This file proves the two-time flow derivative bounds, the time-linear
Lipschitz bound for the position of a shifted characteristic, and the
velocity-derivative bounds of the raw annular kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Differentiability and derivative bounds of the shifted flow -/

lemma shifted_flow_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r s : ℝ}
    (hr : r ∈ profileTimeInterval T) (hs : s ∈ Set.Icc 0 T) :
    ContDiff ℝ 1 (fun z : Phase => Φ r s z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfun : (fun z : Phase => Φ r s z) = fun z => Φ r 0 (Φ 0 s z) := by
    funext z
    exact (hframe.characteristics.composition r hr 0 h0 s hsp z).symm
  rw [hfun]
  have hfwd : ContDiff ℝ 1 (fun y : Phase => Φ r 0 y) := rk_flow_contDiff hframe hr
  have hbwd : ContDiff ℝ 1 (fun z : Phase => Φ 0 s z) := by
    have hw : ContDiffOn ℝ 1 (fun z : Phase => ((s, z) : ℝ × Phase)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h := hframe.characteristics.contDiffOn_backward.comp hw
      (fun z _ => ⟨hsp, mem_univ _⟩)
    exact contDiffOn_univ.mp h
  exact hfwd.comp hbwd

lemma shifted_flow_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc 0 T,
      ∀ z : Phase, ‖fderiv ℝ (fun y : Phase => Φ r s y) z‖ ≤ M := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := rk_flow_fderiv_bound hbase hframe
  obtain ⟨M₂, hM₂0, hM₂⟩ := bf_back_dist_le hbase hframe
  have hM₂f : ∀ s ∈ Set.Icc 0 T, ∀ z : Phase,
      ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ ≤ M₂ := by
    intro s hs z
    have hLip : LipschitzWith M₂.toNNReal (fun y : Phase => Φ 0 s y) := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [Real.coe_toNNReal _ hM₂0]
      exact hM₂ s hs x y
    have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
    calc ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ ≤ (M₂.toNNReal : ℝ) := h
      _ = M₂ := Real.coe_toNNReal _ hM₂0
  refine ⟨M₁ * M₂, mul_nonneg hM₁0 hM₂0, fun r hr s hs z => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfun : (fun y : Phase => Φ r s y) = (fun y : Phase => Φ r 0 y) ∘
      (fun y : Phase => Φ 0 s y) := by
    funext y
    exact (hframe.characteristics.composition r hr 0 h0 s hsp y).symm
  have hfwdd : DifferentiableAt ℝ (fun y : Phase => Φ r 0 y) (Φ 0 s z) :=
    (rk_flow_contDiff hframe hr).differentiable (by norm_num) _
  have hbwd : ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) := by
    have hw : ContDiffOn ℝ 1 (fun y : Phase => ((s, y) : ℝ × Phase)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h := hframe.characteristics.contDiffOn_backward.comp hw
      (fun y _ => ⟨hsp, mem_univ _⟩)
    exact contDiffOn_univ.mp h
  have hbwdd : DifferentiableAt ℝ (fun y : Phase => Φ 0 s y) z :=
    hbwd.differentiable (by norm_num) z
  have hfder : fderiv ℝ (fun y : Phase => Φ r s y) z =
      (fderiv ℝ (fun y : Phase => Φ r 0 y) (Φ 0 s z)).comp
        (fderiv ℝ (fun y : Phase => Φ 0 s y) z) := by
    rw [hfun]
    exact fderiv_comp z hfwdd hbwdd
  rw [hfder]
  calc ‖(fderiv ℝ (fun y : Phase => Φ r 0 y) (Φ 0 s z)).comp
        (fderiv ℝ (fun y : Phase => Φ 0 s y) z)‖
      ≤ ‖fderiv ℝ (fun y : Phase => Φ r 0 y) (Φ 0 s z)‖ *
          ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M₁ * M₂ := by
        exact mul_le_mul (hM₁ r hr _) (hM₂f s hs z) (norm_nonneg _) hM₁0

/-! ## Lipschitz constants of the shifted velocity slices -/

lemma position_slice_lipschitz_shifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ LT : ℝ, 0 ≤ LT ∧ ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x v₁ v₂ : Pos), s + u ∈ profileTimeInterval T → LT * u ^ 2 ≤ 1 →
        ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
          2 * u * ‖v₁ - v₂‖ := by
  obtain ⟨LT, hLT0, hTaylor⟩ := trajectory_position_taylor hbase hframe
  refine ⟨LT, hLT0, fun s hs u hu x v₁ v₂ hmem hsmall => ?_⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hurts : |(s + u) - s| = u := by
    rw [add_sub_cancel_left, abs_of_nonneg hu.1]
  have h := hTaylor s hsp (s + u) hmem (by simpa [hurts] using hsmall) x v₁ v₂
  have huabs : |u| = u := abs_of_nonneg hu.1
  have h' : ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂)) -
      u • (v₁ - v₂)‖ ≤ (LT / 2) * u ^ 3 * ‖v₁ - v₂‖ := by
    simpa [hurts, huabs] using h
  have htri : ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
      u * ‖v₁ - v₂‖ + (LT / 2) * u ^ 3 * ‖v₁ - v₂‖ := by
    calc ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖
        = ‖(position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂)) -
            u • (v₁ - v₂)) + u • (v₁ - v₂)‖ := by congr 1; abel
      _ ≤ ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂)) -
            u • (v₁ - v₂)‖ + ‖u • (v₁ - v₂)‖ := norm_add_le _ _
      _ ≤ (LT / 2) * u ^ 3 * ‖v₁ - v₂‖ + u * ‖v₁ - v₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
          exact add_le_add_left h' _
      _ = u * ‖v₁ - v₂‖ + (LT / 2) * u ^ 3 * ‖v₁ - v₂‖ := by ring
  have hsmall' : (LT / 2) * u ^ 3 ≤ u / 2 := by
    have hpow : u ^ 3 = u * u ^ 2 := by ring
    have h1 : LT * u ^ 2 ≤ 1 := hsmall
    have h2 : (LT / 2) * u ^ 3 = (LT * u ^ 2) * u / 2 := by ring
    have h3 : 0 ≤ u := hu.1
    rw [h2]
    nlinarith
  calc ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖
      ≤ u * ‖v₁ - v₂‖ + (LT / 2) * u ^ 3 * ‖v₁ - v₂‖ := htri
    _ = (u + (LT / 2) * u ^ 3) * ‖v₁ - v₂‖ := by ring
    _ ≤ (u + u / 2) * ‖v₁ - v₂‖ := by
        gcongr
    _ ≤ 2 * u * ‖v₁ - v₂‖ := by
        have huv : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
        nlinarith [hu.1]

lemma velocity_slice_lipschitz_shifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc 0 T,
      ∀ (x v₁ v₂ : Pos),
        ‖velocity (Φ r s (x, v₁)) - velocity (Φ r s (x, v₂))‖ ≤ M * ‖v₁ - v₂‖ := by
  obtain ⟨M, hM0, hM⟩ := shifted_flow_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun r hr s hs x v₁ v₂ => ?_⟩
  have hcont : ContDiff ℝ 1 (fun z : Phase => Φ r s z) := shifted_flow_contDiff hframe hr hs
  have hdiff : ∀ v : Pos, DifferentiableAt ℝ (fun v : Pos => velocity (Φ r s (x, v))) v := by
    intro v
    have h1 : DifferentiableAt ℝ (fun v : Pos => ((x, v) : Phase)) v := by
      exact (differentiableAt_const x).prodMk differentiableAt_id
    have h2 : DifferentiableAt ℝ (fun z : Phase => velocity z) (Φ r s (x, v)) := by
      change DifferentiableAt ℝ (fun z : Phase => z.2) (Φ r s (x, v))
      exact differentiableAt_snd
    have h3 : DifferentiableAt ℝ (fun z : Phase => Φ r s z) (x, v) :=
      hcont.differentiable (by norm_num) (x, v)
    exact h2.comp v (h3.comp v h1)
  have hbnd : ∀ v ∈ (univ : Set Pos),
      ‖fderiv ℝ (fun v : Pos => velocity (Φ r s (x, v))) v‖ ≤ M := by
    intro v _
    have h1 : HasFDerivAt (fun v : Pos => ((x, v) : Phase))
        ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) v :=
      (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
    have h2 : HasFDerivAt (fun z : Phase => Φ r s z)
        (fderiv ℝ (fun z : Phase => Φ r s z) (x, v)) (x, v) :=
      (hcont.differentiable (by norm_num) (x, v)).hasFDerivAt
    have h3 := h2.comp v h1
    have h4 : HasFDerivAt (fun v : Pos => velocity (Φ r s (x, v)))
        (((ContinuousLinearMap.snd ℝ Pos Pos).comp
          (fderiv ℝ (fun z : Phase => Φ r s z) (x, v))).comp
          ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp v h3
    rw [h4.fderiv]
    calc ‖((ContinuousLinearMap.snd ℝ Pos Pos).comp
          (fderiv ℝ (fun z : Phase => Φ r s z) (x, v))).comp
          ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))‖
        ≤ ‖(ContinuousLinearMap.snd ℝ Pos Pos).comp
            (fderiv ℝ (fun z : Phase => Φ r s z) (x, v))‖ *
            ‖(0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fun z : Phase => Φ r s z) (x, v)‖ * 1 := by
          have hs1 : ‖(ContinuousLinearMap.snd ℝ Pos Pos).comp
              (fderiv ℝ (fun z : Phase => Φ r s z) (x, v))‖ ≤
              ‖fderiv ℝ (fun z : Phase => Φ r s z) (x, v)‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (by nlinarith [ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := Pos) (F := Pos),
                norm_nonneg (fderiv ℝ (fun z : Phase => Φ r s z) (x, v))])
          have hp : ‖(0 : Pos →L[ℝ] Pos).prod
              (ContinuousLinearMap.id ℝ Pos)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
            simp
          exact mul_le_mul hs1 hp (norm_nonneg _) (norm_nonneg _)
      _ ≤ M := by simpa using hM r hr s hs (x, v)
  have hmv := (convex_univ (𝕜 := ℝ) : Convex ℝ (univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
    (s := univ) (f := fun v : Pos => velocity (Φ r s (x, v)))
    (fun v _ => hdiff v) (fun v hv => hbnd v hv) (mem_univ v₁) (mem_univ v₂)
  simpa [Real.norm_eq_abs, norm_sub_rev] using hmv

/-! ## Lipschitz bounds of cutoff and kernel on small balls -/

lemma cut_norm_lipschitz {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ C)
    {s : ℝ} (hs : 0 < s) (Y₁ Y₂ : Pos) :
    |χ (‖Y₁‖ / s) - χ (‖Y₂‖ / s)| ≤ (C / s) * ‖Y₁ - Y₂‖ := by
  have h := smoothCutoff_abs_sub_le_of_bound hχ hC0 hC (‖Y₂‖ / s) (‖Y₁‖ / s)
    (div_nonneg (norm_nonneg _) hs.le) (div_nonneg (norm_nonneg _) hs.le)
  have h1 : |‖Y₁‖ / s - ‖Y₂‖ / s| ≤ ‖Y₁ - Y₂‖ / s := by
    rw [← sub_div, abs_div, abs_of_pos hs]
    gcongr
    exact abs_norm_sub_norm_le Y₁ Y₂
  calc |χ (‖Y₁‖ / s) - χ (‖Y₂‖ / s)|
      ≤ C * |‖Y₁‖ / s - ‖Y₂‖ / s| := h
    _ ≤ (C / s) * ‖Y₁ - Y₂‖ := by
        calc C * |‖Y₁‖ / s - ‖Y₂‖ / s| ≤ C * (‖Y₁ - Y₂‖ / s) :=
              mul_le_mul_of_nonneg_left h1 hC0
          _ = (C / s) * ‖Y₁ - Y₂‖ := by ring

lemma rieszKernel_ball_bound {α d : ℝ} (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d)
    {Y : Pos} (hYc : 0 < ‖Y‖) (hY1 : ‖Y‖ ≤ 1 / 2) :
    ∀ Y' ∈ Metric.ball Y (‖Y‖ / 4),
      ‖rieszKernel α Y'‖ ≤ 2 * ‖Y‖ ^ (-(2 - d)) ∧
      ‖rieszKernel α Y' - rieszKernel α Y‖ ≤
        4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ := by
  intro Y' hY'
  have hd : ‖Y' - Y‖ < ‖Y‖ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hY'
  have habs := abs_le.mp (abs_norm_sub_norm_le Y' Y)
  have hlow : ‖Y‖ * (3 / 4) ≤ ‖Y'‖ := by nlinarith [habs.1, hd]
  have hup : ‖Y'‖ ≤ 1 := by
    have hle : ‖Y'‖ ≤ ‖Y‖ + ‖Y' - Y‖ := by
      calc ‖Y'‖ = ‖(Y' - Y) + Y‖ := by rw [sub_add_cancel]
        _ ≤ ‖Y' - Y‖ + ‖Y‖ := norm_add_le _ _
        _ = ‖Y‖ + ‖Y' - Y‖ := by ring
    nlinarith
  have hY'pos : 0 < ‖Y'‖ := lt_of_lt_of_le (by positivity) hlow
  have hY'ne : Y' ≠ 0 := norm_pos_iff.mp hY'pos
  constructor
  · have h1 : ‖rieszKernel α Y'‖ = ‖Y'‖ ^ (-α) := by
      rw [norm_rieszKernel α hY'ne]
    rw [h1]
    have habase : ‖Y‖ * (3 / 4) ≤ ‖Y'‖ := hlow
    have h2 : ‖Y'‖ ^ (-α) ≤ (‖Y‖ * (3 / 4)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) habase (by linarith)
    have h3 : (‖Y‖ * (3 / 4)) ^ (-α) ≤ 2 * ‖Y‖ ^ (-(2 - d)) := by
      have hmul : (‖Y‖ * (3 / 4)) ^ (-α) = ‖Y‖ ^ (-α) * (3 / 4 : ℝ) ^ (-α) :=
        Real.mul_rpow hYc.le (by norm_num)
      have h34 : (3 / 4 : ℝ) ^ (-α) ≤ 2 := by
        have hle : (3 / 4 : ℝ) ^ (-α) ≤ (3 / 4 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have hval : (3 / 4 : ℝ) ^ (-(2 : ℝ)) = 16 / 9 := by norm_num
        rw [hval] at hle
        linarith
      have hYpow : ‖Y‖ ^ (-α) ≤ ‖Y‖ ^ (-(2 - d)) :=
        Real.rpow_le_rpow_of_exponent_ge hYc (le_trans hY1 (by norm_num)) (by linarith)
      have hYpow0 : 0 ≤ ‖Y‖ ^ (-(2 - d)) := Real.rpow_nonneg hYc.le _
      calc (‖Y‖ * (3 / 4)) ^ (-α)
          = ‖Y‖ ^ (-α) * (3 / 4 : ℝ) ^ (-α) := hmul
        _ ≤ ‖Y‖ ^ (-(2 - d)) * 2 := by
            exact mul_le_mul hYpow h34 (Real.rpow_nonneg (by positivity) _) hYpow0
        _ = 2 * ‖Y‖ ^ (-(2 - d)) := by ring
    exact h2.trans h3
  · -- Lipschitz bound via the mean value theorem on the ball
    have hdiff : ∀ x ∈ Metric.ball Y (‖Y‖ / 4), DifferentiableAt ℝ (rieszKernel α) x := by
      intro x hx
      have hxT : ‖Y‖ * (3 / 4) ≤ ‖x‖ := by
        have hdist : ‖x - Y‖ < ‖Y‖ / 4 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        have habs' := abs_le.mp (abs_norm_sub_norm_le x Y)
        nlinarith [habs'.1, hdist]
      have hxne : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hxT
        nlinarith [hYc]
      exact (hasFDerivAt_rieszKernel hxne).differentiableAt
    have hbnd : ∀ x ∈ Metric.ball Y (‖Y‖ / 4),
        ‖fderiv ℝ (rieszKernel α) x‖ ≤ 4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) := by
      intro x hx
      have hxT : ‖Y‖ * (3 / 4) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
        have hdist : ‖x - Y‖ < ‖Y‖ / 4 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        have habs' := abs_le.mp (abs_norm_sub_norm_le x Y)
        constructor
        · nlinarith [habs'.1, hdist]
        · have hle : ‖x‖ ≤ ‖x - Y‖ + ‖Y‖ := by
            calc ‖x‖ = ‖(x - Y) + Y‖ := by rw [sub_add_cancel]
              _ ≤ ‖x - Y‖ + ‖Y‖ := norm_add_le _ _
          nlinarith [hdist]
      have hxne : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hxT
        nlinarith [hYc]
      have hb := norm_fderiv_rieszKernel_le_of_pos hα hxne
      have hpow : ‖x‖ ^ (-(1 + α)) ≤ 4 * ‖Y‖ ^ (-(3 - d)) := by
        have h1 : ‖x‖ ^ (-(1 + α)) ≤ (‖Y‖ * (3 / 4)) ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hxT.1 (by linarith)
        have h2 : (‖Y‖ * (3 / 4)) ^ (-(1 + α)) =
            ‖Y‖ ^ (-(1 + α)) * (3 / 4 : ℝ) ^ (-(1 + α)) :=
          Real.mul_rpow hYc.le (by norm_num)
        have h34 : (3 / 4 : ℝ) ^ (-(1 + α)) ≤ 4 := by
          have hexp : 1 + α ≤ 3 := by linarith [hd0, hdα]
          have hle : (3 / 4 : ℝ) ^ (-(1 + α)) ≤ (3 / 4 : ℝ) ^ (-(3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          have hval : (3 / 4 : ℝ) ^ (-(3 : ℝ)) = 64 / 27 := by norm_num
          rw [hval] at hle
          linarith
        have hYpow : ‖Y‖ ^ (-(1 + α)) ≤ ‖Y‖ ^ (-(3 - d)) :=
          Real.rpow_le_rpow_of_exponent_ge hYc (le_trans hY1 (by norm_num)) (by linarith)
        have h0 : 0 ≤ ‖Y‖ ^ (-(3 - d)) := Real.rpow_nonneg hYc.le _
        have hpos : 0 ≤ ‖Y‖ ^ (-(1 + α)) := Real.rpow_nonneg hYc.le _
        calc ‖x‖ ^ (-(1 + α))
            ≤ ‖Y‖ ^ (-(1 + α)) * (3 / 4 : ℝ) ^ (-(1 + α)) := by rwa [h2] at h1
          _ ≤ ‖Y‖ ^ (-(3 - d)) * 4 := by
              exact mul_le_mul hYpow h34 (Real.rpow_nonneg (by positivity) _) h0
          _ = 4 * ‖Y‖ ^ (-(3 - d)) := by ring
      calc ‖fderiv ℝ (rieszKernel α) x‖
          ≤ (2 + α) * ‖x‖ ^ (-(1 + α)) := hb
        _ ≤ (2 + α) * (4 * ‖Y‖ ^ (-(3 - d))) := by
            exact mul_le_mul_of_nonneg_left hpow (by linarith)
        _ = 4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) := by ring
    have hmv := (convex_ball Y (‖Y‖ / 4)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbnd (Metric.mem_ball_self (by positivity)) hY'
    calc ‖rieszKernel α Y' - rieszKernel α Y‖
        ≤ (4 * (2 + α) * ‖Y‖ ^ (-(3 - d))) * ‖Y' - Y‖ := by
          simpa [Real.norm_eq_abs, norm_sub_rev] using hmv
      _ = 4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ := by ring

lemma rawKernelFun_eq_zero_of_twoB'_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) {Y W : Pos}
    (hY : 2 * B ≤ ‖Y‖) : rawKernelFun α χ B c nu (Y, W) = 0 := by
  unfold rawKernelFun
  rw [cutFactor_eq_zero_of_twoB_le hχ hB hc hcB hY]
  simp

lemma rawKernelFun_differentiableAt {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (Y W : Pos) :
    DifferentiableAt ℝ (rawKernelFun α χ B c nu) (Y, W) := by
  by_cases hYc : ‖Y‖ < c
  · have hev : rawKernelFun α χ B c nu =ᶠ[𝓝 (Y, W)] fun _ => (0 : Pos) := by
      have hball : Metric.ball (Y, W) (c - ‖Y‖) ∈ 𝓝 (Y, W) :=
        Metric.ball_mem_nhds _ (by linarith)
      filter_upwards [hball] with p hp
      have hdist : ‖p - (Y, W)‖ < c - ‖Y‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hYp : ‖p.1 - Y‖ ≤ ‖p - (Y, W)‖ := by
        simpa using norm_fst_le (p - (Y, W))
      have hlt : ‖p.1‖ < c := by
        have := norm_sub_norm_le p.1 Y
        linarith
      exact rawKernelFun_eq_zero_of_norm_lt hχ hB hc hcB hlt
    exact (differentiableAt_const (0 : Pos)).congr_of_eventuallyEq hev
  · by_cases hY2B : 2 * B < ‖Y‖
    · have hev : rawKernelFun α χ B c nu =ᶠ[𝓝 (Y, W)] fun _ => (0 : Pos) := by
        have hball : Metric.ball (Y, W) (‖Y‖ - 2 * B) ∈ 𝓝 (Y, W) :=
          Metric.ball_mem_nhds _ (by linarith)
        filter_upwards [hball] with p hp
        have hdist : ‖p - (Y, W)‖ < ‖Y‖ - 2 * B := by
          simpa [Metric.mem_ball, dist_eq_norm] using hp
        have hYp : ‖p.1 - Y‖ ≤ ‖p - (Y, W)‖ := by
          simpa using norm_fst_le (p - (Y, W))
        have habs := abs_le.mp (abs_norm_sub_norm_le p.1 Y)
        have hgt : 2 * B < ‖p.1‖ := by linarith [habs.1]
        exact rawKernelFun_eq_zero_of_twoB'_le hχ hB hc hnu hcB hgt.le
      exact (differentiableAt_const (0 : Pos)).congr_of_eventuallyEq hev
    · have hYpos : Y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hYc
        linarith
      have hs : DifferentiableAt ℝ (fun Y : Pos => χ (‖Y‖ / B) - χ (‖Y‖ / c)) Y :=
        (smoothCutoff_differentiableAt_cut_norm hχ hB Y).sub
          (smoothCutoff_differentiableAt_cut_norm hχ hc Y)
      have hv : DifferentiableAt ℝ (fun W : Pos => 1 - χ (‖W‖ / nu)) W :=
        (differentiableAt_const (1 : ℝ)).sub (smoothCutoff_differentiableAt_cut_norm hχ hnu W)
      have hK : DifferentiableAt ℝ (rieszKernel α) Y :=
        (hasFDerivAt_rieszKernel hYpos).differentiableAt
      have h1 : DifferentiableAt ℝ (fun p : Pos × Pos =>
          (χ (‖p.1‖ / B) - χ (‖p.1‖ / c)) * (1 - χ (‖p.2‖ / nu))) (Y, W) :=
        (hs.comp (Y, W) (ContinuousLinearMap.fst ℝ Pos Pos).differentiableAt).mul
          (hv.comp (Y, W) (ContinuousLinearMap.snd ℝ Pos Pos).differentiableAt)
      have h2 : DifferentiableAt ℝ (fun p : Pos × Pos => rieszKernel α p.1) (Y, W) := by
        simpa [Function.comp_def] using
          hK.comp (Y, W) (ContinuousLinearMap.fst ℝ Pos Pos).differentiableAt
      have hfun : rawKernelFun α χ B c nu = fun p : Pos × Pos =>
          ((χ (‖p.1‖ / B) - χ (‖p.1‖ / c)) * (1 - χ (‖p.2‖ / nu))) • rieszKernel α p.1 := by
        funext p; rfl
      rw [hfun]
      exact h1.smul h2

end RieszChaos.N2
