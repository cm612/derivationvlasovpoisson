module

public import VPFPChaos.Tracking.A4.KernelIntegral
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A4 support: local derivative bound for the scalar kernel `J_a`

The global bound `‖D K_a(x)‖ ≤ C (a+|x|)⁻³` implies that each scalar component
`J_a(y,z) = (K_a(y-z))_k` has derivative in `z` bounded by `C (a+|y-z|)⁻³`.
Using the mean value theorem on balls we obtain the local Lipschitz form needed for
the sharp `L¹(w)` gradient estimate: for every `δ > 0` and every `z`, nearby `z'`
satisfy `|J_a(y,z') - J_a(y,z)| ≤ C ( (a+|y-z|)⁻³ + δ ) |z'-z|`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Derivative in the second position variable of a component `J_a`. -/
lemma trkA4_Ja_fderiv_norm_le {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y z : Pos) (k : Fin 3),
      ‖fderiv ℝ (fun z : Pos => trkA4_Ja φ a y z k) z‖ ≤
        C * (a + ‖y - z‖) ^ (-(3 : ℝ)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := trkA4_convK_fderiv_global_bound hφ
  refine ⟨Cg, hCg0, fun a ha y z k => ?_⟩
  have hdiff : DifferentiableAt ℝ (fun z : Pos => trkA4_Ja φ a y z k) z := by
    have hK : DifferentiableAt ℝ (trkA4_convK φ a) (y - z) :=
      trkA4_convK_differentiableAt hφ ha (y - z)
    have hsub : HasFDerivAt (fun z : Pos => y - z) (-ContinuousLinearMap.id ℝ Pos) z := by
      have h := (hasFDerivAt_const (x := z) (y : Pos)).sub (hasFDerivAt_id (𝕜 := ℝ) z)
      have hfun : ((fun _ : Pos => y) - id) = fun z : Pos => y - z := by
        funext z; simp
      have hder : (0 - ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos) =
          -ContinuousLinearMap.id ℝ Pos := by simp
      simpa [hfun, hder] using h
    have hcomp := hK.hasFDerivAt.comp z hsub
    let pr : Pos →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 => ℝ) k
    have hpr : HasFDerivAt pr pr (trkA4_convK φ a (y - z)) :=
      (ContinuousLinearMap.hasFDerivAt pr)
    have hfun : (fun z : Pos => trkA4_Ja φ a y z k) =
        fun z => pr (trkA4_convK φ a (y - z)) := by
      funext z
      change (trkA4_convK φ a (y - z)) k = pr (trkA4_convK φ a (y - z))
      simp [pr, PiLp.proj_apply]
    rw [hfun]
    exact (hpr.comp z hcomp).differentiableAt
  -- identify the derivative as `(proj k) ∘ D K_a (y-z) ∘ (-id)`
  let pr : Pos →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 => ℝ) k
  have hKdiff : DifferentiableAt ℝ (trkA4_convK φ a) (y - z) :=
    trkA4_convK_differentiableAt hφ ha (y - z)
  have hsub : HasFDerivAt (fun z : Pos => y - z) (-ContinuousLinearMap.id ℝ Pos) z := by
    have h := (hasFDerivAt_const (x := z) (y : Pos)).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hfun : ((fun _ : Pos => y) - id) = fun z : Pos => y - z := by
      funext z; simp
    have hder : (0 - ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos) =
        -ContinuousLinearMap.id ℝ Pos := by simp
    simpa [hfun, hder] using h
  have hKcomp := hKdiff.hasFDerivAt.comp z hsub
  have hpr : HasFDerivAt pr pr (trkA4_convK φ a (y - z)) :=
    (ContinuousLinearMap.hasFDerivAt pr)
  have hfun : (fun z : Pos => trkA4_Ja φ a y z k) =
      fun z => pr (trkA4_convK φ a (y - z)) := by
    funext z
    change (trkA4_convK φ a (y - z)) k = pr (trkA4_convK φ a (y - z))
    simp [pr, PiLp.proj_apply]
  have hfderiv : fderiv ℝ (fun z : Pos => trkA4_Ja φ a y z k) z =
      pr.comp ((fderiv ℝ (trkA4_convK φ a) (y - z)).comp
        (-ContinuousLinearMap.id ℝ Pos)) := by
    have h := (hpr.comp z hKcomp).fderiv
    simpa [hfun, Function.comp_def, hKdiff.hasFDerivAt.fderiv, hsub.fderiv] using h
  rw [hfderiv]
  have hpow_nn : 0 ≤ (a + ‖y - z‖) ^ (-(3 : ℝ)) :=
    Real.rpow_nonneg (by linarith [norm_nonneg (y - z)]) _
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hCg0 hpow_nn) (fun v => ?_)
  have hcomp_apply : (pr.comp ((fderiv ℝ (trkA4_convK φ a) (y - z)).comp
      (-ContinuousLinearMap.id ℝ Pos))) v =
      (fderiv ℝ (trkA4_convK φ a) (y - z) (-v)) k := by
    simp [pr, PiLp.proj_apply]
  rw [hcomp_apply]
  calc ‖(fderiv ℝ (trkA4_convK φ a) (y - z) (-v)) k‖
      ≤ ‖fderiv ℝ (trkA4_convK φ a) (y - z) (-v)‖ :=
        PiLp.norm_apply_le _ k
    _ ≤ ‖fderiv ℝ (trkA4_convK φ a) (y - z)‖ * ‖-v‖ :=
        (fderiv ℝ (trkA4_convK φ a) (y - z)).le_opNorm (-v)
    _ = ‖fderiv ℝ (trkA4_convK φ a) (y - z)‖ * ‖v‖ := by rw [norm_neg]
    _ ≤ (Cg * (a + ‖y - z‖) ^ (-(3 : ℝ))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hCg a ha (y - z)) (norm_nonneg v)
    _ = Cg * (a + ‖y - z‖) ^ (-(3 : ℝ)) * ‖v‖ := by ring

/-- Local Lipschitz form of `J_a` in its second variable near any point `z`. -/
lemma trkA4_Ja_local_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (k : Fin 3) (z : Pos),
      ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ z' : Pos, ‖z' - z‖ < ρ →
        |trkA4_Ja φ a y z' k - trkA4_Ja φ a y z k| ≤
          C * ((a + ‖y - z‖) ^ (-(3 : ℝ)) + δ) * ‖z' - z‖ := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_fderiv_norm_le hφ
  refine ⟨C, hC0, fun a ha y k z δ hδ => ?_⟩
  -- continuity of `u ↦ (a + |y-u|)⁻³` at `z`
  have hcont : Continuous (fun u : Pos => (a + ‖y - u‖) ^ (-(3 : ℝ))) := by
    have hnorm : Continuous (fun u : Pos => a + ‖y - u‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    exact hnorm.rpow_const (fun u => Or.inl (ne_of_gt (by
      have := norm_nonneg (y - u); linarith)))
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
  refine ⟨ρ, hρpos, fun z' hz' => ?_⟩
  have hball_mem : z' ∈ ball z ρ := by
    simpa [mem_ball, dist_eq_norm] using hz'
  have hz_mem : z ∈ ball z ρ := mem_ball_self hρpos
  have hbound : ∀ u ∈ ball z ρ,
      ‖fderiv ℝ (fun u : Pos => trkA4_Ja φ a y u k) u‖ ≤
        C * ((a + ‖y - z‖) ^ (-(3 : ℝ)) + δ) := by
    intro u hu
    have hdist : dist u z < ρ := by simpa [mem_ball] using hu
    have hval := hρ (x := u) hdist
    rw [Real.dist_eq] at hval
    have hle : (a + ‖y - u‖) ^ (-(3 : ℝ)) ≤
        (a + ‖y - z‖) ^ (-(3 : ℝ)) + δ := by
      have := (abs_lt.mp hval).2
      linarith
    have h1 := hC a ha y u k
    have hnn : 0 ≤ (a + ‖y - u‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - u)]) _
    exact h1.trans (mul_le_mul_of_nonneg_left hle hC0)
  have hdiff_on : ∀ u ∈ ball z ρ,
      DifferentiableAt ℝ (fun u : Pos => trkA4_Ja φ a y u k) u := by
    intro u _
    have hKu : DifferentiableAt ℝ (trkA4_convK φ a) (y - u) :=
      trkA4_convK_differentiableAt hφ ha (y - u)
    have hsub : HasFDerivAt (fun u : Pos => y - u) (-ContinuousLinearMap.id ℝ Pos) u := by
      have h := (hasFDerivAt_const (x := u) (y : Pos)).sub (hasFDerivAt_id (𝕜 := ℝ) u)
      have hfun : ((fun _ : Pos => y) - id) = fun u : Pos => y - u := by
        funext u; simp
      have hder : (0 - ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos) =
          -ContinuousLinearMap.id ℝ Pos := by simp
      simpa [hfun, hder] using h
    let pr : Pos →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 => ℝ) k
    have hpr : HasFDerivAt pr pr (trkA4_convK φ a (y - u)) :=
      (ContinuousLinearMap.hasFDerivAt pr)
    have hfun : (fun u : Pos => trkA4_Ja φ a y u k) =
        fun u => pr (trkA4_convK φ a (y - u)) := by
      funext u
      change (trkA4_convK φ a (y - u)) k = pr (trkA4_convK φ a (y - u))
      simp [pr, PiLp.proj_apply]
    rw [hfun]
    exact (hpr.comp u (hKu.hasFDerivAt.comp u hsub)).differentiableAt
  have hmean := (convex_ball z ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := fun u : Pos => trkA4_Ja φ a y u k)
    (fun u hu => hdiff_on u hu) hbound hz_mem hball_mem
  rw [Real.norm_eq_abs] at hmean
  exact hmean

/-- Lipschitz bound for `r ↦ (a + r)⁻³` on `r ≥ 0`, with constant `3 a⁻⁴`. -/
lemma trkA4_rpow_neg_three_lipschitz (a : ℝ) (ha : 0 < a) :
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      |(a + r) ^ (-(3 : ℝ)) - (a + s) ^ (-(3 : ℝ))| ≤
        3 * a ^ (-(4 : ℝ)) * |r - s| := by
  let f : ℝ → ℝ := fun t => (a + t) ^ (-(3 : ℝ))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ 3 * a ^ (-(4 : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hpos : 0 < a + t := by linarith [ha, ht0]
    have hlin : HasDerivAt (fun t : ℝ => a + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add a
    have hpow : HasDerivAt (fun x : ℝ => x ^ (-(3 : ℝ)))
        ((-(3 : ℝ)) * (a + t) ^ ((-(3 : ℝ)) - 1)) (a + t) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := hpow.comp t hlin
    have hf : HasDerivAt f (3 * (a + t) ^ (-(4 : ℝ)) * (-1)) t := by
      convert hcomp using 1
      · funext x; rfl
      · ring_nf
    refine ⟨hf.differentiableAt, ?_⟩
    have h4 : (a + t) ^ (-(4 : ℝ)) ≤ a ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith [ht0]) (by norm_num)
    have h4pos : 0 ≤ (a + t) ^ (-(4 : ℝ)) := Real.rpow_nonneg hpos.le _
    rw [hf.deriv, Real.norm_eq_abs]
    have habs : |3 * (a + t) ^ (-(4 : ℝ)) * (-1)| = 3 * (a + t) ^ (-(4 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h4pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      ring
    rw [habs]
    exact mul_le_mul_of_nonneg_left h4 (by norm_num)
  intro r s hr hs
  have hMVT := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2)
    (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr hs)
  simpa [f, Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using hMVT

/-- Uniform-in-`z` local Lipschitz bound for `J_a` in its second variable. -/
lemma trkA4_Ja_uniform_local_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (k : Fin 3),
      ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ z z' : Pos, ‖z' - z‖ < ρ →
        |trkA4_Ja φ a y z' k - trkA4_Ja φ a y z k| ≤
          C * ((a + ‖y - z‖) ^ (-(3 : ℝ)) + δ) * ‖z' - z‖ := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_fderiv_norm_le hφ
  have hlipg := trkA4_rpow_neg_three_lipschitz
  refine ⟨C, hC0, fun a ha y k δ hδ => ?_⟩
  let L : ℝ := 3 * a ^ (-(4 : ℝ))
  have hL0 : 0 ≤ L := by
    dsimp [L]
    positivity
  set ρ : ℝ := δ / (L + 1) with hρdef
  have hρpos : 0 < ρ := by
    rw [hρdef]
    positivity
  refine ⟨ρ, hρpos, fun z z' hz' => ?_⟩
  have hball_mem : z' ∈ ball z ρ := by
    simpa [mem_ball, dist_eq_norm] using hz'
  have hz_mem : z ∈ ball z ρ := mem_ball_self hρpos
  have hbound : ∀ u ∈ ball z ρ,
      ‖fderiv ℝ (fun u : Pos => trkA4_Ja φ a y u k) u‖ ≤
        C * ((a + ‖y - z‖) ^ (-(3 : ℝ)) + δ) := by
    intro u hu
    have hdist : dist u z < ρ := by simpa [mem_ball] using hu
    rw [dist_eq_norm] at hdist
    have hr : 0 ≤ ‖y - u‖ := norm_nonneg _
    have hs : 0 ≤ ‖y - z‖ := norm_nonneg _
    have hnorm_le : |‖y - u‖ - ‖y - z‖| ≤ ‖u - z‖ := by
      have h1 : |‖y - u‖ - ‖y - z‖| ≤ ‖(y - u) - (y - z)‖ :=
        abs_norm_sub_norm_le (y - u) (y - z)
      have heq : (y - u) - (y - z) = z - u := by abel
      rw [heq, norm_sub_rev] at h1
      simpa [norm_sub_rev] using h1
    have hdiff_g : |(a + ‖y - u‖) ^ (-(3 : ℝ)) -
        (a + ‖y - z‖) ^ (-(3 : ℝ))| ≤ L * |‖y - u‖ - ‖y - z‖| :=
      hlipg a ha ‖y - u‖ ‖y - z‖ hr hs
    have hstep : L * |‖y - u‖ - ‖y - z‖| ≤ L * ρ :=
      mul_le_mul_of_nonneg_left (hnorm_le.trans hdist.le) hL0
    have hval_lt : |(a + ‖y - u‖) ^ (-(3 : ℝ)) -
        (a + ‖y - z‖) ^ (-(3 : ℝ))| < δ := by
      have hLρ : L * ρ < δ := by
        have hden : 0 < L + 1 := by linarith
        rw [hρdef]
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
      exact hdiff_g.trans_lt (hstep.trans_lt hLρ)
    have hle : (a + ‖y - u‖) ^ (-(3 : ℝ)) ≤
        (a + ‖y - z‖) ^ (-(3 : ℝ)) + δ := by
      have := (abs_lt.mp hval_lt).2
      linarith
    have h1 := hC a ha y u k
    have hnn : 0 ≤ (a + ‖y - u‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - u)]) _
    exact h1.trans (mul_le_mul_of_nonneg_left hle hC0)
  have hdiff_on : ∀ u ∈ ball z ρ,
      DifferentiableAt ℝ (fun u : Pos => trkA4_Ja φ a y u k) u := by
    intro u _
    have hKu : DifferentiableAt ℝ (trkA4_convK φ a) (y - u) :=
      trkA4_convK_differentiableAt hφ ha (y - u)
    have hsub : HasFDerivAt (fun u : Pos => y - u) (-ContinuousLinearMap.id ℝ Pos) u := by
      have h := (hasFDerivAt_const (x := u) (y : Pos)).sub (hasFDerivAt_id (𝕜 := ℝ) u)
      have hfun : ((fun _ : Pos => y) - id) = fun u : Pos => y - u := by
        funext u; simp
      have hder : (0 - ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos) =
          -ContinuousLinearMap.id ℝ Pos := by simp
      simpa [hfun, hder] using h
    let pr : Pos →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 => ℝ) k
    have hpr : HasFDerivAt pr pr (trkA4_convK φ a (y - u)) :=
      (ContinuousLinearMap.hasFDerivAt pr)
    have hfun : (fun u : Pos => trkA4_Ja φ a y u k) =
        fun u => pr (trkA4_convK φ a (y - u)) := by
      funext u
      change (trkA4_convK φ a (y - u)) k = pr (trkA4_convK φ a (y - u))
      simp [pr, PiLp.proj_apply]
    rw [hfun]
    exact (hpr.comp u (hKu.hasFDerivAt.comp u hsub)).differentiableAt
  have hmean := (convex_ball z ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := fun u : Pos => trkA4_Ja φ a y u k)
    (fun u hu => hdiff_on u hu) hbound hz_mem hball_mem
  rw [Real.norm_eq_abs] at hmean
  exact hmean

end VPFPChaos.Tracking.A4
