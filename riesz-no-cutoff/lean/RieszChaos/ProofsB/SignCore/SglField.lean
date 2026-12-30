module

public import RieszChaos.ProofsB.RieszFlowPotential
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounded Lipschitz fields for nonnegative Vlasov profiles -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ContDiff

private theorem sgl_unweight {z : Phase} {a C : ℝ}
    (h : japaneseBracket z ^ (8 : ℕ) * a ≤ C) :
    a ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  rw [show japaneseBracket z ^ (8 : ℕ) = (japaneseBracket z ^ 2) ^ (4 : ℕ) by ring,
    japaneseBracket_sq] at h
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hpos _)]
  simpa only [mul_comm] using h

#print axioms sgl_unweight

/-- Rapid decay of phase derivatives controls both the marginal and its
differences at fixed time. The spatial envelope is integrable. -/
theorem sgl_marginal_bounds {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hg : IsClassicalVlasovOnInterval α T g) (hs : UniformSchwartz T g) :
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
      (∀ t ∈ profileTimeInterval T, ∀ x : Pos,
        ‖spatialDensity g t x‖ ≤ A * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) ∧
      (∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
        ‖spatialDensity g t x - spatialDensity g t y‖ ≤ L * ‖x - y‖) := by
  obtain ⟨C, hC, hvalue⟩ := hs.bound 0 8
  obtain ⟨D, hD, hderiv⟩ := hs.bound 1 8
  let w : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
  let I : ℝ := ∫ v, w v
  have hw : Integrable w := integrable_one_add_norm_sq_rpow_neg (by norm_num)
  have hI : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨C * I, D * I, mul_nonneg hC hI, mul_nonneg hD hI, ?_, ?_⟩
  · intro t ht x
    have he (v : Pos) : ‖g t (x, v)‖ ≤ (C * w x) * w v := by
      have hb := hvalue t ht (x, v)
      rw [norm_iteratedFDeriv_zero] at hb
      exact (sgl_unweight hb).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (one_add_phaseNormSq_rpow_neg_four_le x v) hC)
    change ‖∫ v : Pos, g t (x, v)‖ ≤ C * I * w x
    refine (norm_integral_le_of_norm_le (hw.const_mul (C * w x))
      (Eventually.of_forall he)).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [I]
    ring
  · intro t ht x y
    have hd : Differentiable ℝ (g t) := (hs.contDiff t ht).differentiable (by simp)
    have he (v : Pos) : ‖g t (x, v) - g t (y, v)‖ ≤ (D * ‖x - y‖) * w v := by
      have hslice (a : Pos) := (hd (a, v)).hasFDerivAt.comp a
        (hasFDerivAt_prodMk_left a v)
      have hb (a : Pos) : ‖fderiv ℝ (fun b : Pos => g t (b, v)) a‖ ≤ D * w v := by
        change ‖fderiv ℝ (g t ∘ fun b : Pos => (b, v)) a‖ ≤ D * w v
        rw [(hslice a).fderiv]
        have h := hderiv t ht (a, v)
        rw [norm_iteratedFDeriv_one] at h
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hv : (1 + phaseNormSq ((a, v) : Phase)) ^ (-4 : ℝ) ≤ w v := by
          refine (one_add_phaseNormSq_rpow_neg_four_le a v).trans ?_
          exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_le_one_of_one_le_of_nonpos
              (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))
        calc
          _ ≤ ‖fderiv ℝ (g t) (a, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
          _ ≤ D * w v := by
            rw [mul_one]
            exact (sgl_unweight h).trans (mul_le_mul_of_nonneg_left hv hD)
      have hl := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun a : Pos => g t (a, v)) (s := univ)
        (fun a _ => (hslice a).differentiableAt) (fun a _ => hb a) convex_univ
        (mem_univ y) (mem_univ x)
      exact hl.trans_eq (by ring)
    unfold spatialDensity
    rw [← integral_sub (hg.spatialDensity_integrable t ht x)
      (hg.spatialDensity_integrable t ht y)]
    refine (norm_integral_le_of_norm_le (hw.const_mul (D * ‖x - y‖))
      (Eventually.of_forall he)).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [I]
    ring

#print axioms sgl_marginal_bounds

/-- The Schwartz bounds and the classical integrability assumptions imply
uniform boundedness and Lipschitz continuity of the generating field. -/
theorem sgl_field_boundedLipschitz {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hg : IsClassicalVlasovOnInterval α T g)
    (hs : UniformSchwartz T g) : UniformBoundedLipschitzField α T g := by
  obtain ⟨A, L, hA, hL, hρ, hLip⟩ := sgl_marginal_bounds hg hs
  obtain ⟨B, hB, hfar⟩ := exists_bound_rkFar hα.one_lt
  obtain ⟨K, hK, hfar'⟩ := exists_bound_fderiv_rkFar hα.one_lt
  let W : Pos → ℝ := fun x => A * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  let J : ℝ := ∫ p, ‖rkNear α p‖
  let M : ℝ := ∫ p, W p
  have hW : Integrable W :=
    (integrable_one_add_norm_sq_rpow_neg (by norm_num)).const_mul A
  have hW0 (p : Pos) : 0 ≤ W p := by
    dsimp only [W]
    positivity
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hM : 0 ≤ M := integral_nonneg hW0
  have hnear := integrable_rkNear hα.lt_three
  have hρsup (t : ℝ) (ht : t ∈ profileTimeInterval T) (x : Pos) :
      ‖spatialDensity g t x‖ ≤ A :=
    (hρ t ht x).trans (mul_le_of_le_one_right hA
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
        (by norm_num)))
  have hρmeas (t : ℝ) (ht : t ∈ profileTimeInterval T) :
      StronglyMeasurable (spatialDensity g t) :=
    (hs.contDiff t ht).continuous.stronglyMeasurable.integral_prod_right'
  have hsplit (t : ℝ) (ht : t ∈ profileTimeInterval T) (x : Pos) :
      rieszField α g t x =
        (∫ p : Pos, spatialDensity g t (x - p) • rkNear α p) +
        (∫ p : Pos, spatialDensity g t p • rkFar α (x - p)) := by
    have hN : Integrable (fun p : Pos => spatialDensity g t p • rkNear α (x - p)) := by
      refine ((hnear.comp_sub_left x).norm.const_mul A).mono' ?_ ?_
      · exact (hρmeas t ht).aestronglyMeasurable.smul
          ((measurable_rkNear α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun p => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hρsup t ht p) (norm_nonneg _)
    have hF : Integrable (fun p : Pos => spatialDensity g t p • rkFar α (x - p)) := by
      refine (hW.mul_const B).mono' ?_ ?_
      · exact (hρmeas t ht).aestronglyMeasurable.smul
          ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun p => by
          rw [norm_smul]
          exact mul_le_mul (hρ t ht p) (hfar (x - p)) (norm_nonneg _) (hW0 p)
    have hsub (p : Pos) : x - (x - p) = p := by abel
    have hchange :
        (∫ p : Pos, spatialDensity g t p • rkNear α (x - p)) =
        ∫ p : Pos, spatialDensity g t (x - p) • rkNear α p := by
      simpa [hsub] using integral_sub_left_eq_self
        (fun p : Pos => spatialDensity g t (x - p) • rkNear α p) (volume : Measure Pos) x
    rw [← hchange, ← integral_add hN hF, rieszField]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← smul_add, rkNear_add_rkFar]
  have hshift (x y p : Pos) : (x - p) - (y - p) = x - y := by abel
  have hfarLip (x y : Pos) : ‖rkFar α x - rkFar α y‖ ≤ K * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := rkFar α) (s := univ)
      (fun p _ => (contDiff_rkFar hα.one_lt).differentiable (by norm_num) p)
      (fun p _ => hfar' p) convex_univ (mem_univ y) (mem_univ x)
  refine ⟨⟨A * J + B * M, by positivity, ?_⟩, ⟨L * J + K * M, by positivity, ?_⟩⟩
  · intro t ht z
    rw [hsplit t ht]
    have hN := norm_integral_le_of_norm_le (hnear.norm.const_mul A)
      (f := fun p : Pos => spatialDensity g t (position z - p) • rkNear α p)
      (Eventually.of_forall fun p => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hρsup t ht _) (norm_nonneg _))
    have hF := norm_integral_le_of_norm_le (hW.const_mul B)
      (f := fun p : Pos => spatialDensity g t p • rkFar α (position z - p))
      (Eventually.of_forall fun p => by
        rw [norm_smul, mul_comm B]
        exact mul_le_mul (hρ t ht p) (hfar _) (norm_nonneg _) (hW0 p))
    rw [integral_const_mul] at hN hF
    exact (norm_add_le _ _).trans (add_le_add hN hF)
  · intro t ht z z'
    let x := position z
    let y := position z'
    change ‖rieszField α g t x - rieszField α g t y‖ ≤ _
    let F : Pos → Pos → Pos := fun q p => spatialDensity g t p • rkFar α (q - p)
    let P : Pos → Pos → Pos := fun q p => spatialDensity g t (q - p) • rkNear α p
    have hP (q : Pos) : Integrable (P q) := by
      refine (hnear.norm.const_mul A).mono' ?_ ?_
      · exact ((hρmeas t ht).comp_measurable
          (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
          (measurable_rkNear α).aestronglyMeasurable
      · exact Eventually.of_forall fun p => by
          dsimp only [P]
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hρsup t ht _) (norm_nonneg _)
    have hF (q : Pos) : Integrable (F q) := by
      refine (hW.mul_const B).mono' ?_ ?_
      · exact (hρmeas t ht).aestronglyMeasurable.smul
          ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun p => by
          dsimp only [F]
          rw [norm_smul]
          exact mul_le_mul (hρ t ht p) (hfar _) (norm_nonneg _) (hW0 p)
    have hPdiff : ‖∫ p, P x p - P y p‖ ≤ (L * ‖x - y‖) * J := by
      refine (norm_integral_le_of_norm_le (hnear.norm.const_mul (L * ‖x - y‖))
        (Eventually.of_forall fun p => ?_)).trans_eq (integral_const_mul _ _)
      dsimp only [P]
      rw [← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right (by simpa [hshift] using hLip t ht (x - p) (y - p))
        (norm_nonneg _)
    have hFdiff : ‖∫ p, F x p - F y p‖ ≤ (K * ‖x - y‖) * M := by
      refine (norm_integral_le_of_norm_le (hW.const_mul (K * ‖x - y‖))
        (Eventually.of_forall fun p => ?_)).trans_eq (integral_const_mul _ _)
      dsimp only [F]
      rw [← smul_sub, norm_smul, mul_comm (K * ‖x - y‖)]
      exact mul_le_mul (hρ t ht p) (by simpa [hshift] using hfarLip (x - p) (y - p))
        (norm_nonneg _) (hW0 p)
    rw [hsplit t ht x, hsplit t ht y]
    change ‖((∫ p, P x p) + ∫ p, F x p) - ((∫ p, P y p) + ∫ p, F y p)‖ ≤ _
    rw [add_sub_add_comm, ← integral_sub (hP x) (hP y), ← integral_sub (hF x) (hF y)]
    refine (norm_add_le _ _).trans ((add_le_add hPdiff hFdiff).trans ?_)
    have hpos : ‖x - y‖ ≤ phaseDist z z' := by
      change ‖z.1 - z'.1‖ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2)
      calc
        ‖z.1 - z'.1‖ = Real.sqrt (‖z.1 - z'.1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z.2 - z'.2‖])
    calc
      _ = (L * J + K * M) * ‖x - y‖ := by ring
      _ ≤ (L * J + K * M) * phaseDist z z' := mul_le_mul_of_nonneg_left hpos (by positivity)

#print axioms sgl_field_boundedLipschitz

end RieszChaos.ProofsB
