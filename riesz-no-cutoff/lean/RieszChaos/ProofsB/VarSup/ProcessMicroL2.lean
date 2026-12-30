module

public import RieszChaos.ProofsB.VarSup.ProcessQSmall

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs

namespace RieszChaos.ProofsB

/-- Below the square-integrability threshold, the symmetrized kernel error
has a uniform squared (L^2) bound with a positive power of the cutoff. -/
theorem varSup_process_micro_l2 {α T β : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hab : α < β) (hb : β < 3 / 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T,
      let μ := vlasovMeasure f s
      let K := fun x y => bKernel (linearisedKernel α f) s x y -
        bKernel (regularisedLinearisedKernel α χ R f) s x y
      MemLp (Function.uncurry K) 2 (μ.prod μ) ∧
        (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) ≤ (C * (2*R)^(β-α))^2 := by
  have hβ : IsRieszExponent β := ⟨hα.one_lt.trans hab, by linarith⟩
  have hβ₂ : IsRieszExponent (2*β) := ⟨by linarith [hβ.one_lt], by linarith⟩
  obtain ⟨D, hD, hdiff⟩ := varSup_force_diff hf hα hβ hab hχ
  obtain ⟨M, hM, hrow⟩ := varSup_aux_row hf hβ₂
  obtain ⟨_, _, hsmall⟩ := varSup_process_q_small hf hα hβ hab hχ hΦ
  let C := Real.sqrt (8*D^2*(1+M))
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro R hR s hs μ K
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs
  let d := (2*R)^(β-α)
  have hd : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hnorm (x : Pos) : ‖rieszKernel β x‖^2 = ‖rieszKernel (2*β) x‖ := by
    by_cases hx : x = 0
    · simp [hx, rieszKernel_zero]
    · rw [norm_rieszKernel _ hx, norm_rieszKernel _ hx, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      norm_num
      ring
  let G (p : Phase × Phase) := 1 + ‖rieszKernel (2*β) (p.1.1-p.2.1)‖
  have hGm : Measurable G :=
    measurable_const.add ((pr_rieszKernel_measurable (2*β)).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).norm
  have hG0 (p : Phase × Phase) : 0 ≤ G p := add_nonneg zero_le_one (norm_nonneg _)
  have hGi (x : Phase) : Integrable (fun y : Phase => G (x,y)) μ := by
    simp only [G, be_K_norm_comm (2*β) x.1]
    exact (integrable_const _).add (hrow s hs x.1).1
  have hGbound (x : Phase) : (∫ y : Phase, G (x,y) ∂μ) ≤ 1+M := by
    simp only [G, be_K_norm_comm (2*β) x.1]
    rw [integral_add (integrable_const _) (hrow s hs x.1).1, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl (hrow s hs x.1).2
  have hGprod : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hGi, ?_⟩
    refine (integrable_const (1+M)).mono'
      hGm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have heq : (fun y : Phase => ‖G (x,y)‖) = fun y => G (x,y) :=
      funext fun y => Real.norm_of_nonneg (hG0 _)
    rw [heq, Real.norm_of_nonneg (integral_nonneg fun _ => hG0 _)]
    exact hGbound x
  have hGmass : (∫ p, G p ∂μ.prod μ) ≤ 1+M := by
    rw [integral_prod _ hGprod]
    exact (integral_mono hGprod.integral_prod_left (integrable_const _) hGbound).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  let Q (x y : Phase) := regularisedLinearisedKernel α χ R f s x y - linearisedKernel α f s x y
  have hQm : Measurable (Function.uncurry Q) := (hsmall R hR s hs).1.meas
  have hKq (x y : Phase) : K x y = -(Q x y + Q y x) := by
    dsimp only [K, Q, bKernel, symmetrisedKernel, transposedKernel]
    ring
  have hKm : Measurable (Function.uncurry K) := by
    have hm := (hQm.add (hQm.comp measurable_swap)).neg
    have he : Function.uncurry K =
        -(Function.uncurry Q + Function.uncurry Q ∘ Prod.swap) :=
      funext fun p => hKq p.1 p.2
    rwa [he]
  have hpoint (p : Phase × Phase) : (K p.1 p.2)^2 ≤ (8*D^2*d^2) * G p := by
    let a := ‖rieszKernel β (p.1.1-p.2.1)‖
    have ha : 0 ≤ a := norm_nonneg _
    have h1 : |Q p.1 p.2| ≤ D*d*(1+a) := by
      dsimp only [Q]
      rw [abs_sub_comm]
      exact hdiff R hR s hs _ _
    have h2 : |Q p.2 p.1| ≤ D*d*(1+a) := by
      dsimp only [Q]
      rw [abs_sub_comm]
      simpa only [be_K_norm_comm β p.2.1 p.1.1] using hdiff R hR s hs p.2 p.1
    have hK : |K p.1 p.2| ≤ (2*D*d)*(1+a) := by
      rw [hKq, abs_neg]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hGa : G p = 1+a^2 := by rw [hnorm]
    calc
      _ = |K p.1 p.2|^2 := (sq_abs _).symm
      _ ≤ ((2*D*d)*(1+a))^2 := pow_le_pow_left₀ (abs_nonneg _) hK _
      _ = (4*D^2*d^2)*(1+a)^2 := by ring
      _ ≤ (4*D^2*d^2)*(2*(1+a^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-1)]) (by positivity)
      _ = _ := by rw [hGa]; ring
  have hKi : Integrable (fun p : Phase × Phase => (K p.1 p.2)^2) (μ.prod μ) := by
    refine (hGprod.const_mul (8*D^2*d^2)).mono'
      (hKm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    change ‖(K p.1 p.2)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint p
  refine ⟨(memLp_two_iff_integrable_sq hKm.aestronglyMeasurable).mpr hKi, ?_⟩
  calc
    _ ≤ ∫ p, (8*D^2*d^2) * G p ∂μ.prod μ :=
      integral_mono hKi (hGprod.const_mul _) hpoint
    _ ≤ (8*D^2*d^2)*(1+M) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hGmass (by positivity)
    _ = (C*d)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 8*D^2*(1+M))]
      ring

end RieszChaos.ProofsB
