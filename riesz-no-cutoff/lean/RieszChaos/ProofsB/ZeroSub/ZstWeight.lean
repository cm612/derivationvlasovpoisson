module

public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.VarSup.ProcessWeight

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The force has a uniformly bounded (7/5) moment under the one-particle
law when the Riesz exponent is at most two. -/
theorem zst_force_power {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (H : ZsbFamily α T f F (rieszField α f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s ∈ profileTimeInterval T, ∀ x : Phase,
      Integrable (fun y => ‖rieszKernel α (position x - position y)‖ ^ (7/5:ℝ))
        (vlasovMeasure (F n) s) ∧
      (∫ y, ‖rieszKernel α (position x - position y)‖ ^ (7/5:ℝ) ∂vlasovMeasure (F n) s) ≤ C := by
  let β := α * (7/5)
  have hβ : IsRieszExponent β := ⟨by dsimp [β]; linarith [hα.one_lt], by dsimp [β]; linarith⟩
  have hp (u : Pos) : ‖rieszKernel α u‖ ^ (7/5:ℝ) = ‖rieszKernel β u‖ := by
    by_cases hu : u = 0
    · subst u
      rw [rieszKernel_zero, rieszKernel_zero, norm_zero, Real.zero_rpow (by norm_num)]
    · rw [norm_rieszKernel α hu, norm_rieszKernel β hu, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      dsimp [β]
      ring
  obtain ⟨c, hc, hdec⟩ := H.decay 8
  let w (x : Pos) := (1 + ‖x‖) ^ (-(4:ℝ))
  have hw (x : Pos) : 0 ≤ w x := Real.rpow_nonneg (by positivity) _
  have hwm : Measurable w := (measurable_const.add measurable_norm).pow_const _
  let J := ∫⁻ u : Pos, ENNReal.ofReal (w u)
  let Q := ∫⁻ u : Pos, ENNReal.ofReal (pr_q β u)
  let M := ENNReal.ofReal c * (Q+J) * J
  have hJ : J < ∞ := pr_weight_lintegral_lt_top pr_ipow4_integrable hw
  have hQ : Q < ∞ := pr_weight_lintegral_lt_top (pr_q_integrable hβ) (pr_q_nonneg β)
  have hM : M < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hQ,hJ⟩)) hJ
  refine ⟨M.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n hn s hs x
  simp_rw [hp]
  let K (y : Pos) := ‖rieszKernel β (position x-y)‖
  have hKm : Measurable K :=
    ((pr_rieszKernel_measurable β).comp (measurable_const.sub measurable_id)).norm
  have hK0 (y : Pos) : 0 ≤ K y := norm_nonneg _
  have hdom (z : Phase) : F n s z ≤ c * (w z.1 * w z.2) := by
    have hfst : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have hsnd : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have h := hdec n hn s hs z
    have hz : 0 < (1 + ‖z‖) ^ (8 : ℕ) := by positivity
    have h₁ : F n s z ≤ c / (1 + ‖z‖) ^ (8 : ℕ) :=
      (le_div_iff₀ hz).2 (by simpa only [mul_comm] using h)
    have hnum : (1 + ‖z.1‖) ^ (4 : ℕ) * (1 + ‖z.2‖) ^ (4 : ℕ) ≤
        (1 + ‖z‖) ^ (8 : ℕ) := by
      rw [show (8 : ℕ) = 4 + 4 by decide, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 4)
        (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity) (by positivity)
    refine h₁.trans ?_
    unfold w
    simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z.1‖),
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z.2‖), Real.rpow_ofNat]
    rw [← mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hc (by positivity) hnum
  have hbound : (∫⁻ z : Phase, ENNReal.ofReal (K z.1) ∂vlasovMeasure (F n) s) ≤ M := by
    have hfm := (H.meas n s hs).ennreal_ofReal
    change (∫⁻ z : Phase, ENNReal.ofReal (K z.1)
      ∂volume.withDensity (fun z => ENNReal.ofReal (F n s z))) ≤ _
    have hKm' : Measurable (fun z : Phase => ENNReal.ofReal (K z.1)) :=
      (hKm.comp measurable_fst).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm hKm']
    calc
      _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (K z.1 * (c * w z.1)) * ENNReal.ofReal (w z.2) := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (F n s z) * ENNReal.ofReal (K z.1) ≤
          ENNReal.ofReal (K z.1 * (c * w z.1)) * ENNReal.ofReal (w z.2)
        rw [mul_comm (ENNReal.ofReal (F n s z)), ← ENNReal.ofReal_mul (hK0 z.1),
          ← ENNReal.ofReal_mul (mul_nonneg (hK0 z.1) (mul_nonneg hc (hw z.1)))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ K z.1 * (c * (w z.1 * w z.2)) := mul_le_mul_of_nonneg_left (hdom z) (hK0 z.1)
          _ = _ := by ring
      _ = (∫⁻ y : Pos, ENNReal.ofReal (K y * (c * w y))) * J := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul ((hKm.mul (measurable_const.mul hwm)).ennreal_ofReal.aemeasurable)
          hwm.ennreal_ofReal.aemeasurable
      _ ≤ M := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le : 0 ≤ J)
        simp_rw [ENNReal.ofReal_mul (hK0 _)]
        exact pr_row_yintegral hβ hc (position x)
  have hKi : Integrable (fun z : Phase => K z.1) (vlasovMeasure (F n) s) :=
    ⟨(hKm.comp measurable_fst).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z : Phase => hK0 z.1)).mpr
        (hbound.trans_lt hM)⟩
  refine ⟨hKi, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hKi
    (Eventually.of_forall fun z : Phase => hK0 z.1)
  rw [← heq] at hbound
  exact (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp hbound

/-- The force norm plus a nonnegative constant is a uniform pair majorant
at all profile times. -/
theorem zst_pair_weight {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (H : ZsbFamily α T f F (rieszField α f)) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ s ∈ profileTimeInterval T,
      VarSupPairWeight (vlasovMeasure (F n) s)
        (fun x y => ‖rieszKernel α (position x - position y)‖ + C) M := by
  obtain ⟨B, hB, hforce⟩ := zst_force_power hα hα2 H
  let R (x y : Phase) := ‖rieszKernel α (position x - position y)‖
  let W (x y : Phase) := R x y + C
  let q : ℝ := (7/5 : ℝ)
  let c := (2 : ℝ) ^ q
  let A := c * (B + C ^ q)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hA : 0 ≤ A := mul_nonneg hc (add_nonneg hB (Real.rpow_nonneg hC q))
  refine ⟨A ^ (5/7 : ℝ), Real.rpow_nonneg hA _, ?_⟩
  intro n hn s hs
  let μ := vlasovMeasure (F n) s
  let _ : IsProbabilityMeasure μ := zer_oneParticle_isProb _ (H.prob n s hs)
  have hnonneg (x y : Phase) : 0 ≤ W x y := add_nonneg (norm_nonneg _) hC
  have hsymm (x y : Phase) : W x y = W y x := by
    dsimp [W,R]
    rw [← neg_sub (position y) (position x), rieszKernel_neg, norm_neg]
  have hm : Measurable (fun p : Phase × Phase => (W p.1 p.2) ^ q) :=
    ((((Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.fst.sub measurable_snd.fst)).norm).add measurable_const).pow_const _
  have hmrow (x : Phase) : Measurable (fun y => (W x y)^q) := Measurable.of_uncurry_left (f := fun x y => (W x y)^q) hm
  have hdom (x y : Phase) : (W x y)^q ≤ c * ((R x y)^q + C^q) := by
    let d := max (R x y) C
    have hF : 0 ≤ R x y := norm_nonneg _
    have hd : 0 ≤ d := hC.trans (le_max_right _ _)
    have hWd : W x y ≤ 2 * d := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hpow : d ^ q ≤ (R x y)^q + C^q := by
      rcases le_total (R x y) C with h | h
      · rw [show d = C from max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hF _)
      · rw [show d = R x y from max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hC _)
    calc
      _ ≤ (2 * d)^q := Real.rpow_le_rpow (hnonneg x y) hWd (by norm_num [q])
      _ = c * d^q := Real.mul_rpow (by norm_num) hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc
  have hrow (x : Phase) : Integrable (fun y => (W x y)^q) μ ∧
      (∫ y, (W x y)^q ∂μ) ≤ A := by
    have h₀ : Integrable (fun y => (R x y)^q) μ := (hforce n hn s hs x).1
    have h₁ : Integrable (fun y => c * ((R x y)^q + C^q)) μ :=
      (h₀.add (integrable_const (C^q))).const_mul c
    have h₂ : Integrable (fun y => (W x y)^q) μ :=
      h₁.mono' (hmrow x).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg x y) q)]
        exact hdom x y)
    refine ⟨h₂, (integral_mono h₂ h₁ (hdom x)).trans ?_⟩
    rw [integral_const_mul, integral_add h₀ (integrable_const (C^q)), integral_const,
      probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hforce n hn s hs x).2 le_rfl) hc
  have hprod : Integrable (fun p : Phase × Phase => (W p.1 p.2)^q) (μ.prod μ) :=
    Proofs.be_prod_of_row hm (fun p => Real.rpow_nonneg (hnonneg p.1 p.2) q) hrow
  refine ⟨hnonneg, fun x => (hrow x).1, ?_, hprod, ?_⟩
  · intro y
    change Integrable (fun x => (W x y)^q) μ
    exact (hrow y).1.congr (ae_of_all _ fun x => congrArg (fun r : ℝ => r ^ q) (hsymm y x))
  · change (∫ p : Phase × Phase, (W p.1 p.2)^q ∂μ.prod μ) ≤ (A ^ (5/7 : ℝ)) ^ q
    rw [← Real.rpow_mul hA, show (5/7 : ℝ) * q = 1 by norm_num [q], Real.rpow_one,
      integral_prod _ hprod]
    calc
      _ ≤ ∫ _ : Phase, A ∂μ :=
        integral_mono (Integrable.integral_prod_left hprod) (integrable_const A) (fun x => (hrow x).2)
      _ = A := by rw [integral_const, probReal_univ, one_smul]


#print axioms zst_force_power
#print axioms zst_pair_weight

end RieszChaos.ProofsB
