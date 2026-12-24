module
public import ThermalChaos.Infra.OneSided.Proxy
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-- OH1. Cauchy-Schwarz on the restricted event in `ℝ≥0∞` (Hölder with `p = q = 2`). -/
theorem oh_cauchy_schwarz {β : Type*} [MeasurableSpace β] (P : Measure β) (C : Set β) (f g : β → ℝ) (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(P.restrict C)) ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C)) * ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P := by
  have hFm : Measurable (fun x => ENNReal.ofReal (Real.exp (f x - g x / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hf.sub (hg.div_const 2)))
  have hGm : Measurable (fun x => ENNReal.ofReal (Real.exp (g x / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hg.div_const 2))
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (f x))
      = ENNReal.ofReal (Real.exp (f x - g x / 2)) * ENNReal.ofReal (Real.exp (g x / 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hsq1 : ∀ x, (ENNReal.ofReal (Real.exp (f x - g x / 2))) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (2 * f x - g x)) := by
    intro x
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hsq2 : ∀ x, (ENNReal.ofReal (Real.exp (g x / 2))) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (g x)) := by
    intro x
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hsqrt : ∀ x : ENNReal, (x ^ ((1 : ℝ) / 2)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict C) Real.HolderConjugate.two_two
    (f := fun x => ENNReal.ofReal (Real.exp (f x - g x / 2)))
    (g := fun x => ENNReal.ofReal (Real.exp (g x / 2)))
    hFm.aemeasurable hGm.aemeasurable
  have hI : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(P.restrict C)
      ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C)) ^ ((1 : ℝ) / 2)
        * (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(P.restrict C)) ^ ((1 : ℝ) / 2) := by
    have e1 : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(P.restrict C)
        = ∫⁻ x, (fun x => ENNReal.ofReal (Real.exp (f x - g x / 2)) * ENNReal.ofReal (Real.exp (g x / 2))) x
            ∂(P.restrict C) :=
      lintegral_congr (fun x => hpt x)
    have e2 : ∫⁻ x, ENNReal.ofReal (Real.exp (f x - g x / 2)) ^ (2 : ℝ) ∂(P.restrict C)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C) :=
      lintegral_congr (fun x => hsq1 x)
    have e3 : ∫⁻ x, ENNReal.ofReal (Real.exp (g x / 2)) ^ (2 : ℝ) ∂(P.restrict C)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(P.restrict C) :=
      lintegral_congr (fun x => hsq2 x)
    rw [e1]
    refine le_trans hHol ?_
    rw [e2, e3]
  have hgC : ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(P.restrict C) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  calc (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(P.restrict C)) ^ 2
      ≤ ((∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C)) ^ ((1 : ℝ) / 2)
        * (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(P.restrict C)) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ zero_le hI 2
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C))
        * (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(P.restrict C)) := by
        rw [mul_pow, hsqrt, hsqrt]
    _ ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C)) * ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P :=
        by gcongr

/-- OH helper: `Bkernel` is measurable on the product space. -/
theorem oh_bkernel_measurable {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) :
    Measurable (fun X : Fin n → α => Bkernel ν h N X) := by
  have hcent : Measurable (fun p : α × α => centered ν h p.1 p.2) := by
    have e : (fun p : α × α => centered ν h p.1 p.2)
        = fun p => (Function.uncurry h p - rowMean ν h p.1 - rowMean ν h p.2) + ∫ z, rowMean ν h z ∂ν := by
      funext p
      unfold centered
      rfl
    rw [e]
    exact (((hh.measurable.sub ((oa_rowMean_meas ν h hh.measurable).comp measurable_fst)).sub
      ((oa_rowMean_meas ν h hh.measurable).comp measurable_snd))).add measurable_const
  unfold Bkernel
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  have hpair : Measurable (fun X : Fin n → α => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hcent.comp hpair

/-- OH2 (with the Herbst bound `selfBounding_exponential` supplied as the hypothesis `hSB`). -/
theorem oh_exp_remainder_of
    (hSB : ∀ {β : Type u} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] (n : ℕ)
      (F : (Fin n → β) → ℝ), Measurable F → ∀ (M c A : ℝ), 0 ≤ c → 0 < A → c * A ≤ 1 / 2 →
      (∀ X, 0 ≤ F X ∧ F X ≤ M) → (∀ X, replacementProxy μ F X ≤ c * F X) →
      Real.log (∫ X, Real.exp (A * F X) ∂(Measure.pi fun _ : Fin n => μ))
        ≤ 2 * A * (∫ X, F X ∂(Measure.pi fun _ : Fin n => μ)))
    {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (A : ℝ) (hA : 0 < A) (hl : |lam| * b ≤ 1)
    (hsmall : 480 * |lam| * b * A ≤ 1 / 2) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (A * remainder ν h N lam X)) ∂(Measure.pi fun _ : Fin n => ν) ≤
      ENNReal.ofReal (Real.exp (64 * A * lam ^ 2 * v)) := by
  obtain ⟨hRm, hRb⟩ := od_remainder_bounds ν h b v hh N n hN hn lam
  obtain ⟨_, hRe⟩ := od_expectation ν h b v hh N n hN hn lam
  have hb0 := hh.b_nonneg
  have hc : 0 ≤ 480 * |lam| * b := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg lam)) hb0
  have hprox := fun X => oe_remainder_proxy_explicit ν h b v hh N n hN hn lam hl X
  have hlog := hSB ν n (remainder ν h N lam) hRm (8 * (n : ℝ) * |lam| * b) (480 * |lam| * b) A hc hA hsmall
    (fun X => hRb X) hprox
  have hint : Integrable (fun X => Real.exp (A * remainder ν h N lam X)) (Measure.pi fun _ : Fin n => ν) := by
    refine Integrable.mono' (integrable_const (Real.exp (A * (8 * (n : ℝ) * |lam| * b))))
      (Real.measurable_exp.comp (hRm.const_mul A)).aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have := hRb X
    nlinarith [hRb X]
  have hI1 : 1 ≤ ∫ X, Real.exp (A * remainder ν h N lam X) ∂(Measure.pi fun _ : Fin n => ν) := by
    have : ∫ X, (1 : ℝ) ∂(Measure.pi fun _ : Fin n => ν) ≤
        ∫ X, Real.exp (A * remainder ν h N lam X) ∂(Measure.pi fun _ : Fin n => ν) := by
      refine integral_mono (integrable_const _) hint (fun X => ?_)
      apply Real.one_le_exp
      have := (hRb X).1
      exact mul_nonneg hA.le (hRb X).1
    simpa using this
  have hpos : 0 < ∫ X, Real.exp (A * remainder ν h N lam X) ∂(Measure.pi fun _ : Fin n => ν) := by linarith
  have hle : ∫ X, Real.exp (A * remainder ν h N lam X) ∂(Measure.pi fun _ : Fin n => ν)
      ≤ Real.exp (64 * A * lam ^ 2 * v) := by
    rw [← Real.log_le_iff_le_exp hpos]
    have h2 : 2 * A * (∫ X, remainder ν h N lam X ∂(Measure.pi fun _ : Fin n => ν))
        ≤ 2 * A * (32 * lam ^ 2 * v) := mul_le_mul_of_nonneg_left hRe (by positivity)
    have h3 : 2 * A * (32 * lam ^ 2 * v) = 64 * A * lam ^ 2 * v := by ring
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun X => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hle

/-- OH3. Constants for `one_sided_exponential`: `A = 4 e^Λ`, `c = min (1/4) (1/(2·480·A))`, `C = 32 A`. -/
theorem oh_assembly_constants (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 4 * c ≤ 1 ∧
      ∀ b lam : ℝ, 0 ≤ b → |lam| * b ≤ c → 480 * |lam| * b * (4 * Real.exp Λ) ≤ 1 / 2 ∧ |lam| * b ≤ 1 ∧
        (4 * Real.exp Λ) * 64 / 2 = C := by
  have hA : 0 < 4 * Real.exp Λ := by positivity
  refine ⟨min (1 / 4) (1 / (2 * 480 * (4 * Real.exp Λ))), 32 * (4 * Real.exp Λ), ?_, by positivity, ?_, ?_⟩
  · apply lt_min (by norm_num)
    positivity
  · have := min_le_left (1 / 4 : ℝ) (1 / (2 * 480 * (4 * Real.exp Λ)))
    linarith
  · intro b lam hb hlc
    have hm1 := min_le_left (1 / 4 : ℝ) (1 / (2 * 480 * (4 * Real.exp Λ)))
    have hm2 := min_le_right (1 / 4 : ℝ) (1 / (2 * 480 * (4 * Real.exp Λ)))
    have hlb : |lam| * b ≤ 1 := by linarith
    refine ⟨?_, hlb, by ring⟩
    have hlb' : |lam| * b * (2 * 480 * (4 * Real.exp Λ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hlc.trans hm2) (by positivity : (0:ℝ) ≤ 2 * 480 * (4 * Real.exp Λ))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith [hlb']

/-- OH helper: square root step in `ℝ≥0∞` against a finite bound. -/
theorem oh_ennreal_sq_le (I Y : ENNReal) (hY : Y ≠ ⊤) (h : I ^ 2 ≤ Y ^ 2) : I ≤ Y := by
  have hI : I ≠ ⊤ := by
    intro hI
    rw [hI] at h
    have h1 : (⊤ : ENNReal) ^ 2 = ⊤ := by simp
    rw [h1] at h
    exact ENNReal.pow_ne_top hY (top_le_iff.mp h)
  have hr := ENNReal.toReal_mono (ENNReal.pow_ne_top hY) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at hr
  have hle : I.toReal ≤ Y.toReal := (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg two_ne_zero).mp hr
  calc I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
    _ ≤ ENNReal.ofReal Y.toReal := ENNReal.ofReal_le_ofReal hle
    _ = Y := ENNReal.ofReal_toReal hY

/-- OH (`one_sided_exponential`, with the Herbst bound supplied as the hypothesis `hSB`). -/
theorem one_sided_exponential_of
    (hSB : ∀ {β : Type u} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] (n : ℕ)
      (F : (Fin n → β) → ℝ), Measurable F → ∀ (M c A : ℝ), 0 ≤ c → 0 < A → c * A ≤ 1 / 2 →
      (∀ X, 0 ≤ F X ∧ F X ≤ M) → (∀ X, replacementProxy μ F X ≤ c * F X) →
      Real.log (∫ X, Real.exp (A * F X) ∂(Measure.pi fun _ : Fin n => μ))
        ≤ 2 * A * (∫ X, F X ∂(Measure.pi fun _ : Fin n => μ)))
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 4*c ≤ 1 ∧
      ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      (h : α → α → ℝ) (b v : ℝ), KernelData ν h b v →
      ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ c →
      (∫⁻ X in restrictedEvent ν h N lam Λ n,
        ENNReal.ofReal (Real.exp (lam*Bkernel ν h N X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤
          ENNReal.ofReal (Real.exp (C*lam^2*v)) := by
  obtain ⟨c, C, hc, hC, h4c, hconst⟩ := oh_assembly_constants Λ hΛ
  refine ⟨c, C, hc, hC, h4c, ?_⟩
  intro α _ ν _ h b v hh N n hN hn lam hlc
  obtain ⟨hsm, hl1, hCeq⟩ := hconst b lam hh.b_nonneg hlc
  subst hCeq
  have hA : 0 < 4 * Real.exp Λ := by positivity
  have hrm := (restricted_martingale_proof ν h b v hh N n hN hn lam Λ hΛ).2
  have hexp := oh_exp_remainder_of hSB ν h b v hh N n hN hn lam (4 * Real.exp Λ) hA hl1 hsm
  have hfm : Measurable (fun X : Fin n → α => lam * Bkernel ν h N X) :=
    (oh_bkernel_measurable ν h b v hh N n).const_mul lam
  have hgm : Measurable (fun X : Fin n → α => 4 * Real.exp Λ * remainder ν h N lam X) :=
    (od_remainder_bounds ν h b v hh N n hN hn lam).1.const_mul _
  have hcs : (∫⁻ X in restrictedEvent ν h N lam Λ n,
        ENNReal.ofReal (Real.exp (lam * Bkernel ν h N X)) ∂(Measure.pi fun _ : Fin n => ν)) ^ 2
      ≤ (∫⁻ X in restrictedEvent ν h N lam Λ n,
          ENNReal.ofReal (Real.exp (2 * (lam * Bkernel ν h N X) - 4 * Real.exp Λ * remainder ν h N lam X))
            ∂(Measure.pi fun _ : Fin n => ν)) *
        ∫⁻ X, ENNReal.ofReal (Real.exp (4 * Real.exp Λ * remainder ν h N lam X)) ∂(Measure.pi fun _ : Fin n => ν) :=
    oh_cauchy_schwarz (Measure.pi fun _ : Fin n => ν) (restrictedEvent ν h N lam Λ n)
      (fun X => lam * Bkernel ν h N X) (fun X => 4 * Real.exp Λ * remainder ν h N lam X) hfm hgm
  have e2 : (∫⁻ X in restrictedEvent ν h N lam Λ n,
          ENNReal.ofReal (Real.exp (2 * (lam * Bkernel ν h N X) - 4 * Real.exp Λ * remainder ν h N lam X))
            ∂(Measure.pi fun _ : Fin n => ν))
      = ∫⁻ X in restrictedEvent ν h N lam Λ n,
          ENNReal.ofReal (Real.exp (2 * lam * Bkernel ν h N X - (4 * Real.exp Λ) * remainder ν h N lam X))
            ∂(Measure.pi fun _ : Fin n => ν) :=
    lintegral_congr (fun X => by
      rw [show 2 * (lam * Bkernel ν h N X) - 4 * Real.exp Λ * remainder ν h N lam X
        = 2 * lam * Bkernel ν h N X - (4 * Real.exp Λ) * remainder ν h N lam X by ring])
  rw [e2] at hcs
  have hfin : (∫⁻ X in restrictedEvent ν h N lam Λ n,
        ENNReal.ofReal (Real.exp (lam * Bkernel ν h N X)) ∂(Measure.pi fun _ : Fin n => ν)) ^ 2
      ≤ ENNReal.ofReal (Real.exp (64 * (4 * Real.exp Λ) * lam ^ 2 * v)) :=
    hcs.trans ((mul_le_mul' hrm hexp).trans_eq (one_mul _))
  have hsq : ENNReal.ofReal (Real.exp (4 * Real.exp Λ * 64 / 2 * lam ^ 2 * v)) ^ 2
      = ENNReal.ofReal (Real.exp (64 * (4 * Real.exp Λ) * lam ^ 2 * v)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  exact oh_ennreal_sq_le _ _ ENNReal.ofReal_ne_top (hfin.trans_eq hsq.symm)

end ThermalChaos.OneSidedProofs
