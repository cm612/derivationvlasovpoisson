module

public import RieszChaos.Information.FixedDefs

/-! # The likelihood-event bound for arbitrary dominated laws, including marginals -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.Proofs

/-- Pointwise AM--GM inequality `2 √(a b) ≤ a + b` for nonnegative reals. -/
private lemma two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have h1 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  rw [h1]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- On `{log (f/g) ≤ x}` with `f ≥ 0`, `g > 0`, one has
`f ≤ exp (x/2) √(f g)`. -/
private lemma le_exp_half_mul_sqrt {f g x : ℝ} (hf : 0 ≤ f) (hg : 0 < g)
    (hlog : Real.log (f / g) ≤ x) :
    f ≤ Real.exp (x / 2) * Real.sqrt (f * g) := by
  rcases eq_or_lt_of_le hf with hf0 | hfpos
  · rw [← hf0]
    simp
  · have hrpos : 0 < f / g := div_pos hfpos hg
    have hr_le : f / g ≤ Real.exp x := (Real.log_le_iff_le_exp hrpos).1 hlog
    have hsq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hsqrt_le : Real.sqrt (f / g) ≤ Real.exp (x / 2) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, hsq]
      exact hr_le
    have hfg_eq : f * g = (f / g) * g ^ 2 := by
      field_simp
    have hsqrt_fg : Real.sqrt (f * g) = Real.sqrt (f / g) * g := by
      rw [hfg_eq, Real.sqrt_mul (le_of_lt hrpos), Real.sqrt_sq hg.le]
    have hf_eq : f = Real.sqrt (f / g) * (Real.sqrt (f / g) * g) := by
      rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt hrpos), div_mul_cancel₀ _ (ne_of_gt hg)]
    calc f = Real.sqrt (f / g) * (Real.sqrt (f / g) * g) := hf_eq
      _ = Real.sqrt (f / g) * Real.sqrt (f * g) := by rw [hsqrt_fg]
      _ ≤ Real.exp (x / 2) * Real.sqrt (f * g) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)

/-- A lower likelihood event under the particle (or observed marginal) law
is bounded by the Hellinger affinity. The positive reference RN density
ensures that the total-value convention for the RN logarithm is harmless. -/
theorem marginal_event_le_exp_affinity {α : Type*} [MeasurableSpace α]
    (lam F Q : Measure α) [SigmaFinite lam] [IsProbabilityMeasure F]
    [IsProbabilityMeasure Q] (hF : F ≪ lam) (hQ : Q ≪ lam)
    (hdQ_ne_zero : ∀ᵐ z ∂lam, Q.rnDeriv lam z ≠ 0) (x : ℝ) :
    F.real {z | rnLogLikelihood F Q z ≤ x} ≤
      Real.exp (x / 2) * rnAffinityReal lam F Q := by
  let dF : α → ℝ≥0∞ := F.rnDeriv lam
  let dQ : α → ℝ≥0∞ := Q.rnDeriv lam
  have hF_repr : lam.withDensity dF = F := Measure.withDensity_rnDeriv_eq _ _ hF
  have hQ_repr : lam.withDensity dQ = Q := Measure.withDensity_rnDeriv_eq _ _ hQ
  have hIntF : ∫⁻ Z, dF Z ∂lam = 1 := by
    have h := withDensity_apply (μ := lam) dF (s := Set.univ) MeasurableSet.univ
    rw [hF_repr] at h
    rw [setLIntegral_univ] at h
    rw [← h]
    simp
  have hIntQ : ∫⁻ Z, dQ Z ∂lam = 1 := by
    have h := withDensity_apply (μ := lam) dQ (s := Set.univ) MeasurableSet.univ
    rw [hQ_repr] at h
    rw [setLIntegral_univ] at h
    rw [← h]
    simp
  have hdF_meas : Measurable dF := by
    dsimp [dF]; exact Measure.measurable_rnDeriv F lam
  have hdQ_meas : Measurable dQ := by
    dsimp [dQ]; exact Measure.measurable_rnDeriv Q lam
  have hdF_lt_top : ∀ᵐ Z ∂lam, dF Z < ∞ :=
    ae_lt_top hdF_meas (by rw [hIntF]; exact ENNReal.one_ne_top)
  have hdQ_lt_top : ∀ᵐ Z ∂lam, dQ Z < ∞ :=
    ae_lt_top hdQ_meas (by rw [hIntQ]; exact ENNReal.one_ne_top)
  have hdF_ne_top : ∀ᵐ Z ∂lam, dF Z ≠ ∞ :=
    hdF_lt_top.mono fun _ h => ne_of_lt h
  have hdQ_ne_top : ∀ᵐ Z ∂lam, dQ Z ≠ ∞ :=
    hdQ_lt_top.mono fun _ h => ne_of_lt h
  have hchain : F.rnDeriv Q =ᵐ[lam] fun Z => (dQ Z)⁻¹ * dF Z := by
    have h := Measure.rnDeriv_withDensity_right (F) (lam) (f := dQ)
      hdQ_meas.aemeasurable hdQ_ne_zero hdQ_ne_top
    rwa [hQ_repr] at h
  have hgood : ∀ᵐ Z ∂lam,
      F.rnDeriv Q Z = (dQ Z)⁻¹ * dF Z ∧ dQ Z ≠ 0 ∧ dQ Z ≠ ∞ ∧ dF Z ≠ ∞ := by
    filter_upwards [hchain, hdQ_ne_zero, hdQ_ne_top, hdF_ne_top] with Z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  let E : Set (α) := {Z | rnLogLikelihood F Q Z ≤ x}
  have hE : MeasurableSet E := measurableSet_le (rnLogLikelihood_measurable F Q) measurable_const
  let H : α → ℝ≥0∞ := fun Z =>
    ENNReal.ofReal (Real.sqrt ((dF Z).toReal * (dQ Z).toReal))
  have hH_meas : Measurable H := by
    dsimp [H]
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp
        ((ENNReal.measurable_toReal.comp hdF_meas).mul
          (ENNReal.measurable_toReal.comp hdQ_meas)))
  have hpt : ∀ᵐ Z ∂lam, Z ∈ E →
      dF Z ≤ ENNReal.ofReal (Real.exp (x / 2)) * H Z := by
    filter_upwards [hgood] with Z hg hZE
    have hrn : F.rnDeriv Q Z = (dQ Z)⁻¹ * dF Z := hg.1
    have hqne : dQ Z ≠ 0 := hg.2.1
    have hqntop : dQ Z ≠ ∞ := hg.2.2.1
    have hfntop : dF Z ≠ ∞ := hg.2.2.2
    have hZK : rnLogLikelihood F Q Z ≤ x := hZE
    have hZK' : Real.log ((dQ Z).toReal⁻¹ * (dF Z).toReal) ≤ x := by
      change Real.log ((F.rnDeriv Q Z).toReal) ≤ x at hZK
      rw [hrn] at hZK
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at hZK
      exact hZK
    have hlog : Real.log ((dF Z).toReal / (dQ Z).toReal) ≤ x := by
      rw [div_eq_mul_inv, mul_comm]
      exact hZK'
    have hle : (dF Z).toReal ≤
        Real.exp (x / 2) * Real.sqrt ((dF Z).toReal * (dQ Z).toReal) :=
      le_exp_half_mul_sqrt ENNReal.toReal_nonneg
        (ENNReal.toReal_pos hqne hqntop) hlog
    calc dF Z = ENNReal.ofReal ((dF Z).toReal) := (ENNReal.ofReal_toReal hfntop).symm
      _ ≤ ENNReal.ofReal (Real.exp (x / 2) *
            Real.sqrt ((dF Z).toReal * (dQ Z).toReal)) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (Real.exp (x / 2)) *
            ENNReal.ofReal (Real.sqrt ((dF Z).toReal * (dQ Z).toReal)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hle_lin : ∫⁻ Z in E, dF Z ∂lam ≤
      ENNReal.ofReal (Real.exp (x / 2)) * ∫⁻ Z, H Z ∂lam := by
    have h1 : ∫⁻ Z in E, dF Z ∂lam ≤
        ∫⁻ Z in E, ENNReal.ofReal (Real.exp (x / 2)) * H Z ∂lam := by
      apply setLIntegral_mono_ae (g := fun Z => ENNReal.ofReal (Real.exp (x / 2)) * H Z)
      · exact (measurable_const.mul hH_meas).aemeasurable
      · filter_upwards [hpt] with Z hZ hZE
        exact hZ hZE
    have h2 : ∫⁻ Z in E, ENNReal.ofReal (Real.exp (x / 2)) * H Z ∂lam ≤
        ∫⁻ Z, ENNReal.ofReal (Real.exp (x / 2)) * H Z ∂lam := by
      simpa using lintegral_mono_set (μ := lam)
        (f := fun Z => ENNReal.ofReal (Real.exp (x / 2)) * H Z)
        (s := E) (t := Set.univ) (Set.subset_univ E)
    calc ∫⁻ Z in E, dF Z ∂lam
        ≤ ∫⁻ Z in E, ENNReal.ofReal (Real.exp (x / 2)) * H Z ∂lam := h1
      _ ≤ ∫⁻ Z, ENNReal.ofReal (Real.exp (x / 2)) * H Z ∂lam := h2
      _ = ENNReal.ofReal (Real.exp (x / 2)) * ∫⁻ Z, H Z ∂lam :=
          lintegral_const_mul _ hH_meas
  have hH_eq : ∫⁻ Z, H Z ∂lam = rnAffinity lam F Q := by
    rfl
  have hIntA : ∫⁻ Z, ENNReal.ofReal ((dF Z).toReal) ∂lam = 1 := by
    rw [← hIntF]
    apply lintegral_congr_ae
    filter_upwards [hdF_lt_top] with Z hZ
    exact ENNReal.ofReal_toReal (ne_of_lt hZ)
  have hIntB : ∫⁻ Z, ENNReal.ofReal ((dQ Z).toReal) ∂lam = 1 := by
    rw [← hIntQ]
    apply lintegral_congr_ae
    filter_upwards [hdQ_lt_top] with Z hZ
    exact ENNReal.ofReal_toReal (ne_of_lt hZ)
  have hA_meas : Measurable (fun Z : α => ENNReal.ofReal ((dF Z).toReal)) :=
    ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.comp hdF_meas)
  have hfin : rnAffinity lam F Q < ∞ := by
    have hle : rnAffinity lam F Q ≤ 2 := by
      calc rnAffinity lam F Q = ∫⁻ Z, H Z ∂lam := hH_eq.symm
        _ ≤ ∫⁻ Z, ENNReal.ofReal ((dF Z).toReal + (dQ Z).toReal) ∂lam := by
            apply lintegral_mono
            intro Z
            apply ENNReal.ofReal_le_ofReal
            have hm := two_mul_sqrt_mul_le_add
              (ENNReal.toReal_nonneg (a := dF Z)) (ENNReal.toReal_nonneg (a := dQ Z))
            have hnn : 0 ≤ Real.sqrt ((dF Z).toReal * (dQ Z).toReal) := Real.sqrt_nonneg _
            linarith
        _ = ∫⁻ Z, (ENNReal.ofReal ((dF Z).toReal) +
              ENNReal.ofReal ((dQ Z).toReal)) ∂lam := by
            apply lintegral_congr_ae
            filter_upwards with Z
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        _ = ∫⁻ Z, ENNReal.ofReal ((dF Z).toReal) ∂lam +
              ∫⁻ Z, ENNReal.ofReal ((dQ Z).toReal) ∂lam :=
            lintegral_add_left hA_meas _
        _ = 1 + 1 := by rw [hIntA, hIntB]
        _ = 2 := by norm_num
    exact lt_of_le_of_lt hle (by norm_num)
  have hLHS : F.real E =
      (∫⁻ Z in E, dF Z ∂lam).toReal := by
    rw [measureReal_def]
    have hFE : F E = ∫⁻ Z in E, dF Z ∂lam := by
      rw [← hF_repr]
      exact withDensity_apply dF hE
    rw [hFE]
  have hfin_ne : rnAffinity lam F Q ≠ ∞ := ne_of_lt hfin
  calc F.real E
      = (∫⁻ Z in E, dF Z ∂lam).toReal := hLHS
    _ ≤ (ENNReal.ofReal (Real.exp (x / 2)) * rnAffinity lam F Q).toReal := by
        apply ENNReal.toReal_mono
        · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ne
        · rw [← hH_eq]
          exact hle_lin
    _ = Real.exp (x / 2) * (rnAffinity lam F Q).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end RieszChaos.Proofs
