module

public import CoulombCutoff.Infra.VP.BoundsParts.Stages

/-!
# `eq:bounds` (A.I4.3--A.I4.7): the regularity bootstrap, assembled

Assembly of the steps of `BoundsParts/Stages.lean` (route in `harness/notes/A.I4.md`): on
`I = [-1, T+1]`, with constants depending only on `ω, T, c, M, B`,
`ρ ∈ L¹ ∩ L^∞` (`vp_zeroth_order`) `⇒` `E` log-Lipschitz (A.I3.3) `⇒` `φ` Hölder `⇒` `ρ` Hölder
`⇒` `∇E` bounded and Hölder (A.I3.5) `⇒` `∇φ` bounded and Hölder `⇒` `∇ρ` bounded, integrable,
Hölder `⇒` `∇²E` bounded and Hölder (A.I3.6), jointly continuous `⇒` `φ ∈ C²`.

Main declarations: `vp_regularity_chain`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- The regularity bootstrap of rev4 L276--295 (A.I4.5--A.I4.7): Hölder and `C²` bounds for the
characteristics and `C²` bounds for the self field on `[-1, T+1]`, uniform over short data and
classical solutions. -/
theorem vp_regularity_chain {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T) (c M B : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      IsVlasovCharacteristic ω f φ →
      ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ t ∈ Icc (-1 : ℝ) (T + 1),
        (∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ s t z - φ s t z'‖ ≤ C * ‖z - z'‖ ^ α) ∧
        ContDiff ℝ 2 (φ s t) ∧
        (∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ C) ∧
        ContDiff ℝ 2 (selfField ω f t) ∧
        ∀ k ≤ 2, ∀ x : Pos, ‖iteratedFDeriv ℝ k (selfField ω f t) x‖ ≤ C := by
  obtain ⟨CE, P, Cρ, A₁, hCE, hP, hCρ, hA₁, hZ⟩ := vp_zeroth_order hω T c M B
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  obtain ⟨α₀, Cφ, hα₀, hα₀1, hCφ, hHolφ⟩ :=
    characteristic_holder_of_logLipschitz CE (C₁ * |ω| * (Cρ + 1)) (T + 2)
  obtain ⟨C₆, hC₆0, hC₆⟩ := kernelConv_C1_holder hα₀ hα₀1
  have hγ : 0 < α₀ * α₀ := mul_pos hα₀ hα₀
  have hγ1 : α₀ * α₀ < 1 := by nlinarith
  have hγα : α₀ * α₀ ≤ α₀ := by nlinarith
  obtain ⟨C₇, hC₇0, hC₇⟩ := kernelConv_C2_holder hγ hγ1
  set Hρ := (2 + B * Cφ * Real.exp (B * Cφ)) * Cρ with hHρ
  set K₁ := C₆ * |ω| * (Cρ + Hρ + 1) with hK₁
  set D₁ := Real.exp ((1 + K₁) * (T + 2)) with hD₁
  set CD := K₁ * Cφ ^ α₀ * (T + 2) * Real.exp (2 * (1 + K₁) * (T + 2)) with hCD
  set H₁ := (2 * (B * D₁) + B * D₁ * (B * Cφ) * Real.exp (B * Cφ) + B * (Cφ * D₁ + CD)) * Cρ
    with hH₁
  set K₂ := C₇ * |ω| * (B * D₁ * Cρ + H₁ + B * D₁) with hK₂
  set D₂ := K₂ * (T + 2) * Real.exp (3 * (1 + K₁) * (T + 2)) with hD₂
  obtain ⟨C, hCφC, hD₁C, hD₂C, hCEC, hK₁C, hK₂C, hC0⟩ : ∃ C : ℝ, Cφ ≤ C ∧ D₁ ≤ C ∧ D₂ ≤ C ∧
      CE ≤ C ∧ K₁ ≤ C ∧ K₂ ≤ C ∧ 0 ≤ C :=
    ⟨max (max (max Cφ D₁) (max D₂ CE)) (max (max K₁ K₂) 0), by simp [le_max_iff]⟩
  refine ⟨α₀, C, hα₀, hα₀1, hC0, ?_⟩
  intro fin f φ hfin hf hf0 hφ s hs t ht
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hfin.grad_log_le 0)
  have hIJ : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), τ ∈ Icc (-(T + 1)) (T + 1) :=
    fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hst : ∀ a ∈ Icc (-1 : ℝ) (T + 1), ∀ b ∈ Icc (-1 : ℝ) (T + 1), |a - b| ≤ T + 2 :=
    fun a ha b hb => by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hinv : ∀ s t z, φ t s (φ s t z) = z := fun s t z => by
    rw [IsVlasovCharacteristic.comp hω hf hφ t s t z, hφ.self]
  have hZ' := fun τ (hτ : τ ∈ Icc (-1 : ℝ) (T + 1)) => hZ fin f φ hfin hf hf0 hφ τ (hIJ τ hτ)
  have hint1 : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∫ z, |spatialDensity f τ z| = 1 := fun τ hτ => by
    obtain ⟨-, -, -, -, hρ, -, hρ1⟩ := hZ' τ hτ
    rw [← hρ1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => abs_of_nonneg (hρ z).1)
  have habs : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ x, |spatialDensity f τ x| ≤ Cρ := fun τ hτ x => by
    obtain ⟨-, -, -, -, hρ, -, -⟩ := hZ' τ hτ
    rw [abs_of_nonneg (hρ x).1]; exact (hρ x).2
  have hmass : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∫ z, f τ z = 1 := fun τ hτ => by
    obtain ⟨-, -, -, -, -, -, hρ1⟩ := hZ' τ hτ
    have h := integral_prod (fun z : Pos × Pos => f τ z) (μ := volume) (ν := volume)
      (hf.integrable τ)
    exact h.trans hρ1
  have hFc : ∀ τ, ContDiff ℝ 1 (f τ) := fun τ => by
    show ContDiff ℝ 1 (fun z => f τ z)
    exact hf.contDiff.comp (contDiff_const.prodMk contDiff_id)
  -- the field is log-Lipschitz (A.I3.3)
  have hLL : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ x y, ‖selfField ω f τ x - selfField ω f τ y‖ ≤
      C₁ * |ω| * (Cρ + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by
    intro τ hτ x y
    obtain ⟨-, -, -, -, -, hρi, -⟩ := hZ' τ hτ
    have := hC₁ ω (spatialDensity f τ) Cρ hρi (habs τ hτ) x y
    rw [hint1 τ hτ] at this
    rw [selfField_eq_kernelConv]; exact this
  -- the characteristics are Hölder
  have hHol : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ z z' : Phase,
      ‖z - z'‖ ≤ 1 → ‖φ s t z - φ s t z'‖ ≤ Cφ * ‖z - z'‖ ^ α₀ :=
    hHolφ ω f φ hφ hinv (-1) (T + 1) (by linarith) (fun τ hτ => (hZ' τ hτ).1) hLL
  -- the density is Hölder
  have hρH : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ x y,
      |spatialDensity f τ x - spatialDensity f τ y| ≤ Hρ * ‖x - y‖ ^ α₀ := by
    intro τ hτ x y
    obtain ⟨-, -, -, hint, hρ, -, -⟩ := hZ' τ hτ
    have hlog := log_vpSolution_holder hω hfin hf hf0 hφ (hHol 0 h0I τ hτ)
    exact velocityIntegral_holder hα₀ (fun z => vpSolution_pos hω hfin hf hf0 τ z) hint
      (fun x => (hρ x).2) hlog x y
  -- the field gradient is bounded and Hölder (A.I3.5)
  have hE1 : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ContDiff ℝ 1 (selfField ω f τ) ∧
      (∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K₁) ∧
      ∀ x y, ‖fderiv ℝ (selfField ω f τ) x - fderiv ℝ (selfField ω f τ) y‖ ≤
        K₁ * ‖x - y‖ ^ α₀ := by
    intro τ hτ
    obtain ⟨-, -, -, -, -, hρi, -⟩ := hZ' τ hτ
    have := hC₆ ω (spatialDensity f τ) Cρ Hρ hρi (habs τ hτ) (hρH τ hτ)
    rw [hint1 τ hτ] at this
    rw [selfField_eq_kernelConv]; exact this
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans ((hE1 0 h0I).2.1 0)
  have hexp : ∀ a ∈ Icc (-1 : ℝ) (T + 1), ∀ b ∈ Icc (-1 : ℝ) (T + 1),
      Real.exp ((1 + K₁) * |a - b|) ≤ D₁ := fun a ha b hb => by
    rw [hD₁]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hst a ha b hb) (by linarith))
  -- `C¹` characteristics and Hölder derivative
  have hC1 := characteristic_C1_of_bound hω hf hφ (a := -1) (b := T + 1) (K := K₁)
    (fun τ hτ x => (hE1 τ hτ).2.1 x)
  have hDH := characteristic_fderiv_holder hω hf hφ (a := -1) (b := T + 1) (K := K₁) (Λ := K₁)
    (β := α₀) (α := α₀) (Cφ := Cφ) hα₀.le hα₀.le hCφ (fun τ hτ x => (hE1 τ hτ).2.1 x)
    (fun τ hτ x y => (hE1 τ hτ).2.2 x y) hHol
  have hDH' : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (φ 0 τ) z - fderiv ℝ (φ 0 τ) z'‖ ≤ CD * ‖z - z'‖ ^ (α₀ * α₀) := by
    intro τ hτ z z' hzz
    refine (hDH 0 h0I τ hτ z z' hzz).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    have ha : |0 - τ| ≤ T + 2 := hst 0 h0I τ hτ
    have hb : Real.exp (2 * (1 + K₁) * |0 - τ|) ≤ Real.exp (2 * (1 + K₁) * (T + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha (by linarith))
    have hc0 : 0 ≤ K₁ * Cφ ^ α₀ := mul_nonneg hK₁0 (Real.rpow_nonneg hCφ _)
    calc K₁ * Cφ ^ α₀ * |0 - τ| * Real.exp (2 * (1 + K₁) * |0 - τ|)
        ≤ K₁ * Cφ ^ α₀ * (T + 2) * Real.exp (2 * (1 + K₁) * (T + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha hc0) hb (Real.exp_pos _).le
            (mul_nonneg hc0 (by linarith))
      _ = CD := hCD.symm
  -- `∇ log f_t` is bounded and Hölder
  have hlogd : ∀ τ ∈ Icc (-1 : ℝ) (T + 1),
      (∀ z, ‖fderiv ℝ (fun z => Real.log (f τ z)) z‖ ≤ B * D₁) ∧
      ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖fderiv ℝ (fun z => Real.log (f τ z)) z -
        fderiv ℝ (fun z => Real.log (f τ z)) z'‖ ≤ B * (Cφ * D₁ + CD) * ‖z - z'‖ ^ (α₀ * α₀) :=
    fun τ hτ => fderiv_log_vpSolution_holder hω hfin hf hf0 hφ hγ hγα (hC1 0 h0I τ hτ).1
      (fun z => ((hC1 0 h0I τ hτ).2.2 z).trans (hexp 0 h0I τ hτ)) (hHol 0 h0I τ hτ) (hDH' τ hτ)
  -- the density is `C¹`, with bounded, integrable, Hölder gradient
  have hρC1 : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ContDiff ℝ 1 (spatialDensity f τ) ∧
      Integrable (spatialDensity f τ) ∧ (∀ x, |spatialDensity f τ x| ≤ Cρ) ∧
      (∀ x, ‖fderiv ℝ (spatialDensity f τ) x‖ ≤ B * D₁ * Cρ) ∧
      Integrable (fun x => fderiv ℝ (spatialDensity f τ) x) ∧
      (∫ x, ‖fderiv ℝ (spatialDensity f τ) x‖ ≤ B * D₁ * ∫ z, f τ z) ∧
      ∀ x w, fderiv ℝ (spatialDensity f τ) x w = ∫ v, fderiv ℝ (f τ) (x, v) (w, 0) := by
    intro τ hτ
    obtain ⟨-, -, hdec, -, hρ, -, -⟩ := hZ' τ hτ
    exact velocityIntegral_C1 hfin.c_pos (hFc τ) (vpSolution_pos hω hfin hf hf0 τ)
      (hf.integrable τ) (fun x => (hρ x).2) hdec (hlogd τ hτ).1
  have hρH1 : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ x y,
      ‖fderiv ℝ (spatialDensity f τ) x - fderiv ℝ (spatialDensity f τ) y‖ ≤
        H₁ * ‖x - y‖ ^ (α₀ * α₀) := by
    intro τ hτ
    obtain ⟨-, -, -, hint, hρ, -, -⟩ := hZ' τ hτ
    have hlog := log_vpSolution_holder hω hfin hf hf0 hφ (hHol 0 h0I τ hτ)
    have hlog' : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
        |Real.log (f τ z) - Real.log (f τ z')| ≤ B * Cφ * ‖z - z'‖ ^ (α₀ * α₀) :=
      fun z z' h => (hlog z z' h).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hγ.le hγα) (mul_nonneg hB0 hCφ))
    exact velocityIntegral_fderiv_holder hγ (hFc τ) (vpSolution_pos hω hfin hf hf0 τ) hint
      (fun x => (hρ x).2) (hlogd τ hτ).1 (hρC1 τ hτ).2.2.2.2.2.2 hlog' (hlogd τ hτ).2
  -- the field is `C²` with bounded, Hölder Hessian (A.I3.6)
  have hE2 : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (selfField ω f τ) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (selfField ω f τ)) x‖ ≤ K₂) ∧
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (selfField ω f τ)) x -
        fderiv ℝ (fderiv ℝ (selfField ω f τ)) y‖ ≤ K₂ * ‖x - y‖ ^ (α₀ * α₀) := by
    intro τ hτ
    obtain ⟨hc1, hi, hab, hb1, hib, hI1, -⟩ := hρC1 τ hτ
    obtain ⟨h1, h2, h3⟩ := hC₇ ω (spatialDensity f τ) Cρ (B * D₁ * Cρ) H₁ hc1 hi hib hab hb1
      (hρH1 τ hτ)
    rw [hmass τ hτ, mul_one] at hI1
    have hle : C₇ * |ω| * (B * D₁ * Cρ + H₁ + ∫ z, ‖fderiv ℝ (spatialDensity f τ) z‖) ≤ K₂ := by
      rw [hK₂]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₇0 (abs_nonneg ω))
    rw [selfField_eq_kernelConv]
    exact ⟨h1, fun x => (h2 x).trans hle,
      fun x y => (h3 x y).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hK₂0 : 0 ≤ K₂ := by
    have h := (hE2 0 h0I).2.1 0
    exact le_trans (ContinuousLinearMap.opNorm_nonneg _) h
  -- `∇²E` is jointly continuous on `I × ℝ³`
  have hcont : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (selfField ω f p.1)) p.2)
      (Icc (-1 : ℝ) (T + 1) ×ˢ univ) :=
    continuousOn_fderiv_of_holder (G := fun τ x => fderiv ℝ (selfField ω f τ) x) hγ
      hf.field_fderiv_continuous.continuousOn
      (fun τ hτ => ((contDiff_succ_iff_fderiv (n := 1)).mp (hE2 τ hτ).1).2.2.differentiable
        one_ne_zero)
      (fun τ hτ x y => (hE2 τ hτ).2.2 x y)
  -- `C²` characteristics
  have hC2 := characteristic_C2_of_bound hω hf hφ (a := -1) (b := T + 1) (K := K₁) (K₂ := K₂)
    (fun τ hτ => (hE2 τ hτ).1) (fun τ hτ x => (hE1 τ hτ).2.1 x) (fun τ hτ x => (hE2 τ hτ).2.1 x)
    hcont
  obtain ⟨hφC2, hφb⟩ := hC2 s hs t ht
  refine ⟨fun z z' h => (hHol s hs t ht z z' h).trans
      (mul_le_mul_of_nonneg_right hCφC (Real.rpow_nonneg (norm_nonneg _) _)), hφC2,
    fun z => ⟨((hφb z).1.trans (hexp s hs t ht)).trans hD₁C, ((hφb z).2.trans ?_).trans hD₂C⟩,
    (hE2 t ht).1, ?_⟩
  · have ha := hst s hs t ht
    have hb : Real.exp (3 * (1 + K₁) * |s - t|) ≤ Real.exp (3 * (1 + K₁) * (T + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha (by linarith))
    calc K₂ * |s - t| * Real.exp (3 * (1 + K₁) * |s - t|)
        ≤ K₂ * (T + 2) * Real.exp (3 * (1 + K₁) * (T + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha hK₂0) hb (Real.exp_pos _).le
            (mul_nonneg hK₂0 (by linarith))
      _ = D₂ := hD₂.symm
  · intro k hk x
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]; exact ((hZ' t ht).1 x).trans hCEC
    · rw [norm_iteratedFDeriv_one]; exact ((hE1 t ht).2.1 x).trans hK₁C
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact ((hE2 t ht).2.1 x).trans hK₂C

end CoulombCutoff
