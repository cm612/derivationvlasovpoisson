module

public import ChaosF.Final.Proofs.ThpRegZ
public import ChaosF.Final.Proofs.ThpRegV
public import ChaosF.Final.Proofs.ThpRegF
public import CoulombCutoff.Infra.VP.BoundsParts.Chain

/-! # Job T3: regularity chain for the tail class (port of `BoundsParts/Chain.lean`, `T = 1`).

Log-steps of Part A are replaced by `thp_vel_*` (velocity integrals) and `thp_comp_*`
(composition `f_t = g ∘ φ_{0,t}`). Output: `C²` bounds of the characteristics and of the field on
`[-1, 2]`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Metric

theorem thp_chain {c A G : ℝ} {g : Phase → ℝ} (hg : TheTail c A G g)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution 1 f) (hf0 : f 0 = g)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic 1 f φ) :
    ∃ C : ℝ, ∀ s ∈ Icc (-1 : ℝ) 2, ∀ t ∈ Icc (-1 : ℝ) 2,
      ContDiff ℝ 2 (φ s t) ∧ (∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ C) ∧
      ContDiff ℝ 2 (selfField 1 f t) ∧
        ∀ k ≤ 2, ∀ x : Pos, ‖iteratedFDeriv ℝ k (selfField 1 f t) x‖ ≤ C := by
  have hω : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  obtain ⟨CE, P, Cρ, A₁, hCE, hP, hCρ, hA₁, hZ⟩ := thp_zeroth_order hω 1 c A G
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  obtain ⟨α₀, Cφ, hα₀, hα₀1, hCφ, hHolφ⟩ :=
    characteristic_holder_of_logLipschitz CE (C₁ * |(1 : ℝ)| * (Cρ + 1)) (1 + 2)
  obtain ⟨C₆, hC₆0, hC₆⟩ := kernelConv_C1_holder hα₀ hα₀1
  have hγ : 0 < α₀ * α₀ := mul_pos hα₀ hα₀
  have hγ1 : α₀ * α₀ < 1 := by nlinarith
  have hγα : α₀ * α₀ ≤ α₀ := by nlinarith
  obtain ⟨C₇, hC₇0, hC₇⟩ := kernelConv_C2_holder hγ hγ1
  have hc0 : 0 ≤ c := hg.c_pos.le
  have hG0 : 0 ≤ G := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h (Real.exp_pos (-(c * ‖(0 : Phase).2‖)))
    linarith [norm_nonneg (fderiv ℝ g 0), hg.grad_le 0]
  have hA0 : 0 ≤ A := by
    have h1 := hg.le_exp 0
    have h2 := hg.pos 0
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h (Real.exp_pos (-(c * ‖(0 : Phase).2‖)))
    linarith
  have hinv : ∀ s t z, φ t s (φ s t z) = z := fun s t z => by
    rw [IsVlasovCharacteristic.comp hω hf hφ t s t z, hφ.self]
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hst : ∀ a ∈ Icc (-1 : ℝ) 2, ∀ b ∈ Icc (-1 : ℝ) 2, |a - b| ≤ 3 := fun a ha b hb => by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h0J : (0 : ℝ) ∈ Icc (-(1 + 1)) (1 + 1 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hIJ : ∀ τ ∈ Icc (-1 : ℝ) 2, τ ∈ Icc (-(1 + 1)) (1 + 1) :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hZ' := fun τ (hτ : τ ∈ Icc (-1 : ℝ) 2) => hZ g f φ hg hf hf0 hφ τ (hIJ τ hτ)
  have hint1 : ∀ τ ∈ Icc (-1 : ℝ) 2, ∫ z, |spatialDensity f τ z| = 1 := fun τ hτ => by
    obtain ⟨-, -, -, -, hρ, -, hρ1⟩ := hZ' τ hτ
    rw [← hρ1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => abs_of_nonneg (hρ z).1)
  have habs : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ x, |spatialDensity f τ x| ≤ Cρ := fun τ hτ x => by
    obtain ⟨-, -, -, -, hρ, -, -⟩ := hZ' τ hτ
    rw [abs_of_nonneg (hρ x).1]; exact (hρ x).2
  have hft : ∀ τ z, f τ z = g (φ 0 τ z) := fun τ z => by
    rw [← hf0]; exact (CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hf hφ 0 τ z).symm
  have hfpos : ∀ τ z, 0 ≤ f τ z := fun τ z => by rw [hft]; exact (hg.pos _).le
  have hLL : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ x y, ‖selfField 1 f τ x - selfField 1 f τ y‖ ≤
      C₁ * |(1 : ℝ)| * (Cρ + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by
    intro τ hτ x y
    obtain ⟨-, -, -, -, -, hρi, -⟩ := hZ' τ hτ
    have := hC₁ 1 (spatialDensity f τ) Cρ hρi (habs τ hτ) x y
    rw [hint1 τ hτ] at this
    rw [selfField_eq_kernelConv]; exact this
  have hHol : ∀ s ∈ Icc (-1 : ℝ) 2, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖φ s t z - φ s t z'‖ ≤ Cφ * ‖z - z'‖ ^ α₀ :=
    hHolφ 1 f φ hφ hinv (-1) 2 (by norm_num) (fun τ hτ => (hZ' τ hτ).1) hLL
  -- density: Hölder bound with the tail weight
  have hH0 : 0 ≤ G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ :=
    mul_nonneg (mul_nonneg (mul_nonneg hG0 (Real.exp_pos _).le) (Real.exp_pos _).le) hCφ
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun v => (Real.exp_pos _).le
  have hρH : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ x y : Pos,
      |spatialDensity f τ x - spatialDensity f τ y| ≤
        (2 * Cρ + (G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ) *
          ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ α₀ := by
    intro τ hτ x y
    obtain ⟨-, -, -, hint, hρ, -, -⟩ := hZ' τ hτ
    have hR : ∀ x, ∫ v, f τ (x, v) ≤ Cρ := fun x => (hρ x).2
    have hH : ∀ x y v : Pos, ‖x - y‖ ≤ 1 →
        |f τ (x, v) - f τ (y, v)| ≤
          (G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ) * Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ α₀ := by
      intro x y v hxy
      have := thp_comp_holder hg hα₀ hCφ (fun z => (hZ' τ hτ).2.1 0 h0J z)
        (fun z z' h => hHol 0 h0I τ hτ z z' h) hG0 (x, v) (y, v)
        (by rw [norm_phase_sub_same_vel]; exact hxy)
      simp only [hft]
      rwa [norm_phase_sub_same_vel] at this
    exact thp_vel_holder hg.c_pos hα₀ hH0 (hfpos τ) hint hR hH x y
  set H0 := G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ with hH0d
  set I0 := ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hI0d
  set Hρ := 2 * Cρ + H0 * I0 with hHρd
  have hHρ0 : 0 ≤ Hρ := add_nonneg (by linarith) (mul_nonneg hH0 hI0)
  set K := C₆ * |(1 : ℝ)| * (Cρ + Hρ + 1) with hKd
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC₆0 (abs_nonneg _)) (by linarith)
  have hE1 : ∀ τ ∈ Icc (-1 : ℝ) 2, ContDiff ℝ 1 (selfField 1 f τ) ∧
      (∀ x, ‖fderiv ℝ (selfField 1 f τ) x‖ ≤ K) ∧
      ∀ x y, ‖fderiv ℝ (selfField 1 f τ) x - fderiv ℝ (selfField 1 f τ) y‖ ≤ K * ‖x - y‖ ^ α₀ := by
    intro τ hτ
    obtain ⟨-, -, -, -, hρ, hρi, -⟩ := hZ' τ hτ
    have := hC₆ 1 (spatialDensity f τ) Cρ Hρ hρi (habs τ hτ) (hρH τ hτ)
    rw [hint1 τ hτ] at this
    rw [selfField_eq_kernelConv]; exact this
  have hC1 := characteristic_C1_of_bound hω hf hφ (a := -1) (b := 2) (K := K)
    (fun τ hτ x => (hE1 τ hτ).2.1 x)
  have hDH := characteristic_fderiv_holder hω hf hφ (a := -1) (b := 2) (K := K) (Λ := K)
    (β := α₀) (α := α₀) (Cφ := Cφ) hα₀.le hα₀.le hCφ (fun τ hτ x => (hE1 τ hτ).2.1 x)
    (fun τ hτ x y => (hE1 τ hτ).2.2 x y) hHol
  set D₁ := Real.exp ((1 + K) * 3) with hD₁d
  have hD1 : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ z, ‖fderiv ℝ (φ 0 τ) z‖ ≤ D₁ := fun τ hτ z =>
    ((hC1 0 h0I τ hτ).2.2 z).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hst 0 h0I τ hτ) (by linarith)))
  have hCD : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (φ 0 τ) z - fderiv ℝ (φ 0 τ) z'‖ ≤
        (K * Cφ ^ α₀ * 3 * Real.exp (2 * (1 + K) * 3)) * ‖z - z'‖ ^ (α₀ * α₀) := by
    intro τ hτ z z' hzz
    refine (hDH 0 h0I τ hτ z z' hzz).trans ?_
    have ha := hst 0 h0I τ hτ
    have hb : Real.exp (2 * (1 + K) * |0 - τ|) ≤ Real.exp (2 * (1 + K) * 3) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha (by linarith))
    have hKC : 0 ≤ K * Cφ ^ α₀ := mul_nonneg hK0 (Real.rpow_nonneg hCφ _)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have := mul_le_mul (mul_le_mul_of_nonneg_left ha hKC) hb (Real.exp_pos _).le
      (mul_nonneg hKC (by positivity))
    simpa only [mul_assoc] using this
  have hfτ : ∀ τ, f τ = fun z => g (φ 0 τ z) := fun τ => funext (hft τ)
  have hFc : ∀ τ, ContDiff ℝ 1 (f τ) := fun τ => by
    show ContDiff ℝ 1 (fun z => f τ z)
    exact hf.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hGf : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ z, ‖fderiv ℝ (f τ) z‖ ≤
      (G * D₁ * Real.exp (c * P)) * Real.exp (-(c * ‖z.2‖)) := fun τ hτ z => by
    rw [hfτ τ]; exact thp_comp_grad_le hg (hC1 0 h0I τ hτ).1 ((hZ' τ hτ).2.1 0 h0J)
      (hD1 τ hτ) hG0 z
  have hMF : ∀ τ ∈ Icc (-1 : ℝ) 2, Integrable (fun z => ‖fderiv ℝ (f τ) z‖) := fun τ hτ => by
    rw [hfτ τ]
    exact thp_comp_integrable hg (hC1 0 h0I τ hτ).1 (hC1 0 h0I τ hτ).2.1 (hD1 τ hτ)
      (IsVlasovCharacteristic.measurePreserving_of_classical hω hf hφ 0 τ)
  have hSg : ∀ τ ∈ Icc (-1 : ℝ) 2, ∫ z, ‖fderiv ℝ (f τ) z‖ ≤ D₁ * ∫ z, ‖fderiv ℝ g z‖ := by
    intro τ hτ
    have hmp := IsVlasovCharacteristic.measurePreserving_of_classical hω hf hφ 0 τ
    have hemb := hφ.measurableEmbedding hω hf 0 τ
    calc ∫ z, ‖fderiv ℝ (f τ) z‖ ≤ ∫ z, D₁ * ‖fderiv ℝ g (φ 0 τ z)‖ := by
          refine integral_mono (hMF τ hτ) ((hmp.integrable_comp_of_integrable
            hg.grad_integrable).const_mul D₁) fun z => ?_
          rw [hfτ τ, thp_comp_fderiv hg.contDiff (hC1 0 h0I τ hτ).1 z]
          refine (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (φ 0 τ z))
            (fderiv ℝ (φ 0 τ) z)).trans ?_
          rw [mul_comm D₁]
          exact mul_le_mul_of_nonneg_left (hD1 τ hτ z) (norm_nonneg _)
      _ = D₁ * ∫ z, ‖fderiv ℝ g z‖ := by
          rw [integral_const_mul, hmp.integral_comp hemb (fun z => ‖fderiv ℝ g z‖)]
  have hρ_eq : ∀ τ, (fun x => ∫ v, f τ (x, v)) = spatialDensity f τ := fun τ => rfl
  have hRF : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ x, ∫ v, f τ (x, v) ≤ Cρ := fun τ hτ x =>
    ((hZ' τ hτ).2.2.2.2.1 x).2
  have hHg : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ x y v : Pos, ‖x - y‖ ≤ 1 →
      ‖fderiv ℝ (f τ) (x, v) - fderiv ℝ (f τ) (y, v)‖ ≤
        ((G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ) * D₁ +
          G * Real.exp (c * P) * Real.exp c * (K * Cφ ^ α₀ * 3 * Real.exp (2 * (1 + K) * 3))) *
          Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ (α₀ * α₀) := by
    intro τ hτ x y v hxy
    rw [hfτ τ]
    have hdisp0 : ∀ z, ‖(φ 0 τ z).2 - z.2‖ ≤ P := fun z => (hZ' τ hτ).2.1 0 h0J z
    have hHol0 : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ 0 τ z - φ 0 τ z'‖ ≤ Cφ * ‖z - z'‖ ^ α₀ :=
      fun z z' h => hHol 0 h0I τ hτ z z' h
    have hCDnn : 0 ≤ K * Cφ ^ α₀ * 3 * Real.exp (2 * (1 + K) * 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hCφ _)) (by norm_num))
        (Real.exp_pos _).le
    have := thp_comp_grad_holder hg hα₀ hα₀1.le (mul_pos hα₀ hα₀).le hγα hCφ (Real.exp_pos _).le
      hCDnn hG0 (hC1 0 h0I τ hτ).1 hdisp0 hHol0 (hD1 τ hτ) (hCD τ hτ) (x, v) (y, v)
      (by rw [norm_phase_sub_same_vel]; exact hxy)
    simpa [norm_phase_sub_same_vel] using this
  -- (a) density facts: `C¹`, bounded integrable gradient, `∫‖∇ρ‖ ≤ D₁ ∫‖∇g‖`, derivative formula
  set B0 := G * D₁ * Real.exp (c * P) with hB0d
  have hB0 : 0 ≤ B0 := mul_nonneg (mul_nonneg hG0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have hD1nn : 0 ≤ D₁ := (Real.exp_pos _).le
  have hρD : ∀ τ ∈ Icc (-1 : ℝ) 2,
      ContDiff ℝ 1 (spatialDensity f τ) ∧ Integrable (spatialDensity f τ) ∧
      (∀ x, ‖fderiv ℝ (spatialDensity f τ) x‖ ≤ B0 * I0) ∧
      Integrable (fun x => fderiv ℝ (spatialDensity f τ) x) ∧
      (∫ x, ‖fderiv ℝ (spatialDensity f τ) x‖ ≤ D₁ * ∫ z, ‖fderiv ℝ g z‖) ∧
      ∀ x w, fderiv ℝ (spatialDensity f τ) x w = ∫ v, fderiv ℝ (f τ) (x, v) (w, 0) := by
    intro τ hτ
    obtain ⟨-, -, -, hint, -, -, -⟩ := hZ' τ hτ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := thp_vel_C1 hg.c_pos hB0 (hFc τ) (hfpos τ)
      (hf.integrable τ) hint (hRF τ hτ) (hGf τ hτ) (hMF τ hτ)
    exact ⟨h1, h2, h4, h5, h6.trans (hSg τ hτ), h7⟩
  -- Hölder bound of `∇ρ` (with the constant `Hg` of `∇(g ∘ φ)`)
  set Hg := (G * Real.exp (c * Cφ) * Real.exp (c * P) * Cφ) * D₁ + G * Real.exp (c * P) *
    Real.exp c * (K * Cφ ^ α₀ * 3 * Real.exp (2 * (1 + K) * 3)) with hHgd
  have hCDnn' : 0 ≤ K * Cφ ^ α₀ * 3 * Real.exp (2 * (1 + K) * 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hCφ _)) (by norm_num))
      (Real.exp_pos _).le
  have hHg0 : 0 ≤ Hg := by
    rw [hHgd]
    exact add_nonneg (mul_nonneg hH0 hD1nn)
      (mul_nonneg (mul_nonneg (mul_nonneg hG0 (Real.exp_pos _).le) (Real.exp_pos _).le) hCDnn')
  set H₁ := 2 * (B0 * I0) + Hg * I0 with hH₁d
  have hρDH : ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ x y : Pos,
      ‖fderiv ℝ (spatialDensity f τ) x - fderiv ℝ (spatialDensity f τ) y‖ ≤
        H₁ * ‖x - y‖ ^ (α₀ * α₀) := by
    intro τ hτ x y
    exact (thp_vel_fderiv_holder hg.c_pos hγ hB0 hHg0 (hFc τ) (hGf τ hτ)
      (fun x y v hxy => hHg τ hτ x y v hxy) (D := fun x => fderiv ℝ (spatialDensity f τ) x)
      (hρD τ hτ).2.2.2.2.2).2 x y
  -- (b) `C²` field bound with the constant `K₂`
  set K₂ := C₇ * |(1 : ℝ)| * (B0 * I0 + H₁ + D₁ * ∫ z, ‖fderiv ℝ g z‖) with hK₂d
  have hE2 : ∀ τ ∈ Icc (-1 : ℝ) 2, ContDiff ℝ 2 (selfField 1 f τ) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (selfField 1 f τ)) x‖ ≤ K₂) ∧
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (selfField 1 f τ)) x -
        fderiv ℝ (fderiv ℝ (selfField 1 f τ)) y‖ ≤ K₂ * ‖x - y‖ ^ (α₀ * α₀) := by
    intro τ hτ
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hρD τ hτ
    obtain ⟨k1, k2, k3⟩ := hC₇ 1 (spatialDensity f τ) Cρ (B0 * I0) H₁ h1 h2 h4 (habs τ hτ) h3
      (hρDH τ hτ)
    have hle : C₇ * |(1 : ℝ)| * (B0 * I0 + H₁ + ∫ z, ‖fderiv ℝ (spatialDensity f τ) z‖) ≤ K₂ := by
      rw [hK₂d]
      exact mul_le_mul_of_nonneg_left (by linarith [h5]) (mul_nonneg hC₇0 (abs_nonneg _))
    rw [selfField_eq_kernelConv]
    exact ⟨k1, fun x => (k2 x).trans hle, fun x y => (k3 x y).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hK₂0 : 0 ≤ K₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ (selfField 1 f 0)) 0)).trans ((hE2 0 h0I).2.1 0)
  have hcont : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (selfField 1 f p.1)) p.2)
      (Icc (-1 : ℝ) 2 ×ˢ univ) :=
    continuousOn_fderiv_of_holder (G := fun τ x => fderiv ℝ (selfField 1 f τ) x) hγ
      hf.field_fderiv_continuous.continuousOn
      (fun τ hτ => ((contDiff_succ_iff_fderiv (n := 1)).mp (hE2 τ hτ).1).2.2.differentiable
        one_ne_zero)
      (fun τ hτ x y => (hE2 τ hτ).2.2 x y)
  -- (c) `C²` characteristics
  have hC2 := characteristic_C2_of_bound hω hf hφ (a := -1) (b := 2) (K := K) (K₂ := K₂)
    (fun τ hτ => (hE2 τ hτ).1) (fun τ hτ x => (hE1 τ hτ).2.1 x) (fun τ hτ x => (hE2 τ hτ).2.1 x)
    hcont
  have hD₂ : ∀ a ∈ Icc (-1 : ℝ) 2, ∀ b ∈ Icc (-1 : ℝ) 2,
      K₂ * |a - b| * Real.exp (3 * (1 + K) * |a - b|) ≤ K₂ * 3 * Real.exp (3 * (1 + K) * 3) :=
    fun a ha b hb => by
      have hb' : Real.exp (3 * (1 + K) * |a - b|) ≤ Real.exp (3 * (1 + K) * 3) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hst a ha b hb) (by linarith))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hst a ha b hb) hK₂0) hb' (Real.exp_pos _).le
        (mul_nonneg hK₂0 (by norm_num))
  have hexp : ∀ a ∈ Icc (-1 : ℝ) 2, ∀ b ∈ Icc (-1 : ℝ) 2,
      Real.exp ((1 + K) * |a - b|) ≤ D₁ := fun a ha b hb => by
    rw [hD₁d]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hst a ha b hb) (by linarith))
  -- final constant
  obtain ⟨C, hD₁C, hD₂C, hCEC, hK₁C, hK₂C, hC0⟩ : ∃ C : ℝ, D₁ ≤ C ∧
      K₂ * 3 * Real.exp (3 * (1 + K) * 3) ≤ C ∧ CE ≤ C ∧ K ≤ C ∧ K₂ ≤ C ∧ 0 ≤ C :=
    ⟨max (max (max D₁ (K₂ * 3 * Real.exp (3 * (1 + K) * 3))) (max CE K)) (max K₂ 0),
      by simp [le_max_iff]⟩
  refine ⟨C, fun s hs t ht => ?_⟩
  obtain ⟨hφC2, hφb⟩ := hC2 s hs t ht
  refine ⟨hφC2, fun z => ⟨((hφb z).1.trans (hexp s hs t ht)).trans hD₁C,
    ((hφb z).2.trans (hD₂ s hs t ht)).trans hD₂C⟩, (hE2 t ht).1, fun k hk x => ?_⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]; exact ((hZ' t ht).1 x).trans hCEC
  · rw [norm_iteratedFDeriv_one]; exact ((hE1 t ht).2.1 x).trans hK₁C
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact ((hE2 t ht).2.1 x).trans hK₂C

end CoulombCutoff.Thp
