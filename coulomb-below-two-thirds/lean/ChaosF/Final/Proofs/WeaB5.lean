module

public import ChaosF.Final.Proofs.WeaB4

/-! # Job W3, step (b): the Vlasov integration by parts and `wea_b` (prefix `wbt_`, statement of `WeaSplit.wea_b`)

`wea_b`: `d/dt int phi_t f_t = int (D_0 phi + E.grad_v phi) f_t`, as the integral of its derivative over `[0,t]`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- `int (partial_t f . phi + phi . partial_t f) = int (D_0 phi + E . grad_v phi) f` (Vlasov, integration by parts). -/
theorem wbt_ibp_all {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    ∫ z : Phase, (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z +
        φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0)) =
      ∫ z : Phase, (timeTransport φ s z + inner ℝ (E f s z.1) (velocityGrad φ s z)) * f s z := by
  obtain ⟨hT1, hT2, hT3, hT4, hT5⟩ := wbt_terms hf hφ hs
  have hx := wbt_ibp_x hf hφ hs
  have hv := wbt_ibp_v hf hφ hs
  have p1 : ∀ z : Phase,
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z +
        φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0) =
      (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z -
        φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0))) -
        φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1)) := by
    intro z
    rw [wbt_vlasov_split hf hs z]
    ring
  have p2 : ∀ z : Phase,
      (timeTransport φ s z + inner ℝ (E f s z.1) (velocityGrad φ s z)) * f s z =
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z +
        fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) * f s z +
        fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) * f s z := by
    intro z
    have hi : inner ℝ (E f s z.1) (velocityGrad φ s z) =
        fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) := by
      rw [real_inner_comm]
      exact wbt_inner_vel hφ hs z _
    have ht : timeTransport φ s z = fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) +
        fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) := by
      rw [wbt_tphi_split]
      ring
    rw [hi, ht]
    ring
  have hT12 : Integrable (fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z -
      φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0))) volume := hT1.sub hT2
  have hT45 : Integrable (fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z +
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) * f s z) volume := hT1.add hT4
  have e1 := integral_congr_ae (μ := (volume : Measure Phase)) (ae_of_all _ p1)
  have e2 := integral_congr_ae (μ := (volume : Measure Phase)) (ae_of_all _ p2)
  rw [e1, e2, MeasureTheory.integral_sub hT12 hT3, MeasureTheory.integral_sub hT1 hT2,
    MeasureTheory.integral_add hT45 hT5, MeasureTheory.integral_add hT1 hT4, hx, hv]
  ring

/-- **`wea_b`**: the derivative of `int phi_t f_t` is `int (D_0 phi + E . grad_v phi) f_t`. -/
theorem wea_b (T pad C₀ c₀ K : ℝ) (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (hφ : WeakTest T pad K φ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => ∫ z : Phase, (timeTransport φ u z +
      inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z) volume 0 t ∧
    (∫ z : Phase, φ t z * f t z) - (∫ z : Phase, φ 0 z * f 0 z) =
      ∫ u in (0 : ℝ)..t, ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z := by
  have hc := hf.c_pos
  have ht0 : 0 ≤ t := ht.1
  have hWin : ∀ u ∈ Icc (0 : ℝ) t, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, ht.2, hf.pad_pos]⟩
  have hderiv : ∀ u ∈ paddedWindow T pad, HasDerivAt (fun s => ∫ z : Phase, φ s z * f s z)
      (∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z) u := by
    intro u hu
    have h := wbt_deriv hf hφ hu
    rw [wbt_ibp_all hf hφ hu] at h
    exact h
  have hB : ∀ u ∈ paddedWindow T pad, ‖∫ z : Phase, (timeTransport φ u z +
      inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z‖ ≤
      ∫ z : Phase, (K * C₀ * (1 + C₀)) * ((1 + ‖z.2‖) * wbt_e c₀ z) := by
    intro u hu
    exact norm_integral_le_of_norm_le ((wbt_int_ve hc).const_mul _)
      (ae_of_all _ fun z => wbt_G_bd hf hφ hu z)
  have hmeas : Measurable (deriv fun s => ∫ z : Phase, φ s z * f s z) := measurable_deriv _
  have hgd : ∀ u ∈ Icc (0 : ℝ) t, deriv (fun s => ∫ z : Phase, φ s z * f s z) u =
      ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z :=
    fun u hu => (hderiv u (hWin u hu)).deriv
  have hIntg : IntervalIntegrable (fun u => ∫ z : Phase, (timeTransport φ u z +
      inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z) volume 0 t := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ∫ z : Phase,
      (K * C₀ * (1 + C₀)) * ((1 + ‖z.2‖) * wbt_e c₀ z))) ?_ ?_
    · refine AEStronglyMeasurable.congr hmeas.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => ?_
      exact hgd u (Ioc_subset_Icc_self (uIoc_of_le ht0 ▸ hu))
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => ?_
      exact hB u (hWin u (Ioc_subset_Icc_self (uIoc_of_le ht0 ▸ hu)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ∫ z : Phase, φ s z * f s z)
    (f' := fun u => ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z)
    (a := 0) (b := t) (fun u hu => hderiv u (hWin u (by rwa [uIcc_of_le ht0] at hu))) hIntg
  exact ⟨hIntg, hFTC.symm⟩

end ChaosF
