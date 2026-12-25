module
public import RepulsiveChaos.Stress.Chord.Paths

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Scaled acceleration integrability for every positive time scaling. -/
theorem fast_scaledAccel_intervalIntegrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s : ℝ} (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    IntervalIntegrable (fun τ => scaledAccel p a H τ i) volume 0 (H * s) := by
  have h1 := StressChord.dimAccel_intervalIntegrable ha hs i
  have h2 : IntervalIntegrable (fun x => dimAccel p a (H⁻¹ * x) i) volume (0 / H⁻¹) (s / H⁻¹) := h1.comp_mul_left
  rw [zero_div, div_inv_eq_mul, mul_comm s H] at h2
  have h3 : IntervalIntegrable (fun τ => dimAccel p a (τ / H) i) volume 0 (H * s) := by
    simpa [div_eq_inv_mul] using h2
  exact StressChord.intervalIntegrable_const_smul_real (H^2)⁻¹ h3

theorem fast_scaledV_repr {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ∀ τ ∈ Icc 0 (H * s), scaledV a H τ i =
      scaledV a H 0 i + ∫ σ in (0 : ℝ)..τ, scaledAccel p a H σ i := by
  intro τ hτ
  have hτs : τ / H ≤ s := (div_le_iff₀ hH).mpr (by nlinarith [hτ.2])
  have hτ0 : 0 ≤ τ / H := div_nonneg hτ.1 hH.le
  have hτH : τ / H ∈ Icc 0 p.T := ⟨hτ0,le_trans hτs hs.2⟩
  have hv := ha.vel_ode i (τ / H) hτH
  rw [StressChord.integral_Icc_zero_eq _ hτ0] at hv
  have hc : ∫ σ in (0:ℝ)..τ, dimAccel p a (σ / H) i =
      H • ∫ u in (0:ℝ)..τ / H, dimAccel p a u i := by
    simpa [zero_div] using intervalIntegral.integral_comp_div (f := fun x => dimAccel p a x i)
      (a := 0) (b := τ) hH.ne'
  have hk : (H^2)⁻¹ • (H • ∫ u in (0:ℝ)..τ / H, dimAccel p a u i) =
      H⁻¹ • ∫ u in (0:ℝ)..τ / H, dimAccel p a u i := by
    rw [smul_smul]
    congr 1
    field_simp
  unfold scaledV scaledAccel
  simp only [zero_div]
  rw [intervalIntegral.integral_smul, hc, hk, hv, smul_add]

/-- P3.1: exact relative velocity difference on the actual shifted path. -/
theorem scaledW_integral_repr {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) {τ' τ : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ τ)
    (h2 : τ ≤ H * s) :
    scaledW a H τ i j - scaledW a H τ' i j =
      ∫ σ in Icc τ' τ, (scaledAccel p a H σ i - scaledAccel p a H σ j) := by
  have ht : τ ∈ Icc 0 (H*s) := ⟨h0.trans h1,h2⟩
  have ht' : τ' ∈ Icc 0 (H*s) := ⟨h0,h1.trans h2⟩
  have hi := fast_scaledAccel_intervalIntegrable p a ha hH hs i
  have hj := fast_scaledAccel_intervalIntegrable p a ha hH hs j
  have hi01 : IntervalIntegrable (fun σ => scaledAccel p a H σ i) volume 0 τ' :=
    hi.mono_set (by rw [uIcc_of_le h0,uIcc_of_le (mul_nonneg hH.le hs.1)]; exact Icc_subset_Icc le_rfl ht'.2)
  have hj01 : IntervalIntegrable (fun σ => scaledAccel p a H σ j) volume 0 τ' :=
    hj.mono_set (by rw [uIcc_of_le h0,uIcc_of_le (mul_nonneg hH.le hs.1)]; exact Icc_subset_Icc le_rfl ht'.2)
  have hi12 : IntervalIntegrable (fun σ => scaledAccel p a H σ i) volume τ' τ :=
    hi.mono_set (by rw [uIcc_of_le h1,uIcc_of_le (mul_nonneg hH.le hs.1)]; exact Icc_subset_Icc h0 h2)
  have hj12 : IntervalIntegrable (fun σ => scaledAccel p a H σ j) volume τ' τ :=
    hj.mono_set (by rw [uIcc_of_le h1,uIcc_of_le (mul_nonneg hH.le hs.1)]; exact Icc_subset_Icc h0 h2)
  unfold scaledW
  rw [fast_scaledV_repr p a ha hH hs i τ ht,fast_scaledV_repr p a ha hH hs j τ ht,
    fast_scaledV_repr p a ha hH hs i τ' ht',fast_scaledV_repr p a ha hH hs j τ' ht']
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_sub hi12 hj12,
    ← intervalIntegral.integral_add_adjacent_intervals hi01 hi12,
    ← intervalIntegral.integral_add_adjacent_intervals hj01 hj12]
  abel

end RepulsiveChaos
