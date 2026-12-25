module
public import RepulsiveChaos.Fast.Impact.RelativeForce
public import RepulsiveChaos.Fast.Impact.SpeedIntegral

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem retained_time_mem {n : ℕ} {a : StressPaths n} {H s rho : ℝ} {i j : Fin n}
    {e : ℝ × ℝ} (he : retainedExcursion a H s rho i j e) :
    Icc e.1 e.2 ⊆ Icc 0 (H*s) := fun _ ht => ⟨he.1.1.trans ht.1,ht.2.trans he.1.2.2.1⟩

theorem retained_radius_le {n : ℕ} {a : StressPaths n} {H s rho : ℝ} {i j : Fin n}
    {e : ℝ × ℝ} (he : retainedExcursion a H s rho i j e) :
    ∀ τ ∈ Icc e.1 e.2, scaledR a H τ i j ≤ rho := by
  intro τ ht
  obtain ⟨h0,h1,h2,ha,hb,hi,hd⟩ := he.1
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h]; exact ha.le
  rcases eq_or_lt_of_le ht.2 with h'|h'
  · rw [h']; exact hb.le
  exact (hi τ ⟨h,h'⟩).le

theorem fast_localCount_continuousOn {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s : ℝ} (hH : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ContinuousOn (fun τ => localCountM a H τ i) (Icc 0 (H*s)) := by
  unfold localCountM
  apply continuousOn_finsetSum
  intro j _
  have h := scaledR_cont ha hH hs i j
  apply ContinuousOn.rpow_const (continuousOn_const.add h)
  intro τ _
  left
  have hr : 0 ≤ scaledR a H τ i j := norm_nonneg _
  change 1 + scaledR a H τ i j ≠ 0; linarith

theorem fast_localCount_nonneg {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    0 ≤ localCountM a H τ i := by
  unfold localCountM
  exact Finset.sum_nonneg (fun j _ => by unfold scaledR relR; positivity)

theorem fast_exterior_norm_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s : ℝ} (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    IntegrableOn (fun τ => ‖a.f (τ/H) i‖) (Icc 0 (H*s)) := by
  have h0 : IntegrableOn (fun t => a.f t i) (Icc 0 s) := (ha.ext_int i).mono_set (Icc_subset_Icc le_rfl hs.2)
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 h0
  have h2 : IntervalIntegrable (fun x => a.f (H⁻¹*x) i) volume (0/H⁻¹) (s/H⁻¹) := h1.comp_mul_left
  rw [zero_div,div_inv_eq_mul,mul_comm s H] at h2
  have h3 : IntervalIntegrable (fun τ => a.f (τ/H) i) volume 0 (H*s) := by simpa [div_eq_inv_mul] using h2
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hH.le hs.1)).1 h3).norm

/-- P3.3: small relative velocity oscillation on a good fast excursion. -/
theorem fast_osc_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      p.sigma ≤ 1 / 2 → ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 →
      0 < c → ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e → fastExteriorGood a H c i j e →
        ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
          ‖scaledW a H τ i j - scaledW a H τ' i j‖ ≤ C₁ * c / (e.2 - e.1) := by
  obtain ⟨C₀,hC₀,hforce⟩ := relative_internal_accel_le
  refine ⟨C₀+1,by positivity,?_⟩
  intro n p a ha hσ H s rho c hH hs hrho hc i j e hij he hfast hext τ hτ τ' hτ'
  have hHp := StressChord.speedScale_pos hH
  have hH1 := hH.choose_spec.2.1
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  have hd : 0 < e.2-e.1 := sub_pos.mpr he.1.2.1
  let G (u : ℝ) := scaledAccel p a H u i-scaledAccel p a H u j
  let M (u : ℝ) := localCountM a H u i+localCountM a H u j
  let E (u : ℝ) := (‖a.f (u/H) i‖+‖a.f (u/H) j‖)/H^2
  have hG : IntegrableOn G (Icc e.1 e.2) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hHp.le hs.1)).1
      (fast_scaledAccel_intervalIntegrable p a ha hHp hs i)
    have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hHp.le hs.1)).1
      (fast_scaledAccel_intervalIntegrable p a ha hHp hs j)
    exact (hi.sub hj).mono_set (retained_time_mem he)
  have hM : IntegrableOn M (Icc e.1 e.2) := by
    exact (((fast_localCount_continuousOn p a ha hH1 hs i).add
      (fast_localCount_continuousOn p a ha hH1 hs j)).integrableOn_Icc).mono_set (retained_time_mem he)
  have hE : IntegrableOn E (Icc e.1 e.2) := by
    have hE0 : IntegrableOn E (Icc 0 (H*s)) := ((fast_exterior_norm_integrable p a ha hHp hs i).add
      (fast_exterior_norm_integrable p a ha hHp hs j)).div_const _
    exact hE0.mono_set (retained_time_mem he)
  have hpoint (u : ℝ) (hu : u ∈ Icc e.1 e.2) : ‖G u‖ ≤ C₀*ell p H*M u+E u := by
    have hf := hforce p a ha hσ H u hH1 (map_time_mem hH1 hs (retained_time_mem he hu)) i j hij
      ((retained_radius_le he u hu).trans hrho.2)
    have heq : G u = (H^2)⁻¹ • ((dimAccel p a (u/H) i-a.f (u/H) i)-(dimAccel p a (u/H) j-a.f (u/H) j)) +
        (H^2)⁻¹ • (a.f (u/H) i-a.f (u/H) j) := by dsimp [G,scaledAccel]; module
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add hf ?_)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    dsimp [E]
    simpa only [div_eq_mul_inv, mul_comm (H^2)⁻¹] using
      mul_le_mul_of_nonneg_left (norm_sub_le (a.f (u/H) i) (a.f (u/H) j)) (show 0 ≤ (H^2)⁻¹ by positivity)
  have htot : (∫ u in Icc e.1 e.2, ‖G u‖) ≤ (C₀+1)*c/(e.2-e.1) := by
    have hdom := setIntegral_mono_on hG.norm ((hM.const_mul _).add hE) measurableSet_Icc hpoint
    change (∫ u in Icc e.1 e.2, ‖G u‖) ≤ ∫ u in Icc e.1 e.2, C₀*ell p H*M u+E u at hdom
    rw [integral_add (hM.const_mul _) hE,integral_const_mul] at hdom
    have hfast' : ell p H * (e.2-e.1) * (∫ u in Icc e.1 e.2, M u) ≤ c := hfast
    have hext' : (e.2-e.1) * (∫ u in Icc e.1 e.2, E u) ≤ c := hext
    have h1 : ell p H*(∫ u in Icc e.1 e.2,M u) ≤ c/(e.2-e.1) :=
      (le_div_iff₀ hd).2 (by convert hfast' using 1 <;> ring)
    have h2 : (∫ u in Icc e.1 e.2,E u) ≤ c/(e.2-e.1) :=
      (le_div_iff₀ hd).2 (by simpa [mul_comm] using hext')
    calc
      _ ≤ C₀*(ell p H*(∫ u in Icc e.1 e.2,M u))+(∫ u in Icc e.1 e.2,E u) := by simpa [mul_assoc] using hdom
      _ ≤ C₀*(c/(e.2-e.1))+c/(e.2-e.1) := add_le_add (mul_le_mul_of_nonneg_left h1 hC₀.le) h2
      _ = _ := by ring
  have hab (x y : ℝ) (hx : x ∈ Icc e.1 e.2) (hy : y ∈ Icc e.1 e.2) (hxy : x ≤ y) :
      ‖scaledW a H y i j-scaledW a H x i j‖ ≤ (C₀+1)*c/(e.2-e.1) := by
    rw [scaledW_integral_repr p a ha H s hHp hs i j (retained_time_mem he hx).1 hxy (retained_time_mem he hy).2]
    change ‖∫ u in Icc x y, G u‖ ≤ _
    have hsub : Icc x y ⊆ Icc e.1 e.2 := Icc_subset_Icc hx.1 hy.2
    calc
      _ ≤ ∫ u in Icc x y, ‖G u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Icc e.1 e.2, ‖G u‖ := setIntegral_mono_set hG.norm
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (Filter.Eventually.of_forall hsub)
      _ ≤ _ := htot
  rcases le_total τ' τ with h|h
  · exact hab τ' τ hτ' hτ h
  · rw [norm_sub_rev]
    exact hab τ τ' hτ hτ' h

end RepulsiveChaos
