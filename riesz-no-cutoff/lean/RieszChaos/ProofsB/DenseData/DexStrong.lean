module

public import RieszChaos.ProofsB.DenseData.DexLog
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDatumDeriv
public import CoulombCutoff.Infra.VP.NonVacuity
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools
public import CoulombCutoff.Infra.Potential.SupBound

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Port of `AlphaTwo.TwoStrong` (first half): mass, integrability, classical solution

For a `DexSetup T F f φ`: unit mass at every time, integrability of slices and of the
Coulomb field, the classical Vlasov equation on `[0,T+1]`, and the polynomial-exponential
bound used for the Schwartz estimates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszChaos.ProofsB

open RieszChaos
open RepulsiveChaos.ExampleSplit

lemma dex_coulombKernel_one_eq_rieszKernel_two :
    CoulombCutoff.coulombKernel 1 = rieszKernel 2 := by
  funext x
  by_cases hx : x = 0
  · simp [CoulombCutoff.coulombKernel, rieszKernel, hx]
  · have hsc : (1 * (‖x‖ ^ 3)⁻¹ : ℝ) = ‖x‖ ^ ((-(1 + 2) : ℝ)) := by
      rw [one_mul]
      have hnat : ‖x‖ ^ (3 : ℝ) = ‖x‖ ^ 3 := Real.rpow_natCast ‖x‖ 3
      rw [← hnat]
      rw [show ((-(1 + 2) : ℝ)) = -(3 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x)]
    simp only [CoulombCutoff.coulombKernel, rieszKernel_of_ne_zero 2 hx]
    rw [hsc]

lemma dex_selfField_eq_rieszField (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    CoulombCutoff.selfField 1 f t x = rieszField 2 f t x := by
  unfold CoulombCutoff.selfField rieszField CoulombCutoff.spatialDensity spatialDensity
  simp only [dex_coulombKernel_one_eq_rieszKernel_two]

/-- Mass conservation for the solution at every time (the characteristic flow is
measure preserving). -/
theorem dex_mass_eq_one {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) (t : ℝ) :
    ∫ z : Phase, f t z = 1 := by
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (CoulombCutoff.IsVlasovCharacteristic.continuous (Or.inl rfl) hS.sol hS.char).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [CoulombCutoff.IsVlasovCharacteristic.comp (Or.inl rfl) hS.sol hS.char b a b z,
      hS.char.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ 0 t, invFun := φ t 0, left_inv := hinv 0 t, right_inv := hinv t 0,
      continuous_toFun := hcont 0 t, continuous_invFun := hcont t 0 }
  calc ∫ z : Phase, f t z = ∫ z : Phase, F (φ 0 t z) := by
        congr 1; funext z; rw [f_eq_comp hS t z]
    _ = ∫ z : Phase, F z :=
        (hS.char.measurePreserving_of_classical (Or.inl rfl) hS.sol 0 t).integral_comp
          e.measurableEmbedding F
    _ = 1 := hS.dat.integral_one

lemma dex_slice_integrable {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) := by
  have ht2 : t ∈ dexI T := mem_dexI_of_mem_profileTimeInterval ht
  obtain ⟨C, c, hC0, hc, hdec⟩ := density_decay_nonneg hS (m := 1) (by norm_num) hS.ms_one
  have hcont : Continuous (fun v : Pos => f t (x, v)) := by
    have hcd : ContDiff ℝ 1 (f t) := (hdec t ht2).1
    exact hcd.continuous.comp (continuous_const.prodMk continuous_id)
  refine ((expW_integrable hc).const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  have hb := (hdec t ht2).2 0 (Nat.zero_le _) (x, v)
  rw [norm_iteratedFDeriv_zero] at hb
  rw [Real.norm_of_nonneg (dex_positive hS t (x, v)).le] at hb ⊢
  exact hb.trans (mul_le_mul_of_nonneg_left (expW_prod_le hc x v) hC0)

lemma dex_field_integrable {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Pos => spatialDensity f t y • rieszKernel 2 (x - y)) := by
  have ht2 : t ∈ dexI T := mem_dexI_of_mem_profileTimeInterval ht
  obtain ⟨C, c, hC0, hc, hdec⟩ := density_decay_nonneg hS (m := 1) (by norm_num) hS.ms_one
  have hρ_int : Integrable (fun y : Pos => spatialDensity f t y) := by
    have h := (hS.sol.integrable t).integral_prod_left
    simpa [spatialDensity] using h
  have hρ_bd : ∀ y : Pos, ‖spatialDensity f t y‖ ≤ C * ∫ v : Pos, expW c v := by
    intro y
    unfold spatialDensity
    calc ‖∫ v : Pos, f t (y, v)‖ ≤ ∫ v : Pos, ‖f t (y, v)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : Pos, C * expW c ((y, v) : Phase) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
            ((expW_section_integrable hc y).const_mul C) (Filter.Eventually.of_forall fun v => ?_)
          have hb := (hdec t ht2).2 0 (Nat.zero_le _) (y, v)
          rw [norm_iteratedFDeriv_zero] at hb
          rw [Real.norm_of_nonneg (dex_positive hS t (y, v)).le] at hb
          change ‖f t (y, v)‖ ≤ C * expW c ((y, v) : Phase)
          rw [Real.norm_of_nonneg (dex_positive hS t (y, v)).le]
          exact hb
      _ ≤ ∫ v : Pos, C * expW c v := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun v => mul_nonneg hC0 (Real.exp_pos _).le)
            ((expW_integrable hc).const_mul C) (Filter.Eventually.of_forall fun v => ?_)
          exact mul_le_mul_of_nonneg_left (expW_prod_le hc y v) hC0
      _ = C * ∫ v : Pos, expW c v := integral_const_mul _ _
  have hRabs : ∀ y : Pos, |spatialDensity f t y| ≤ C * ∫ v : Pos, expW c v := by
    intro y
    rw [← Real.norm_eq_abs]
    exact hρ_bd y
  have hint := CoulombCutoff.integrable_kernelConv_integrand 1 hρ_int hRabs x
  simpa [dex_coulombKernel_one_eq_rieszKernel_two] using hint

/-- The Coulomb solution is a classical Vlasov solution on `[0,T+1]` (in the
`IsClassicalVlasovOnInterval` sense for `α = 2`). -/
theorem dex_classical {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) :
    IsClassicalVlasovOnInterval 2 T f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hS.sol.contDiff.contDiffOn
  · intro t ht
    exact hS.sol.integrable t
  · intro t ht x
    exact dex_slice_integrable hS ht x
  · intro t ht x
    exact dex_field_integrable hS ht x
  · intro t ht z
    have hUD : UniqueDiffWithinAt ℝ ((profileTimeInterval T) ×ˢ (univ : Set Phase)) (t, z) := by
      exact ((uniqueDiffOn_Icc (a := (0 : ℝ)) (b := T + 1) (by linarith [hS.hT])).prod
        (uniqueDiffOn_univ (E := Phase))) (t, z) ⟨ht, mem_univ z⟩
    have hfd : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((profileTimeInterval T) ×ˢ (univ : Set Phase)) (t, z) =
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
      (hS.sol.contDiff.differentiable one_ne_zero (t, z)).hasFDerivAt.hasFDerivWithinAt.fderivWithin hUD
    rw [hfd]
    have hself : CoulombCutoff.selfField 1 f t z.1 = rieszField 2 f t z.1 :=
      dex_selfField_eq_rieszField f t z.1
    have h := hS.sol.equation t z.1 z.2
    simpa [position, velocity, hself] using h

/-- Polynomial times exponential decay: `⟨z⟩^k e^{-c‖z‖}` is bounded. -/
lemma dex_japaneseBracket_pow_mul_expW_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, japaneseBracket z ^ k * expW c z ≤ C := by
  obtain ⟨K, hK0, hK⟩ := RieszChaos.I1.pow_mul_exp_neg_le k
  refine ⟨Real.exp c * (2 / c) ^ k * K, by positivity, fun z => ?_⟩
  have hsq : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := by
    unfold phaseNormSq
    rw [Prod.norm_def]
    have h1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
    have h2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]
  have hjb_le : japaneseBracket z ≤ 1 + 2 * ‖z‖ := by
    have hle : 1 + phaseNormSq z ≤ (1 + 2 * ‖z‖) ^ 2 := by
      nlinarith [hsq, sq_nonneg ‖z‖, norm_nonneg z]
    calc japaneseBracket z = Real.sqrt (1 + phaseNormSq z) := rfl
      _ ≤ Real.sqrt ((1 + 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 + 2 * ‖z‖ := Real.sqrt_sq (by positivity)
  set t : ℝ := (c / 2) * (1 + ‖z‖) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hjbpow : japaneseBracket z ^ k ≤ 2 ^ k * (1 + ‖z‖) ^ k := by
    have h1 : japaneseBracket z ≤ 2 * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    calc japaneseBracket z ^ k ≤ (2 * (1 + ‖z‖)) ^ k :=
          pow_le_pow_left₀ (japaneseBracket_pos z).le h1 k
      _ = 2 ^ k * (1 + ‖z‖) ^ k := mul_pow _ _ _
  have hrel : 1 + ‖z‖ = (2 / c) * t := by
    simp only [t]
    field_simp [hc.ne']
  have hexp : expW c z = Real.exp c * Real.exp (-2 * t) := by
    simp only [expW, t]
    rw [← Real.exp_add]
    congr 1
    field_simp [hc.ne']
    ring
  have hKt : t ^ k * Real.exp (-2 * t) ≤ 2 ^ (-(k : ℤ)) * K := by
    have h := hK (2 * t) (by positivity)
    have e : (2 * t) ^ k * Real.exp (-(2 * t)) = 2 ^ k * (t ^ k * Real.exp (-2 * t)) := by
      rw [show -(2 * t) = -2 * t by ring, mul_pow]
      ring
    rw [e] at h
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    have hle : t ^ k * Real.exp (-2 * t) ≤ K / 2 ^ k := by
      rw [le_div_iff₀ h2pos]
      simpa [mul_comm] using h
    calc t ^ k * Real.exp (-2 * t) ≤ K / 2 ^ k := hle
      _ = (1 / 2 ^ k) * K := by ring
      _ = 2 ^ (-(k : ℤ)) * K := by
          congr 1
          rw [zpow_neg, zpow_natCast, one_div]
  calc japaneseBracket z ^ k * expW c z
      ≤ (2 ^ k * (1 + ‖z‖) ^ k) * (Real.exp c * Real.exp (-2 * t)) := by
        rw [hexp]
        exact mul_le_mul hjbpow (le_refl _)
          (mul_nonneg (Real.exp_pos c).le (Real.exp_pos (-2 * t)).le) (by positivity)
    _ = Real.exp c * (2 ^ k * (2 / c) ^ k) * (t ^ k * Real.exp (-2 * t)) := by
        rw [hrel, mul_pow]
        ring
    _ ≤ Real.exp c * (2 ^ k * (2 / c) ^ k) * (2 ^ (-(k : ℤ)) * K) := by
        exact mul_le_mul_of_nonneg_left hKt (by positivity)
    _ = Real.exp c * (2 / c) ^ k * K := by
        have h2 : (2 : ℝ) ^ k * 2 ^ (-(k : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        calc Real.exp c * (2 ^ k * (2 / c) ^ k) * (2 ^ (-(k : ℤ)) * K)
            = Real.exp c * (2 / c) ^ k * (2 ^ k * 2 ^ (-(k : ℤ))) * K := by ring
          _ = Real.exp c * (2 / c) ^ k * 1 * K := by rw [h2]
          _ = Real.exp c * (2 / c) ^ k * K := by ring

end RieszChaos.ProofsB
