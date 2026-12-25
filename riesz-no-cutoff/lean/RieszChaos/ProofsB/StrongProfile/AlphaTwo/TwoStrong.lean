module

public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoDefs
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoLadder
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoLog
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelocity
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelIntegral
public import CoulombCutoff.Infra.VP.NonVacuity
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools
public import CoulombCutoff.Infra.Potential.SupBound

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The α = 2 endpoint: constructing `StrongProfile 2`

The non-Gaussian datum `spExpDatum z = Z⁻¹ exp(-⟨z⟩)` is a Part A short
datum.  Part A supplies a global classical Coulomb solution `f` with this
datum and characteristic flow `φ`, and `vp_regularity_chain` gives the base
`MS f φ 2`; the all-order ladder then gives every derivative bound needed
for `StrongProfile 2 1 f`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszChaos.I1.AlphaTwo

open RieszChaos
open RepulsiveChaos.ExampleSplit

lemma coulombKernel_one_eq_rieszKernel_two :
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

lemma selfField_eq_rieszField (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    CoulombCutoff.selfField 1 f t x = rieszField 2 f t x := by
  unfold CoulombCutoff.selfField rieszField CoulombCutoff.spatialDensity spatialDensity
  simp only [coulombKernel_one_eq_rieszKernel_two]

lemma one_div_sqrt_two_sub_half_pos : (0 : ℝ) < 1 / Real.sqrt 2 - 1 / 2 := by
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < Real.sqrt 2)]
    simpa using h2
  linarith

lemma spExpDatum_exp_moment_integrable :
    Integrable (fun z : Phase => Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * spExpDatum z) := by
  set Zinv : ℝ := (∫ w : Phase, spExpRaw w)⁻¹ with hZ
  have hZ0 : 0 ≤ Zinv := (inv_pos.mpr spExpRaw_integral_pos).le
  have ha : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hb : (0 : ℝ) < 1 / Real.sqrt 2 - 1 / 2 := one_div_sqrt_two_sub_half_pos
  have h1 : Integrable (fun v : Pos => Real.exp (-(1 / Real.sqrt 2 * ‖v‖))) :=
    spExp_integrable_exp_neg_norm ha
  have h2 : Integrable (fun v : Pos => Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖v‖))) :=
    spExp_integrable_exp_neg_norm hb
  have hprod : Integrable (fun z : Phase =>
      Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖))) volume :=
    h1.mul_prod h2
  have hcont : Continuous (fun z : Phase => Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * spExpDatum z) := by
    have h1 : Continuous (fun z : Phase => Real.exp ((1 / 2 : ℝ) * ‖z.2‖)) := by fun_prop
    exact h1.mul spExpDatum_contDiff.continuous
  refine (hprod.const_mul Zinv).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (spExpDatum_pos z).le)]
  have hraw := spExpRaw_le_exp_prod z
  have hdat : spExpDatum z = Zinv * spExpRaw z := rfl
  have hexp : Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖)) =
      Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖)) := by
    rw [← Real.exp_add]; congr 1; ring
  show Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * spExpDatum z ≤
    Zinv * (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖)))
  calc Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * (Zinv * spExpRaw z)
      = Zinv * (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * spExpRaw z) := by ring
    _ ≤ Zinv * (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) *
          (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖)))) := by
        gcongr
    _ = Zinv * (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) *
          (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖)))) := by ring
    _ = Zinv * (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖))) := by
        rw [hexp]

lemma spExpDatum_isShortDatum :
    ∃ M B : ℝ, CoulombCutoff.IsShortDatum (1 / 2) M B spExpDatum := by
  obtain ⟨C1, hC1⟩ := (spExpDatum_uniformLogDerivativeBounds 0).bound 1 (by norm_num)
  obtain ⟨C2, hC2⟩ := (spExpDatum_uniformLogDerivativeBounds 0).bound 2 (by norm_num)
  set B : ℝ := max C1 C2 with hB
  refine ⟨∫ z : Phase, Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * spExpDatum z, B,
    by norm_num, spExpDatum_pos,
    spExpDatum_contDiff.of_le (by simp),
    spExpDatum_integrable, spExpDatum_integral, spExpDatum_exp_moment_integrable, le_rfl, ?_, ?_⟩
  · intro z
    have h := hC1.2 0 ⟨by norm_num [profileTimeInterval], by norm_num [profileTimeInterval]⟩ z
    have h1 : ‖fderiv ℝ (fun z => Real.log (spExpDatum z)) z‖ =
        ‖iteratedFDeriv ℝ 1 (fun z => Real.log (spExpDatum z)) z‖ := by
      rw [norm_iteratedFDeriv_one]
    rw [h1]
    exact h.trans (le_max_left _ _)
  · intro z
    have h := hC2.2 0 ⟨by norm_num [profileTimeInterval], by norm_num [profileTimeInterval]⟩ z
    exact h.trans (le_max_right _ _)

/-- Part A supplies a solution setup for the non-Gaussian datum. -/
theorem exists_setup :
    ∃ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase), Setup f φ := by
  obtain ⟨M, B, hshort⟩ := spExpDatum_isShortDatum
  obtain ⟨f, hf, hf0⟩ :=
    CoulombCutoff.exists_vpSolution_of_isShortDatum (Or.inl rfl) (1 / 2) M B spExpDatum hshort
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_vlasovCharacteristic (Or.inl rfl) hf
  exact ⟨f, φ, ⟨hf, hf0, hφ, ms_two hf hf0 hφ ⟨M, B, hshort⟩⟩⟩

/-- Mass conservation for the solution on `[0,2]`. -/
theorem mass_eq_one {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    (t : ℝ) : ∫ z : Phase, f t z = 1 := by
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (CoulombCutoff.IsVlasovCharacteristic.continuous (Or.inl rfl) hS.sol hS.char).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [CoulombCutoff.IsVlasovCharacteristic.comp (Or.inl rfl) hS.sol hS.char b a b z,
      hS.char.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ 0 t, invFun := φ t 0, left_inv := hinv 0 t, right_inv := hinv t 0,
      continuous_toFun := hcont 0 t, continuous_invFun := hcont t 0 }
  calc ∫ z : Phase, f t z = ∫ z : Phase, spExpDatum (φ 0 t z) := by
        congr 1; funext z; rw [f_eq_comp hS t z]
    _ = ∫ z : Phase, spExpDatum z :=
        (hS.char.measurePreserving_of_classical (Or.inl rfl) hS.sol 0 t).integral_comp
          e.measurableEmbedding spExpDatum
    _ = 1 := spExpDatum_integral


lemma slice_integrable {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval 1) (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) := by
  have ht2 : t ∈ I2 := mem_I2_of_mem_profileTimeInterval_one ht
  obtain ⟨C, c, hC0, hc, hdec⟩ := density_decay_nonneg hS (m := 1) (by norm_num) hS.ms_one
  have hcont : Continuous (fun v : Pos => f t (x, v)) := by
    have hcd : ContDiff ℝ 1 (f t) := (hdec t ht2).1
    exact hcd.continuous.comp (continuous_const.prodMk continuous_id)
  refine ((expW_integrable hc).const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  have hb := (hdec t ht2).2 0 (Nat.zero_le _) (x, v)
  rw [norm_iteratedFDeriv_zero] at hb
  rw [Real.norm_of_nonneg (positive hS t (x, v)).le] at hb ⊢
  exact hb.trans (mul_le_mul_of_nonneg_left (expW_prod_le hc x v) hC0)

lemma field_integrable {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval 1) (x : Pos) :
    Integrable (fun y : Pos => spatialDensity f t y • rieszKernel 2 (x - y)) := by
  have ht2 : t ∈ I2 := mem_I2_of_mem_profileTimeInterval_one ht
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
          rw [Real.norm_of_nonneg (positive hS t (y, v)).le] at hb
          change ‖f t (y, v)‖ ≤ C * expW c ((y, v) : Phase)
          rw [Real.norm_of_nonneg (positive hS t (y, v)).le]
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
  simpa [coulombKernel_one_eq_rieszKernel_two] using hint

lemma classical {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ) :
    IsClassicalVlasovOnInterval 2 1 f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hS.sol.contDiff.contDiffOn
  · intro t ht
    exact hS.sol.integrable t
  · intro t ht x
    exact slice_integrable hS ht x
  · intro t ht x
    exact field_integrable hS ht x
  · intro t ht z
    have hUD : UniqueDiffWithinAt ℝ ((profileTimeInterval 1) ×ˢ (univ : Set Phase)) (t, z) := by
      exact ((uniqueDiffOn_Icc (a := (0 : ℝ)) (b := 1 + 1) (by norm_num)).prod
        (uniqueDiffOn_univ (E := Phase))) (t, z) ⟨ht, mem_univ z⟩
    have hfd : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((profileTimeInterval 1) ×ˢ (univ : Set Phase)) (t, z) =
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
      (hS.sol.contDiff.differentiable one_ne_zero (t, z)).hasFDerivAt.hasFDerivWithinAt.fderivWithin hUD
    rw [hfd]
    have hself : CoulombCutoff.selfField 1 f t z.1 = rieszField 2 f t z.1 :=
      selfField_eq_rieszField f t z.1
    have h := hS.sol.equation t z.1 z.2
    simpa [position, velocity, hself] using h



/-- Polynomial times exponential decay: `⟨z⟩^k e^{-c‖z‖}` is bounded. -/
lemma japaneseBracket_pow_mul_expW_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, japaneseBracket z ^ k * expW c z ≤ C := by
  obtain ⟨K, hK0, hK⟩ := pow_mul_exp_neg_le k
  refine ⟨Real.exp c * (2 / c) ^ k * K, by positivity, fun z => ?_⟩
  have hsq : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := by
    unfold phaseNormSq
    rw [Prod.norm_def]
    have h1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
    have h2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]
  have hjb_le : japaneseBracket z ≤ 1 + 2 * ‖z‖ := by
    have hle : 1 + phaseNormSq z ≤ (1 + 2 * ‖z‖) ^ 2 := by nlinarith [hsq, sq_nonneg ‖z‖, norm_nonneg z]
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

/-- Uniform Schwartz bounds on `[0,2]`. -/
theorem uniformSchwartz {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ) :
    UniformSchwartz 1 f := by
  have hdec_of : ∀ n : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ t ∈ I2, ContDiff ℝ (max 2 n) (f t) ∧
        ∀ j ≤ max 2 n, ∀ z : Phase,
          ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
    intro n
    obtain ⟨C, c, hC0, hc, hdec⟩ :=
      density_decay_nonneg hS (m := max 2 n) (by omega)
        (ladder hS (max 2 n) (le_max_left 2 n)).1
    exact ⟨C, c, hC0, hc, hdec⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [contDiff_infty]
    intro n
    obtain ⟨C, c, hC0, hc, hdec⟩ := hdec_of n
    have htI := mem_I2_of_mem_profileTimeInterval_one ht
    refine (hdec t htI).1.of_le ?_
    show (n : ℕ∞ω) ≤ ((max 2 n : ℕ) : ℕ∞ω)
    exact_mod_cast (le_max_right 2 n : n ≤ max 2 n)
  · intro n k
    obtain ⟨C, c, hC0, hc, hdec⟩ := hdec_of n
    obtain ⟨Ck, hCk0, hCk⟩ := japaneseBracket_pow_mul_expW_le hc k
    refine ⟨C * Ck, mul_nonneg hC0 hCk0, fun t ht z => ?_⟩
    have htI := mem_I2_of_mem_profileTimeInterval_one ht
    have h1 := (hdec t htI).2 n (le_max_right 2 n) z
    have hjb0 : 0 ≤ japaneseBracket z ^ k := pow_nonneg (japaneseBracket_pos z).le k
    calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖
        ≤ japaneseBracket z ^ k * (C * expW c z) := by
          gcongr
      _ = C * (japaneseBracket z ^ k * expW c z) := by ring
      _ ≤ C * Ck := mul_le_mul_of_nonneg_left (hCk z) hC0

/-- Uniform boundedness and Lipschitz continuity of the Coulomb field on `[0,2]`. -/
theorem field_boundedLipschitz {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : Setup f φ) : UniformBoundedLipschitzField 2 1 f := by
  obtain ⟨C, hC⟩ := hS.base
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 ∈ I2 := ⟨0, mem_I2_zero⟩
  obtain ⟨x0, _⟩ : ∃ x0 : Pos, True := ⟨0, trivial⟩
  have hC0 : 0 ≤ C :=
    (norm_nonneg (iteratedFDeriv ℝ 0 (selfE f t0) x0)).trans
      ((hC t0 ht0).1.2 0 (Nat.zero_le _) x0)
  refine ⟨⟨C, hC0, fun t ht z => ?_⟩, ⟨C, hC0, fun t ht z z' => ?_⟩⟩
  · have htI := mem_I2_of_mem_profileTimeInterval_one ht
    have h0 := (hC t htI).1.2 0 (Nat.zero_le _) (position z)
    rw [norm_iteratedFDeriv_zero] at h0
    rw [show rieszField 2 f t (position z) = selfE f t (position z) from
      (selfField_eq_rieszField f t (position z)).symm]
    exact h0
  · have htI := mem_I2_of_mem_profileTimeInterval_one ht
    have hlip : ∀ x y : Pos, ‖selfE f t x - selfE f t y‖ ≤ C * ‖x - y‖ := by
      intro x y
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfE f t)
        (s := Set.univ)
        (fun w _ => ((hC t htI).1.1.differentiable (by norm_num)) w)
        (fun w _ => by
          have h1 := (hC t htI).1.2 1 (by norm_num) w
          rwa [norm_iteratedFDeriv_one] at h1)
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
      simpa [norm_sub_rev] using h
    calc ‖rieszField 2 f t (position z) - rieszField 2 f t (position z')‖
        = ‖selfE f t (position z) - selfE f t (position z')‖ := by
          simp only [selfE]
          rw [selfField_eq_rieszField, selfField_eq_rieszField]
      _ ≤ C * ‖position z - position z'‖ := by
          simpa [norm_sub_rev] using hlip (position z') (position z)
      _ ≤ C * phaseDist z z' := by
          gcongr
          have h := RieszChaos.I1.prod_norm_le_phaseDist z z'
          have h1 : ‖position z - position z'‖ ≤ ‖z - z'‖ := by
            rw [Prod.norm_def]; exact le_max_left _ _
          exact h1.trans h

/-- All positive-order logarithmic derivative bounds on `[0,2]`. -/
theorem uniformLogDerivativeBounds {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : Setup f φ) : UniformLogDerivativeBounds 1 f := by
  refine ⟨fun n hn => ?_⟩
  obtain ⟨C, hC0, hC⟩ := log_f_deriv_bound hS hn
  exact ⟨C, hC0, fun t ht z => hC t (mem_I2_of_mem_profileTimeInterval_one ht) z⟩

/-- `StrongProfile 2 1 f` for the Coulomb solution of `spExpDatum`. -/
theorem strongProfile_two {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ) :
    StrongProfile 2 1 f := by
  refine ⟨?_, uniformLogDerivativeBounds hS⟩
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht z
    exact positive hS t z
  · exact classical hS
  · exact uniformSchwartz hS
  · exact field_boundedLipschitz hS
  · exact score_boundedLipschitz hS
  · rw [hS.datum]
    exact spExpDatum_integral

/-- Explicit-datum form: a Coulomb solution with initial datum `spExpDatum`
gives a `StrongProfile 2` on the time interval `[0,2]`. -/
theorem exists_strongProfile_two_with_datum :
    ∃ (f : ℝ → Phase → ℝ), f 0 = spExpDatum ∧ StrongProfile 2 1 f := by
  obtain ⟨f, φ, hS⟩ := exists_setup
  exact ⟨f, hS.datum, strongProfile_two hS⟩

/-- **The α = 2 endpoint**: existence of a strong profile for the Coulomb
(α = 2) Riesz–Vlasov equation. -/
theorem exists_strongProfile_two :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile 2 T f := by
  obtain ⟨f, -, hf⟩ := exists_strongProfile_two_with_datum
  exact ⟨1, f, by norm_num, hf⟩

end RieszChaos.I1.AlphaTwo
