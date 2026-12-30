module

public import RieszChaos.ProofsB.SoftUniform.KernelFacts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.SoftUniform

open RieszChaos
open RieszChaos.ProofsB.M2PairFourth

universe u

section IidSums

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Bounded measurable functions are integrable on a probability space. -/
lemma sun_integrable_mul_bounded {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ y, |a y| ≤ A) (hB : ∀ y, |b y| ≤ B) :
    Integrable (fun y => a y * b y) ν := by
  refine integrable_of_bounded_prob (C := A * B) (ha.mul hb) (mul_nonneg hA0 hB0) (fun y => ?_)
  rw [abs_mul]
  exact mul_le_mul (hA y) (hB y) (abs_nonneg _) hA0

lemma sun_integrable_const_mul' {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℝ} (c : ℝ) (hf : Integrable f ν) :
    Integrable (fun y => c * f y) ν :=
  hf.const_mul c

/-- Integral of an i.i.d. sum: `∫ ∑_i f(Z_i) = n ∫ f`. -/
lemma sun_iid_sum_integral (f : X → ℝ) (hf : Measurable f)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, |f x| ≤ L) :
    ∀ n : ℕ, ∫ Z : Fin n → X, (∑ i : Fin n, f (Z i))
        ∂(Measure.pi fun _ : Fin n => μ) = (n : ℝ) * ∫ x : X, f x ∂μ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hmeas : Measurable (fun rest : Fin n → X => ∑ i : Fin n, f (rest i)) :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hS_bd : ∀ rest : Fin n → X, |∑ i : Fin n, f (rest i)| ≤ (n : ℝ) * L := by
      intro rest
      calc |∑ i : Fin n, f (rest i)| ≤ ∑ i : Fin n, |f (rest i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
        _ = (n : ℝ) * L := by simp
    have hFmeas : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i)) :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hFbd : ∀ Z : Fin (n + 1) → X, |∑ i : Fin (n + 1), f (Z i)| ≤ ((n + 1 : ℕ) : ℝ) * L := by
      intro Z
      calc |∑ i : Fin (n + 1), f (Z i)| ≤ ∑ i : Fin (n + 1), |f (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), L := Finset.sum_le_sum (fun i _ => hL _)
        _ = ((n + 1 : ℕ) : ℝ) * L := by simp
    have hFint : Integrable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i))
        (Measure.pi fun _ : Fin (n + 1) => μ) :=
      integrable_of_bounded_prob (C := ((n + 1 : ℕ) : ℝ) * L) hFmeas (by positivity) hFbd
    rw [peel_integral n _ hFint]
    let νn : Measure (Fin n → X) := Measure.pi fun _ : Fin n => μ
    let S : (Fin n → X) → ℝ := fun rest => ∑ i : Fin n, f (rest i)
    have hsplit : ∀ p : X × (Fin n → X),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) =
          f p.1 + S p.2 := by
      intro p
      rw [Fin.sum_univ_succ]
      rfl
    simp_rw [hsplit]
    have hFst : Integrable (fun p : X × (Fin n → X) => f p.1) (μ.prod νn) :=
      integrable_of_bounded_prob (C := L) (hf.comp measurable_fst) hL0 (fun p => hL p.1)
    have hSnd : Integrable (fun p : X × (Fin n → X) => S p.2) (μ.prod νn) :=
      integrable_of_bounded_prob (C := (n : ℝ) * L) (hmeas.comp measurable_snd)
        (by positivity) (fun p => hS_bd p.2)
    rw [integral_add (f := fun p : X × (Fin n → X) => f p.1)
      (g := fun p : X × (Fin n → X) => S p.2) hFst hSnd]
    have h1 : ∫ p : X × (Fin n → X), f p.1 ∂(μ.prod νn) = ∫ x : X, f x ∂μ := by
      rw [integral_fun_fst, probReal_univ, one_smul]
    have h2 : ∫ p : X × (Fin n → X), S p.2 ∂(μ.prod νn)
        = ∫ rest : Fin n → X, S rest ∂νn := by
      simpa using (integral_fun_snd (μ := μ) (ν := νn) (f := S))
    rw [h1, h2, ih]
    push_cast
    ring

/-- Cross-moment of two i.i.d. sums: if `∫ f = 0` then
`∫ (∑ f)(∑ g) = n ∫ f g` (no centring of `g` needed). -/
lemma sun_iid_sum_mul_sum (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    {Lf Lg : ℝ} (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg)
    (hLf : ∀ x, |f x| ≤ Lf) (hLg : ∀ x, |g x| ≤ Lg)
    (hfcent : ∫ x : X, f x ∂μ = 0) :
    ∀ n : ℕ,
      ∫ Z : Fin n → X, (∑ i : Fin n, f (Z i)) * (∑ i : Fin n, g (Z i))
          ∂(Measure.pi fun _ : Fin n => μ)
        = (n : ℝ) * ∫ x : X, f x * g x ∂μ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let νn : Measure (Fin n → X) := Measure.pi fun _ : Fin n => μ
    let Sf : (Fin n → X) → ℝ := fun rest => ∑ i : Fin n, f (rest i)
    let Sg : (Fin n → X) → ℝ := fun rest => ∑ i : Fin n, g (rest i)
    have hSf_meas : Measurable Sf :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hSg_meas : Measurable Sg :=
      Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))
    have hSf_bd : ∀ rest : Fin n → X, |Sf rest| ≤ (n : ℝ) * Lf := by
      intro rest
      calc |Sf rest| ≤ ∑ i : Fin n, |f (rest i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, Lf := Finset.sum_le_sum (fun i _ => hLf _)
        _ = (n : ℝ) * Lf := by simp
    have hSg_bd : ∀ rest : Fin n → X, |Sg rest| ≤ (n : ℝ) * Lg := by
      intro rest
      calc |Sg rest| ≤ ∑ i : Fin n, |g (rest i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, Lg := Finset.sum_le_sum (fun i _ => hLg _)
        _ = (n : ℝ) * Lg := by simp
    have hsumf_meas : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i)) :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hsumg_meas : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), g (Z i)) :=
      Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))
    have hsumf_bd : ∀ Z : Fin (n + 1) → X, |∑ i : Fin (n + 1), f (Z i)| ≤ ((n + 1 : ℕ) : ℝ) * Lf := by
      intro Z
      calc |∑ i : Fin (n + 1), f (Z i)| ≤ ∑ i : Fin (n + 1), |f (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), Lf := Finset.sum_le_sum (fun i _ => hLf _)
        _ = ((n + 1 : ℕ) : ℝ) * Lf := by simp
    have hsumg_bd : ∀ Z : Fin (n + 1) → X, |∑ i : Fin (n + 1), g (Z i)| ≤ ((n + 1 : ℕ) : ℝ) * Lg := by
      intro Z
      calc |∑ i : Fin (n + 1), g (Z i)| ≤ ∑ i : Fin (n + 1), |g (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), Lg := Finset.sum_le_sum (fun i _ => hLg _)
        _ = ((n + 1 : ℕ) : ℝ) * Lg := by simp
    have hFint : Integrable (fun Z : Fin (n + 1) → X =>
        (∑ i : Fin (n + 1), f (Z i)) * (∑ i : Fin (n + 1), g (Z i)))
        (Measure.pi fun _ : Fin (n + 1) => μ) :=
      sun_integrable_mul_bounded hsumf_meas hsumg_meas (by positivity) (by positivity)
        hsumf_bd hsumg_bd
    rw [peel_integral n _ hFint]
    have hsplit : ∀ p : X × (Fin n → X),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) *
          (∑ i : Fin (n + 1), g (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) =
        f p.1 * g p.1 + f p.1 * Sg p.2 + g p.1 * Sf p.2 + Sf p.2 * Sg p.2 := by
      intro p
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (f p.1 + Sf p.2) * (g p.1 + Sg p.2) = _
      ring
    simp_rw [hsplit]
    -- integrability of the four terms
    have hf1 : Measurable (fun p : X × (Fin n → X) => f p.1) := hf.comp measurable_fst
    have hg1 : Measurable (fun p : X × (Fin n → X) => g p.1) := hg.comp measurable_fst
    have hSf2 : Measurable (fun p : X × (Fin n → X) => Sf p.2) := hSf_meas.comp measurable_snd
    have hSg2 : Measurable (fun p : X × (Fin n → X) => Sg p.2) := hSg_meas.comp measurable_snd
    have hm11 : Integrable (fun p : X × (Fin n → X) => f p.1 * g p.1) (μ.prod νn) :=
      sun_integrable_mul_bounded hf1 hg1 hLf0 hLg0 (fun p => hLf p.1) (fun p => hLg p.1)
    have hm12 : Integrable (fun p : X × (Fin n → X) => f p.1 * Sg p.2) (μ.prod νn) :=
      sun_integrable_mul_bounded hf1 hSg2 hLf0 (by positivity)
        (fun p => hLf p.1) (fun p => hSg_bd p.2)
    have hm21 : Integrable (fun p : X × (Fin n → X) => g p.1 * Sf p.2) (μ.prod νn) :=
      sun_integrable_mul_bounded hg1 hSf2 hLg0 (by positivity)
        (fun p => hLg p.1) (fun p => hSf_bd p.2)
    have hm22 : Integrable (fun p : X × (Fin n → X) => Sf p.2 * Sg p.2) (μ.prod νn) :=
      sun_integrable_mul_bounded hSf2 hSg2 (by positivity) (by positivity)
        (fun p => hSf_bd p.2) (fun p => hSg_bd p.2)
    have hm123 : Integrable (fun p : X × (Fin n → X) =>
        f p.1 * g p.1 + f p.1 * Sg p.2 + g p.1 * Sf p.2) (μ.prod νn) :=
      (hm11.add hm12).add hm21
    have hm1234 : Integrable (fun p : X × (Fin n → X) =>
        f p.1 * g p.1 + f p.1 * Sg p.2 + g p.1 * Sf p.2 + Sf p.2 * Sg p.2) (μ.prod νn) :=
      hm123.add hm22
    rw [integral_add (f := fun p : X × (Fin n → X) =>
          f p.1 * g p.1 + f p.1 * Sg p.2 + g p.1 * Sf p.2)
        (g := fun p : X × (Fin n → X) => Sf p.2 * Sg p.2) hm123 hm22,
      integral_add (f := fun p : X × (Fin n → X) =>
          f p.1 * g p.1 + f p.1 * Sg p.2)
        (g := fun p : X × (Fin n → X) => g p.1 * Sf p.2)
        (hm11.add hm12) hm21,
      integral_add (f := fun p : X × (Fin n → X) => f p.1 * g p.1)
        (g := fun p : X × (Fin n → X) => f p.1 * Sg p.2) hm11 hm12]
    have h11 : ∫ p : X × (Fin n → X), f p.1 * g p.1 ∂(μ.prod νn)
        = ∫ x : X, f x * g x ∂μ := by
      have h := integral_prod_mul (μ := μ) (ν := νn) (fun x => f x * g x) (fun _ => (1 : ℝ))
      simpa [νn] using h
    have h12 : ∫ p : X × (Fin n → X), f p.1 * Sg p.2 ∂(μ.prod νn) = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := νn) (fun x => f x) (fun rest => Sg rest)
      rw [show ∫ p : X × (Fin n → X), f p.1 * Sg p.2 ∂(μ.prod νn)
          = (∫ x : X, f x ∂μ) * ∫ rest : Fin n → X, Sg rest ∂νn from h]
      rw [hfcent, zero_mul]
    have h21 : ∫ p : X × (Fin n → X), g p.1 * Sf p.2 ∂(μ.prod νn) = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := νn) (fun x => g x) (fun rest => Sf rest)
      rw [show ∫ p : X × (Fin n → X), g p.1 * Sf p.2 ∂(μ.prod νn)
          = (∫ x : X, g x ∂μ) * ∫ rest : Fin n → X, Sf rest ∂νn from h]
      have hzero : ∫ rest : Fin n → X, Sf rest ∂νn = 0 := by
        have := iid_sum_first (μ := μ) f hf hLf0 hLf hfcent n
        simpa [Sf, νn] using this
      rw [hzero, mul_zero]
    have h22 : ∫ p : X × (Fin n → X), Sf p.2 * Sg p.2 ∂(μ.prod νn)
        = (n : ℝ) * ∫ x : X, f x * g x ∂μ := by
      have h := integral_fun_snd (μ := μ) (ν := νn) (f := fun rest : Fin n → X => Sf rest * Sg rest)
      rw [probReal_univ, one_smul] at h
      rw [show ∫ p : X × (Fin n → X), Sf p.2 * Sg p.2 ∂(μ.prod νn)
          = ∫ rest : Fin n → X, Sf rest * Sg rest ∂νn from h]
      simpa [Sf, Sg, νn] using ih
    rw [h11, h12, h21, h22]
    push_cast
    ring

/-- `∫ (∑ f)^2 (∑ C) = n ∫ f² C` when both `f` and `C` have mean zero. -/
lemma sun_iid_sum_sq_mul_sum (f C : X → ℝ) (hf : Measurable f) (hC : Measurable C)
    {Lf LC : ℝ} (hLf0 : 0 ≤ Lf) (hLC0 : 0 ≤ LC)
    (hLf : ∀ x, |f x| ≤ Lf) (hLCb : ∀ x, |C x| ≤ LC)
    (hfcent : ∫ x : X, f x ∂μ = 0) (hCcent : ∫ x : X, C x ∂μ = 0) :
    ∀ n : ℕ,
      ∫ Z : Fin n → X, (∑ i : Fin n, f (Z i)) ^ 2 * (∑ i : Fin n, C (Z i))
          ∂(Measure.pi fun _ : Fin n => μ)
        = (n : ℝ) * ∫ x : X, (f x) ^ 2 * C x ∂μ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let νn : Measure (Fin n → X) := Measure.pi fun _ : Fin n => μ
    let Sf : (Fin n → X) → ℝ := fun rest => ∑ i : Fin n, f (rest i)
    let SC : (Fin n → X) → ℝ := fun rest => ∑ i : Fin n, C (rest i)
    have hSf_meas : Measurable Sf :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hSC_meas : Measurable SC :=
      Finset.measurable_sum _ (fun i _ => hC.comp (measurable_pi_apply i))
    have hSf_bd : ∀ rest : Fin n → X, |Sf rest| ≤ (n : ℝ) * Lf := by
      intro rest
      calc |Sf rest| ≤ ∑ i : Fin n, |f (rest i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, Lf := Finset.sum_le_sum (fun i _ => hLf _)
        _ = (n : ℝ) * Lf := by simp
    have hSC_bd : ∀ rest : Fin n → X, |SC rest| ≤ (n : ℝ) * LC := by
      intro rest
      calc |SC rest| ≤ ∑ i : Fin n, |C (rest i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, LC := Finset.sum_le_sum (fun i _ => hLCb _)
        _ = (n : ℝ) * LC := by simp
    have hsumf_meas : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i)) :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hsumf_bd : ∀ Z : Fin (n + 1) → X, |∑ i : Fin (n + 1), f (Z i)| ≤ ((n + 1 : ℕ) : ℝ) * Lf := by
      intro Z
      calc |∑ i : Fin (n + 1), f (Z i)| ≤ ∑ i : Fin (n + 1), |f (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), Lf := Finset.sum_le_sum (fun i _ => hLf _)
        _ = ((n + 1 : ℕ) : ℝ) * Lf := by simp
    have hsumC_meas : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), C (Z i)) :=
      Finset.measurable_sum _ (fun i _ => hC.comp (measurable_pi_apply i))
    have hsumC_bd : ∀ Z : Fin (n + 1) → X, |∑ i : Fin (n + 1), C (Z i)| ≤ ((n + 1 : ℕ) : ℝ) * LC := by
      intro Z
      calc |∑ i : Fin (n + 1), C (Z i)| ≤ ∑ i : Fin (n + 1), |C (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), LC := Finset.sum_le_sum (fun i _ => hLCb _)
        _ = ((n + 1 : ℕ) : ℝ) * LC := by simp
    have hFint : Integrable (fun Z : Fin (n + 1) → X =>
        (∑ i : Fin (n + 1), f (Z i)) ^ 2 * (∑ i : Fin (n + 1), C (Z i)))
        (Measure.pi fun _ : Fin (n + 1) => μ) :=
      sun_integrable_mul_bounded (A := (((n + 1 : ℕ) : ℝ) * Lf) ^ 2)
        (B := ((n + 1 : ℕ) : ℝ) * LC)
        (hsumf_meas.pow_const 2) hsumC_meas
        (by positivity) (by positivity)
        (fun Z => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hsumf_bd Z) 2)
        hsumC_bd
    rw [peel_integral n _ hFint]
    have hsplit : ∀ p : X × (Fin n → X),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) ^ 2 *
          (∑ i : Fin (n + 1), C (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) =
        (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
          2 * (f p.1 * C p.1) * Sf p.2 + 2 * (f p.1 * Sf p.2) * SC p.2 +
          (f p.1) ^ 2 * SC p.2 + (f p.1) ^ 2 * C p.1 := by
      intro p
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (f p.1 + Sf p.2) ^ 2 * (C p.1 + SC p.2) = _
      ring
    simp_rw [hsplit]
    -- the six terms are products of two bounded measurable functions
    have hSf2 : Measurable (fun p : X × (Fin n → X) => Sf p.2) := hSf_meas.comp measurable_snd
    have hSC2 : Measurable (fun p : X × (Fin n → X) => SC p.2) := hSC_meas.comp measurable_snd
    have hf1 : Measurable (fun p : X × (Fin n → X) => f p.1) := hf.comp measurable_fst
    have hC1 : Measurable (fun p : X × (Fin n → X) => C p.1) := hC.comp measurable_fst
    have hm1 : Integrable (fun p : X × (Fin n → X) => (Sf p.2) ^ 2 * SC p.2) (μ.prod νn) :=
      sun_integrable_mul_bounded (A := ((n : ℝ) * Lf) ^ 2) (B := (n : ℝ) * LC)
        (hSf2.pow_const 2) hSC2 (by positivity) (by positivity)
        (fun p => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hSf_bd p.2) 2)
        (fun p => hSC_bd p.2)
    have hm2 : Integrable (fun p : X × (Fin n → X) => C p.1 * (Sf p.2) ^ 2) (μ.prod νn) :=
      sun_integrable_mul_bounded (A := LC) (B := ((n : ℝ) * Lf) ^ 2)
        hC1 (hSf2.pow_const 2) hLC0 (by positivity)
        (fun p => hLCb p.1)
        (fun p => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hSf_bd p.2) 2)
    have hb3a : Measurable (fun p : X × (Fin n → X) => 2 * (f p.1 * C p.1)) :=
      measurable_const.mul (hf1.mul hC1)
    have hb3 : ∀ p : X × (Fin n → X), |2 * (f p.1 * C p.1)| ≤ 2 * (Lf * LC) := by
      intro p
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have h1 : |f p.1| ≤ Lf := hLf p.1
      have h2 : |C p.1| ≤ LC := hLCb p.1
      have h12 : |f p.1| * |C p.1| ≤ Lf * LC :=
        mul_le_mul h1 h2 (abs_nonneg _) hLf0
      nlinarith [h12]
    have hm3 : Integrable (fun p : X × (Fin n → X) => 2 * (f p.1 * C p.1) * Sf p.2) (μ.prod νn) :=
      sun_integrable_mul_bounded (A := 2 * (Lf * LC)) (B := (n : ℝ) * Lf)
        hb3a hSf2 (by positivity) (by positivity) hb3 (fun p => hSf_bd p.2)
    have hb4a : Measurable (fun p : X × (Fin n → X) => 2 * f p.1) := measurable_const.mul hf1
    have hb4 : ∀ p : X × (Fin n → X), |2 * f p.1| ≤ 2 * Lf := by
      intro p
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [hLf p.1]
    have hb4b : ∀ p : X × (Fin n → X), |Sf p.2 * SC p.2| ≤ ((n : ℝ) * Lf) * ((n : ℝ) * LC) := by
      intro p
      rw [abs_mul]
      exact mul_le_mul (hSf_bd p.2) (hSC_bd p.2) (abs_nonneg _) (by positivity)
    have hm4 : Integrable (fun p : X × (Fin n → X) => 2 * (f p.1 * Sf p.2) * SC p.2) (μ.prod νn) := by
      have h : Integrable (fun p : X × (Fin n → X) =>
          (2 * f p.1) * (Sf p.2 * SC p.2)) (μ.prod νn) :=
        sun_integrable_mul_bounded (ν := μ.prod νn)
          (A := 2 * Lf) (B := ((n : ℝ) * Lf) * ((n : ℝ) * LC))
          hb4a (by exact hSf2.mul hSC2) (by positivity) (by positivity) hb4 hb4b
      have hfun : (fun p : X × (Fin n → X) => 2 * (f p.1 * Sf p.2) * SC p.2) =
          fun p => (2 * f p.1) * (Sf p.2 * SC p.2) := by
        funext p; ring
      rw [hfun]
      exact h
    have hm5 : Integrable (fun p : X × (Fin n → X) => (f p.1) ^ 2 * SC p.2) (μ.prod νn) :=
      sun_integrable_mul_bounded (A := Lf ^ 2) (B := (n : ℝ) * LC)
        (hf1.pow_const 2) hSC2 (by positivity) (by positivity)
        (fun p => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hLf p.1) 2)
        (fun p => hSC_bd p.2)
    have hm6 : Integrable (fun p : X × (Fin n → X) => (f p.1) ^ 2 * C p.1) (μ.prod νn) :=
      sun_integrable_mul_bounded (A := Lf ^ 2) (B := LC)
        (hf1.pow_const 2) hC1 (by positivity) (by positivity)
        (fun p => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hLf p.1) 2)
        (fun p => hLCb p.1)
    have hm12 : Integrable (fun p : X × (Fin n → X) =>
        (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2) (μ.prod νn) :=
      hm1.add hm2
    have hm123 : Integrable (fun p : X × (Fin n → X) =>
        (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
          2 * (f p.1 * C p.1) * Sf p.2) (μ.prod νn) :=
      hm12.add hm3
    have hm1234 : Integrable (fun p : X × (Fin n → X) =>
        (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
          2 * (f p.1 * C p.1) * Sf p.2 + 2 * (f p.1 * Sf p.2) * SC p.2) (μ.prod νn) :=
      hm123.add hm4
    have hm12345 : Integrable (fun p : X × (Fin n → X) =>
        (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
          2 * (f p.1 * C p.1) * Sf p.2 + 2 * (f p.1 * Sf p.2) * SC p.2 +
          (f p.1) ^ 2 * SC p.2) (μ.prod νn) :=
      hm1234.add hm5
    rw [integral_add (f := fun p : X × (Fin n → X) =>
          (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
            2 * (f p.1 * C p.1) * Sf p.2 + 2 * (f p.1 * Sf p.2) * SC p.2 +
            (f p.1) ^ 2 * SC p.2)
        (g := fun p : X × (Fin n → X) => (f p.1) ^ 2 * C p.1) hm12345 hm6,
      integral_add (f := fun p : X × (Fin n → X) =>
          (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
            2 * (f p.1 * C p.1) * Sf p.2 + 2 * (f p.1 * Sf p.2) * SC p.2)
        (g := fun p : X × (Fin n → X) => (f p.1) ^ 2 * SC p.2) hm1234 hm5,
      integral_add (f := fun p : X × (Fin n → X) =>
          (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2 +
            2 * (f p.1 * C p.1) * Sf p.2)
        (g := fun p : X × (Fin n → X) => 2 * (f p.1 * Sf p.2) * SC p.2) hm123 hm4,
      integral_add (f := fun p : X × (Fin n → X) =>
          (Sf p.2) ^ 2 * SC p.2 + C p.1 * (Sf p.2) ^ 2)
        (g := fun p : X × (Fin n → X) => 2 * (f p.1 * C p.1) * Sf p.2) hm12 hm3,
      integral_add (f := fun p : X × (Fin n → X) => (Sf p.2) ^ 2 * SC p.2)
        (g := fun p : X × (Fin n → X) => C p.1 * (Sf p.2) ^ 2) hm1 hm2]
    have hI1 : ∫ p : X × (Fin n → X), (Sf p.2) ^ 2 * SC p.2 ∂(μ.prod νn)
        = (n : ℝ) * ∫ x : X, (f x) ^ 2 * C x ∂μ := by
      have h := integral_fun_snd (μ := μ) (ν := νn)
        (f := fun rest : Fin n → X => (Sf rest) ^ 2 * SC rest)
      rw [probReal_univ, one_smul] at h
      rw [show ∫ p : X × (Fin n → X), (Sf p.2) ^ 2 * SC p.2 ∂(μ.prod νn)
          = ∫ rest : Fin n → X, (Sf rest) ^ 2 * SC rest ∂νn from h]
      simpa [Sf, SC, νn] using ih
    have hI2 : ∫ p : X × (Fin n → X), C p.1 * (Sf p.2) ^ 2 ∂(μ.prod νn) = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := νn)
        (fun x => C x) (fun rest => (Sf rest) ^ 2)
      rw [show ∫ p : X × (Fin n → X), C p.1 * (Sf p.2) ^ 2 ∂(μ.prod νn)
          = (∫ x : X, C x ∂μ) * ∫ rest : Fin n → X, (Sf rest) ^ 2 ∂νn from h]
      rw [hCcent, zero_mul]
    have hI3 : ∫ p : X × (Fin n → X), 2 * (f p.1 * C p.1) * Sf p.2 ∂(μ.prod νn) = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := νn)
        (fun x => 2 * (f x * C x)) (fun rest => Sf rest)
      rw [show ∫ p : X × (Fin n → X), 2 * (f p.1 * C p.1) * Sf p.2 ∂(μ.prod νn)
          = (∫ x : X, 2 * (f x * C x) ∂μ) * ∫ rest : Fin n → X, Sf rest ∂νn from h]
      have hzero : ∫ rest : Fin n → X, Sf rest ∂νn = 0 := by
        have := iid_sum_first (μ := μ) f hf hLf0 hLf hfcent n
        simpa [Sf, νn] using this
      rw [hzero, mul_zero]
    have hI4 : ∫ p : X × (Fin n → X), 2 * (f p.1 * Sf p.2) * SC p.2 ∂(μ.prod νn) = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := νn)
        (fun x => f x) (fun rest => 2 * Sf rest * SC rest)
      have hfun : (fun p : X × (Fin n → X) => 2 * (f p.1 * Sf p.2) * SC p.2) =
          fun p => f p.1 * (2 * Sf p.2 * SC p.2) := by funext p; ring
      rw [hfun, show ∫ p : X × (Fin n → X), f p.1 * (2 * Sf p.2 * SC p.2) ∂(μ.prod νn)
          = (∫ x : X, f x ∂μ) * ∫ rest : Fin n → X, 2 * Sf rest * SC rest ∂νn from h]
      rw [hfcent, zero_mul]
    have hI5 : ∫ p : X × (Fin n → X), (f p.1) ^ 2 * SC p.2 ∂(μ.prod νn) = 0 := by
      have h := integral_prod_mul (μ := μ) (ν := νn)
        (fun x => (f x) ^ 2) (fun rest => SC rest)
      rw [show ∫ p : X × (Fin n → X), (f p.1) ^ 2 * SC p.2 ∂(μ.prod νn)
          = (∫ x : X, (f x) ^ 2 ∂μ) * ∫ rest : Fin n → X, SC rest ∂νn from h]
      have hzero : ∫ rest : Fin n → X, SC rest ∂νn = 0 := by
        have := iid_sum_first (μ := μ) C hC hLC0 hLCb hCcent n
        simpa [SC, νn] using this
      rw [hzero, mul_zero]
    have hI6 : ∫ p : X × (Fin n → X), (f p.1) ^ 2 * C p.1 ∂(μ.prod νn)
        = ∫ x : X, (f x) ^ 2 * C x ∂μ := by
      have h := integral_prod_mul (μ := μ) (ν := νn)
        (fun x => (f x) ^ 2 * C x) (fun _ => (1 : ℝ))
      simpa [νn] using h
    rw [hI1, hI2, hI3, hI4, hI5, hI6]
    push_cast
    ring

end IidSums

end RieszChaos.ProofsB.SoftUniform
