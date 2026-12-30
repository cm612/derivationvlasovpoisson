module

public import RieszChaos.ProofsB.ColourSum
public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace RieszChaos.ProofsB

/-- Separate centring and the section and product moments needed for the
field pair estimate. -/
structure VarSupFieldPair (μ : Measure Phase) (H : Phase → Phase → ℝ) (L : ℝ) : Prop where
  meas : Measurable (Function.uncurry H)
  first : ∀ y, ∫ x, H x y ∂μ = 0
  second : ∀ x, ∫ y, H x y ∂μ = 0
  slice₁ : ∀ y, Integrable (fun x => |H x y| ^ (7/5 : ℝ)) μ
  slice₂ : ∀ x, Integrable (fun y => |H x y| ^ (7/5 : ℝ)) μ
  int : Integrable (fun q : Phase × Phase => |H q.1 q.2| ^ (7/5 : ℝ)) (μ.prod μ)
  bound : (∫ q : Phase × Phase, |H q.1 q.2| ^ (7/5 : ℝ) ∂μ.prod μ) ≤ L ^ (7/5 : ℝ)

/-- The normalized field pair sum has a first moment of order `n^(-1/14)`. -/
theorem varSup_field_pair {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : VarSupFieldPair μ H L)
    {n : ℕ} (hn : 0 < n) :
    (∫⁻ z, ENNReal.ofReal |(n:ℝ)^(-(3/2:ℝ)) * pairSumFin H z| ∂productMeasure μ n) ≤
      ENNReal.ofReal (16 * (n:ℝ)^(-(1/14:ℝ)) * L) := by
  let ν := productMeasure μ n
  let _ : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  let a := (n : ℝ) ^ (-(3/2 : ℝ))
  let b := (4 : ℝ) ^ ((7/5 : ℝ) + 1) * (n : ℝ)^2 * L ^ (7/5 : ℝ)
  let F (z : Config n) := ENNReal.ofReal |pairSumFin H z|
  have hp : 0 ≤ (7/5 : ℝ) := by norm_num
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : Measurable (fun z : Config n => pairSumFin H z) := by
    unfold pairSumFin
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact measurable_const
    · simp only [hij, ite_false]
      have hpair : Measurable (fun z : Config n => (z i, z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact h.meas.comp hpair
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hsum)
  obtain ⟨hi, hbound⟩ := pair_sum_bound_fin (p := (7/5 : ℝ))
    (by norm_num) (by norm_num) h.meas h.first h.second h.slice₁ h.slice₂ h.int n
  have hpbound : (∫ z : Config n, |pairSumFin H z| ^ (7/5 : ℝ) ∂ν) ≤ b :=
    hbound.trans (mul_le_mul_of_nonneg_left h.bound (by positivity))
  have hFp : (∫⁻ z, F z ^ (7/5 : ℝ) ∂ν) ≤ ENNReal.ofReal b := by
    have hpow (z : Config n) : F z ^ (7/5 : ℝ) =
        ENNReal.ofReal (|pairSumFin H z| ^ (7/5 : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (pairSumFin H z)) hp
    simp_rw [hpow]
    have hi' : Integrable (fun z : Config n => |pairSumFin H z| ^ (7/5 : ℝ)) ν := hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi'
      (ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hpbound
  have hconj : (7/5 : ℝ).HolderConjugate (7/2 : ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hF.aemeasurable
    (g := fun _ => 1) aemeasurable_const
  have h₁ : (∫⁻ z, F z ∂ν) ≤ ENNReal.ofReal (b ^ (5/7 : ℝ)) := by
    have hroot := ENNReal.rpow_le_rpow hFp (show 0 ≤ (5/7 : ℝ) by norm_num)
    rw [ENNReal.ofReal_rpow_of_nonneg hb (show 0 ≤ (5/7 : ℝ) by norm_num)] at hroot
    have hre : 1 / (7/5 : ℝ) = 5/7 := by norm_num
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
      hre] at hholder
    exact hholder.trans hroot
  have halg : a * b ^ (5/7 : ℝ) ≤ 16 * (n:ℝ)^(-(1/14:ℝ)) * L := by
    have h4 : (4 : ℝ)^(((7/5 : ℝ) + 1) * (5/7)) ≤ 16 := by
      calc
        _ ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 16 := by norm_num
    have hbpow : b ^ (5/7 : ℝ) =
        (4 : ℝ)^(((7/5 : ℝ) + 1) * (5/7)) * (n : ℝ)^(10/7 : ℝ) * L := by
      dsimp [b]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn'.le, ← Real.rpow_mul hL]
      norm_num
    rw [hbpow]
    calc
      _ = (4 : ℝ)^(((7/5 : ℝ) + 1) * (5/7)) * (a * (n : ℝ)^(10/7 : ℝ)) * L := by ring
      _ = (4 : ℝ)^(((7/5 : ℝ) + 1) * (5/7)) * (n : ℝ)^(-(1/14 : ℝ)) * L := by
        dsimp [a]
        rw [← Real.rpow_add hn']
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) hL
  calc
    _ = ENNReal.ofReal a * ∫⁻ z, F z ∂ν := by
      change (∫⁻ z : Config n, ENNReal.ofReal |a * pairSumFin H z| ∂ν) = _
      simp_rw [abs_mul, abs_of_nonneg ha, ENNReal.ofReal_mul ha]
      exact lintegral_const_mul _ hF
    _ ≤ ENNReal.ofReal (a * b ^ (5/7 : ℝ)) := by
      rw [ENNReal.ofReal_mul ha]
      exact mul_le_mul' le_rfl h₁
    _ ≤ _ := ENNReal.ofReal_le_ofReal halg

end RieszChaos.ProofsB
