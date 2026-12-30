module

public import RieszChaos.ProofsB.SoftReverse.RvsLindMoment
public import RieszChaos.ProofsB.SoftReverse.RvsLindTaylor
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Finset

namespace RieszChaos.ProofsB

/-- Multilinear expansion of `B (fun _ => v)` in the standard basis of `Fin s → ℝ`. -/
lemma rvs_multi_expand {s k : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin s → ℝ) ℝ) (v : Fin s → ℝ) :
    B (fun _ => v) = ∑ r : Fin k → Fin s, (∏ i, v (r i)) * B (fun i => Pi.single (r i) 1) := by
  calc B (fun _ => v)
      = B (fun _ => ∑ j, v j • (Pi.single (M := fun _ => ℝ) j 1 : Fin s → ℝ)) :=
        congrArg B (funext fun _ => pi_eq_sum_univ' v)
    _ = ∑ r : Fin k → Fin s, B (fun i => v (r i) • (Pi.single (M := fun _ => ℝ) (r i) 1 : Fin s → ℝ)) :=
        B.map_sum _
    _ = ∑ r : Fin k → Fin s, (∏ i, v (r i)) * B (fun i => Pi.single (r i) 1) :=
        Finset.sum_congr rfl fun r _ => by
          rw [B.map_smul_univ (fun i => v (r i)) (fun i => (Pi.single (M := fun _ => ℝ) (r i) 1 : Fin s → ℝ))]
          rfl

/-- `(∑ f)³ ≤ (card + 1)² ∑ f³` for nonnegative `f`. -/
lemma rvs_sum_pow3_le {ι : Type*} (F : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ F, f i) ^ 3 ≤ ((F.card : ℝ) + 1) ^ 2 * ∑ i ∈ F, f i ^ 3 := by
  have hsum3 : 0 ≤ ∑ i ∈ F, f i ^ 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hf i) 3
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hc0 : (0 : ℝ) < (F.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
      positivity
    have hp : (∑ i ∈ F, f i) ^ 3 / (F.card : ℝ) ^ 2 ≤ ∑ i ∈ F, f i ^ 3 :=
      pow_sum_div_card_le_sum_pow (fun i _ => hf i) 2
    rw [div_le_iff₀ hc0] at hp
    have hc : (F.card : ℝ) ^ 2 ≤ ((F.card : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (∑ i ∈ F, f i) ^ 3 ≤ (∑ i ∈ F, f i ^ 3) * (F.card : ℝ) ^ 2 := hp
      _ = (F.card : ℝ) ^ 2 * ∑ i ∈ F, f i ^ 3 := mul_comm _ _
      _ ≤ ((F.card : ℝ) + 1) ^ 2 * ∑ i ∈ F, f i ^ 3 := mul_le_mul_of_nonneg_right hc hsum3

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear part of the expansion: `Dφ(a)` applied to `(⟪b r, y⟫)_r`. -/
noncomputable def rvsT1 (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) (y : E) : ℝ :=
  ∑ r : Fin 1 → Fin s, (∏ i, inner ℝ (b (r i)) y)
    * iteratedFDeriv ℝ 1 φ a (fun i => Pi.single (r i) 1)

/-- Quadratic part of the expansion: `D²φ(a)((⟪b r,y⟫)_r, (⟪b r,y⟫)_r)`. -/
noncomputable def rvsT2 (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) (y : E) : ℝ :=
  ∑ r : Fin 2 → Fin s, (∏ i, inner ℝ (b (r i)) y)
    * iteratedFDeriv ℝ 2 φ a (fun i => Pi.single (r i) 1)

/-- Remainder after the second-order Taylor expansion along `y ↦ a + (⟪b r,y⟫)_r`. -/
noncomputable def rvsRf (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) (y : E) : ℝ :=
  φ (fun r => a r + inner ℝ (b r) y) - φ a - rvsT1 φ a b y - (1 / 2 : ℝ) * rvsT2 φ a b y

lemma rvsT1_eq (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) (y : E) :
    iteratedFDeriv ℝ 1 φ a (fun _ => fun r => inner ℝ (b r) y) = rvsT1 φ a b y :=
  rvs_multi_expand _ _

lemma rvsT2_eq (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) (y : E) :
    iteratedFDeriv ℝ 2 φ a (fun _ => fun r => inner ℝ (b r) y) = rvsT2 φ a b y :=
  rvs_multi_expand _ _

lemma rvs_inner_meas (c : E) : Measurable (fun y : E => inner ℝ c y) :=
  (continuous_const.inner continuous_id).measurable

lemma rvsT1_meas (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) :
    Measurable (rvsT1 φ a b) := by
  unfold rvsT1
  refine Finset.measurable_sum _ fun r _ => ?_
  refine Measurable.mul_const ?_ _
  exact Finset.measurable_prod _ fun i _ => rvs_inner_meas (b (r i))

lemma rvsT2_meas (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E) :
    Measurable (rvsT2 φ a b) := by
  unfold rvsT2
  refine Finset.measurable_sum _ fun r _ => ?_
  refine Measurable.mul_const ?_ _
  exact Finset.measurable_prod _ fun i _ => rvs_inner_meas (b (r i))

lemma rvsT1_int (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E)
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ρ) :
    Integrable (rvsT1 φ a b) ρ := by
  unfold rvsT1
  refine integrable_finsetSum _ fun r _ => ?_
  refine Integrable.mul_const ?_ _
  simp only [Fin.prod_univ_one]
  exact rvs_integrable_of_pow4 (rvs_inner_meas _) (h4 _)

lemma rvsT2_int (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E)
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ρ) :
    Integrable (rvsT2 φ a b) ρ := by
  unfold rvsT2
  refine integrable_finsetSum _ fun r _ => ?_
  refine Integrable.mul_const ?_ _
  simp only [Fin.prod_univ_two]
  have := rvs_integrable_mul (rvs_inner_meas (b (r 0))) (rvs_inner_meas (b (r 1)))
    (h4 _) (h4 _) (a := 1) (b := 1) (by norm_num)
  simpa using this

lemma rvsT1_mean (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E)
    (ν ν' : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hm1 : ∀ c : E, ∫ y, inner ℝ c y ∂ν = ∫ y, inner ℝ c y ∂ν')
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ν)
    (h4' : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ν') :
    ∫ y, rvsT1 φ a b y ∂ν = ∫ y, rvsT1 φ a b y ∂ν' := by
  unfold rvsT1
  rw [integral_finsetSum _ fun r _ => ?_, integral_finsetSum _ fun r _ => ?_]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.prod_univ_one]
    rw [integral_mul_const, integral_mul_const, hm1 (b (r 0))]
  · refine Integrable.mul_const ?_ _
    simp only [Fin.prod_univ_one]
    exact rvs_integrable_of_pow4 (rvs_inner_meas _) (h4' _)
  · refine Integrable.mul_const ?_ _
    simp only [Fin.prod_univ_one]
    exact rvs_integrable_of_pow4 (rvs_inner_meas _) (h4 _)

lemma rvsT2_mean (φ : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (b : Fin s → E)
    (ν ν' : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hm2 : ∀ c d : E, ∫ y, inner ℝ c y * inner ℝ d y ∂ν = ∫ y, inner ℝ c y * inner ℝ d y ∂ν')
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ν)
    (h4' : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ν') :
    ∫ y, rvsT2 φ a b y ∂ν = ∫ y, rvsT2 φ a b y ∂ν' := by
  unfold rvsT2
  rw [integral_finsetSum _ fun r _ => ?_, integral_finsetSum _ fun r _ => ?_]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.prod_univ_two]
    rw [integral_mul_const, integral_mul_const, hm2 (b (r 0)) (b (r 1))]
  · refine Integrable.mul_const ?_ _
    simp only [Fin.prod_univ_two]
    have := rvs_integrable_mul (rvs_inner_meas (b (r 0))) (rvs_inner_meas (b (r 1)))
      (h4' _) (h4' _) (a := 1) (b := 1) (by norm_num)
    simpa using this
  · refine Integrable.mul_const ?_ _
    simp only [Fin.prod_univ_two]
    have := rvs_integrable_mul (rvs_inner_meas (b (r 0))) (rvs_inner_meas (b (r 1)))
      (h4 _) (h4 _) (a := 1) (b := 1) (by norm_num)
    simpa using this

/-- Integrability of `(∑_r |⟪b r,y⟫|)³` under a probability measure with finite fourth moments. -/
lemma rvs_sumabs_int (b : Fin s → E) (ρ : Measure E) [IsProbabilityMeasure ρ]
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ρ) :
    Integrable (fun y => (∑ r, |inner ℝ (b r) y|) ^ 3) ρ := by
  have hcub : ∀ r, Integrable (fun y => |inner ℝ (b r) y| ^ 3) ρ := fun r => by
    have := (rvs_integrable_pow (rvs_inner_meas (b r)) (h4 (b r)) (a := 3) (by norm_num)).abs
    simpa [abs_pow] using this
  have hbd : Integrable (fun y => (((Finset.univ : Finset (Fin s)).card : ℝ) + 1) ^ 2 * ∑ r, |inner ℝ (b r) y| ^ 3) ρ :=
    (integrable_finsetSum _ fun r _ => hcub r).const_mul _
  refine hbd.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((Finset.measurable_sum _ fun r _ => continuous_abs.measurable.comp (rvs_inner_meas (b r))).pow_const 3).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun r _ => abs_nonneg _) 3)]
    exact rvs_sum_pow3_le _ _ (fun r => abs_nonneg _)

lemma rvsRf_bound {φ : (Fin s → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) (a : Fin s → ℝ) (b : Fin s → E) (y : E) :
    ‖rvsRf φ a b y‖ ≤ M * (∑ r, |inner ℝ (b r) y|) ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h := rvs_taylor3 hφ hM a (fun r => inner ℝ (b r) y)
  rw [rvsT1_eq, rvsT2_eq] at h
  have hn : ‖(fun r => inner ℝ (b r) y)‖ ≤ ∑ r, |inner ℝ (b r) y| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun r _ => abs_nonneg _)).mpr fun r => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun r => |inner ℝ (b r) y|) (fun r _ => abs_nonneg _)
      (Finset.mem_univ r)
  calc ‖rvsRf φ a b y‖
      ≤ M * ‖(fun r => inner ℝ (b r) y)‖ ^ 3 := h
    _ ≤ M * (∑ r, |inner ℝ (b r) y|) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 3) hM0

lemma rvsRf_int {φ : (Fin s → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) (a : Fin s → ℝ) (b : Fin s → E)
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ρ) :
    Integrable (rvsRf φ a b) ρ := by
  have hcont : Continuous (fun y : E => fun r => a r + inner ℝ (b r) y) :=
    continuous_pi fun r => continuous_const.add (continuous_const.inner continuous_id)
  have hφA : Measurable (fun y : E => φ (fun r => a r + inner ℝ (b r) y)) :=
    hφ.continuous.measurable.comp hcont.measurable
  have hmeas : Measurable (rvsRf φ a b) :=
    ((hφA.sub_const _).sub (rvsT1_meas φ a b)).sub ((rvsT2_meas φ a b).const_mul _)
  exact ((rvs_sumabs_int b ρ h4).const_mul M).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun y => rvsRf_bound hφ hM a b y)

lemma rvs_decomp {φ : (Fin s → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) (a : Fin s → ℝ) (b : Fin s → E)
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ρ) :
    ∫ y, φ (fun r => a r + inner ℝ (b r) y) ∂ρ
      = ∫ y, rvsRf φ a b y ∂ρ
        + (φ a + ∫ y, rvsT1 φ a b y ∂ρ + (1 / 2 : ℝ) * ∫ y, rvsT2 φ a b y ∂ρ) := by
  have hT1i := rvsT1_int φ a b ρ h4
  have hT2i := rvsT2_int φ a b ρ h4
  have hc : Integrable (fun _ : E => φ a) ρ := integrable_const _
  have hR := rvsRf_int hφ hM a b ρ h4
  have hS : Integrable (fun y => φ a + rvsT1 φ a b y + (1 / 2 : ℝ) * rvsT2 φ a b y) ρ :=
    (hc.add hT1i).add (hT2i.const_mul (1 / 2 : ℝ))
  calc ∫ y, φ (fun r => a r + inner ℝ (b r) y) ∂ρ
      = ∫ y, (rvsRf φ a b y + (φ a + rvsT1 φ a b y + (1 / 2 : ℝ) * rvsT2 φ a b y)) ∂ρ :=
        integral_congr_ae (ae_of_all _ fun y => by unfold rvsRf; ring)
    _ = ∫ y, rvsRf φ a b y ∂ρ + ∫ y, (φ a + rvsT1 φ a b y + (1 / 2 : ℝ) * rvsT2 φ a b y) ∂ρ :=
        integral_add hR hS
    _ = _ := by
        congr 1
        have hc1 : Integrable (fun y => φ a + rvsT1 φ a b y) ρ := hc.add hT1i
        have hc2 : Integrable (fun y => (1 / 2 : ℝ) * rvsT2 φ a b y) ρ := hT2i.const_mul _
        rw [integral_add hc1 hc2, integral_add hc hT1i, integral_const_mul]
        simp

/-- One Lindeberg step: replacing `ν` by `ν'` (same first two moments, finite fourth moments)
changes `∫ φ(a + (⟪b r,y⟫)_r)` by at most `M` times the cubic moments. -/
theorem rvs_lind_one (ν ν' : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hm1 : ∀ c : E, ∫ y, inner ℝ c y ∂ν = ∫ y, inner ℝ c y ∂ν')
    (hm2 : ∀ c d : E, ∫ y, inner ℝ c y * inner ℝ d y ∂ν
      = ∫ y, inner ℝ c y * inner ℝ d y ∂ν')
    (h4 : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ν)
    (h4' : ∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ν')
    (φ : (Fin s → ℝ) → ℝ) (hφ : ContDiff ℝ 3 φ) (B : ℝ) (hB : ∀ z, |φ z| ≤ B)
    (M : ℝ) (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) (a : Fin s → ℝ) (b : Fin s → E) :
    |∫ y, φ (fun r => a r + inner ℝ (b r) y) ∂ν - ∫ y, φ (fun r => a r + inner ℝ (b r) y) ∂ν'|
      ≤ M * ∫ y, (∑ r, |inner ℝ (b r) y|) ^ 3 ∂ν
        + M * ∫ y, (∑ r, |inner ℝ (b r) y|) ^ 3 ∂ν' := by
  have hdiff : ∫ y, φ (fun r => a r + inner ℝ (b r) y) ∂ν
      - ∫ y, φ (fun r => a r + inner ℝ (b r) y) ∂ν'
      = ∫ y, rvsRf φ a b y ∂ν - ∫ y, rvsRf φ a b y ∂ν' := by
    rw [rvs_decomp hφ hM a b ν h4, rvs_decomp hφ hM a b ν' h4', rvsT1_mean φ a b ν ν' hm1 h4 h4',
      rvsT2_mean φ a b ν ν' hm2 h4 h4']
    ring
  have hbd : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      (∀ c : E, Integrable (fun y => inner ℝ c y ^ 4) ρ) →
      |∫ y, rvsRf φ a b y ∂ρ| ≤ M * ∫ y, (∑ r, |inner ℝ (b r) y|) ^ 3 ∂ρ := by
    intro ρ _ hρ
    calc |∫ y, rvsRf φ a b y ∂ρ| = ‖∫ y, rvsRf φ a b y ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, M * (∑ r, |inner ℝ (b r) y|) ^ 3 ∂ρ :=
          norm_integral_le_of_norm_le ((rvs_sumabs_int b ρ hρ).const_mul M)
            (ae_of_all _ fun y => rvsRf_bound hφ hM a b y)
      _ = M * ∫ y, (∑ r, |inner ℝ (b r) y|) ^ 3 ∂ρ := integral_const_mul _ _
  rw [hdiff]
  calc |∫ y, rvsRf φ a b y ∂ν - ∫ y, rvsRf φ a b y ∂ν'|
      ≤ |∫ y, rvsRf φ a b y ∂ν| + |∫ y, rvsRf φ a b y ∂ν'| := abs_sub _ _
    _ ≤ _ := add_le_add (hbd ν h4) (hbd ν' h4')

end RieszChaos.ProofsB
