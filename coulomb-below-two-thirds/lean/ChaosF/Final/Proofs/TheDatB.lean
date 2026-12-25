module

public import ChaosF.Final.Proofs.TheDatA
public import ChaosF.Final.Proofs.ThpTail
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The thermal datum, part B: normalisation, decay, tail class, log-derivatives

* `the_thermalWeight`, `the_datum` (moved from `TheExample`, statements unchanged);
* `the_integrable_exp_rate`: `exp(-c‖z‖)` is integrable on the phase space (rational weight `(1+‖z‖)^{-7}`);
* `the_datum_facts`, `thp_datum_tail`: the statements of `TheExample`, proved from `the_w_decay`;
* `the_datum_log`: `log g + γ|v|²/2 = -√(1+|x|²) + ψ - log Z` has bounded derivatives of order `≥ 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- `exp(-√(1+|x|²) - γ|v|²/2 + ψ(x,v))` (not normalised); copy of `thermalWeight` in `Further.lean`. -/
noncomputable def the_thermalWeight (γ : ℝ) (ψ : Phase → ℝ) (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1 + ‖z.1‖ ^ 2) - γ * ‖z.2‖ ^ 2 / 2 + ψ z)

/-- The normalised datum `g`. -/
noncomputable def the_datum (γ : ℝ) (ψ : Phase → ℝ) : Phase → ℝ :=
  fun z => (∫ w, the_thermalWeight γ ψ w)⁻¹ * the_thermalWeight γ ψ z

theorem the_thermalWeight_eq (γ : ℝ) (ψ : Phase → ℝ) : the_thermalWeight γ ψ = Real.exp ∘ the_w γ ψ :=
  rfl

theorem the_w_contDiff (γ : ℝ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (the_w γ ψ) :=
  ((the_sX_contDiff.neg).sub (the_q_contDiff γ)).add hψ

/-- `e^{-c|v|}` is integrable on `ℝ³` (copy of `integrable_exp_neg_const_mul_norm`). -/
theorem the_integrable_exp_pos {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) (volume : Measure Pos) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos) (f := fun r => Real.exp (-(c * r)))]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := c) (by norm_num) one_pos hc
  simp only [finrank_euclideanSpace_fin]
  refine (this.congr_fun (fun x hx => ?_) measurableSet_Ioi)
  simp [mul_comm]

/-- `exp(-c‖z‖)` is integrable on the phase space (product of two Gaussian-type tails). -/
theorem the_integrable_exp_rate (c : ℝ) (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp (-c * ‖z‖)) := by
  have h1 := the_integrable_exp_pos (half_pos hc)
  have hP : Integrable (fun z : Phase => Real.exp (-(c / 2 * ‖z.1‖)) * Real.exp (-(c / 2 * ‖z.2‖))) :=
    Integrable.mul_prod h1 h1
  refine hP.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hn : (‖z.1‖ + ‖z.2‖) / 2 ≤ ‖z‖ := by
    rw [Prod.norm_def]
    linarith [le_max_left ‖z.1‖ ‖z.2‖, le_max_right ‖z.1‖ ‖z.2‖]
  have := mul_le_mul_of_nonneg_left hn hc.le
  linarith

theorem the_thermalWeight_pos (γ : ℝ) (ψ : Phase → ℝ) (z : Phase) : 0 < the_thermalWeight γ ψ z :=
  Real.exp_pos _

theorem the_thermalWeight_integrable (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    Integrable (the_thermalWeight γ ψ) := by
  obtain ⟨C0, hC0⟩ := the_w_decay γ hγ ψ hψ hψ' 0
  have hr := (the_integrable_exp_rate (1 / 4) (by norm_num)).const_mul C0
  have hc : Continuous (the_thermalWeight γ ψ) :=
    Real.continuous_exp.comp (the_w_contDiff γ ψ hψ).continuous
  refine hr.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have := hC0 0 le_rfl z
  rw [norm_iteratedFDeriv_zero] at this
  calc ‖the_thermalWeight γ ψ z‖ = ‖(Real.exp ∘ the_w γ ψ) z‖ := rfl
    _ ≤ _ := this

theorem the_Z_pos (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    0 < ∫ w, the_thermalWeight γ ψ w := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (the_thermalWeight_pos γ ψ z).le)
    (the_thermalWeight_integrable γ hγ ψ hψ hψ')]
  have hs : Function.support (the_thermalWeight γ ψ) = univ := by
    ext z
    simp [Function.mem_support, (the_thermalWeight_pos γ ψ z).ne']
  rw [hs]
  exact isOpen_univ.measure_pos volume univ_nonempty

/-- Pointwise decay of the normalised datum and its derivatives up to order `m`, with rate `1/4`. -/
theorem the_datum_decay (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) (m : ℕ) :
    ∃ C : ℝ, ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (the_datum γ ψ) z‖ ≤ C * Real.exp (-(1 / 4) * ‖z‖) := by
  have hZ := the_Z_pos γ hγ ψ hψ hψ'
  have hfun : the_datum γ ψ = (∫ w, the_thermalWeight γ ψ w)⁻¹ • (Real.exp ∘ the_w γ ψ) :=
    funext fun z => rfl
  obtain ⟨C0, hC0⟩ := the_w_decay γ hγ ψ hψ hψ' m
  refine ⟨|(∫ w, the_thermalWeight γ ψ w)⁻¹| * C0, fun j hj z => ?_⟩
  have hcont : ContDiffAt ℝ (j : ℕ∞ω) (Real.exp ∘ the_w γ ψ) z :=
    ((Real.contDiff_exp.comp (the_w_contDiff γ ψ hψ)).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [hfun, iteratedFDeriv_const_smul_apply hcont, norm_smul, Real.norm_eq_abs]
  calc |(∫ w, the_thermalWeight γ ψ w)⁻¹| * ‖iteratedFDeriv ℝ j (Real.exp ∘ the_w γ ψ) z‖
      ≤ |(∫ w, the_thermalWeight γ ψ w)⁻¹| * (C0 * Real.exp (-(1 / 4) * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (hC0 j hj z) (abs_nonneg _)
    _ = |(∫ w, the_thermalWeight γ ψ w)⁻¹| * C0 * Real.exp (-(1 / 4) * ‖z‖) := by ring

theorem the_datum_facts (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ContDiff ℝ ∞ (the_datum γ ψ) ∧ (∀ z, 0 < the_datum γ ψ z) ∧
      ∀ m : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ j ≤ m, ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (the_datum γ ψ) z‖ ≤ C * expW c z := by
  have hZ := the_Z_pos γ hγ ψ hψ hψ'
  have hfun : the_datum γ ψ = (∫ w, the_thermalWeight γ ψ w)⁻¹ • (Real.exp ∘ the_w γ ψ) :=
    funext fun z => rfl
  refine ⟨?_, fun z => mul_pos (inv_pos.2 hZ) (Real.exp_pos _), fun m => ?_⟩
  · rw [hfun]
    exact ContDiff.const_smul ((∫ w, the_thermalWeight γ ψ w)⁻¹) (Real.contDiff_exp.comp (the_w_contDiff γ ψ hψ))
  · obtain ⟨C, hC⟩ := the_datum_decay γ hγ ψ hψ hψ' m
    exact ⟨C, 1 / 4, by norm_num, fun j hj z => hC j hj z⟩

theorem the_datum_integral (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∫ z, the_datum γ ψ z = 1 := by
  have hZ := the_Z_pos γ hγ ψ hψ hψ'
  show ∫ z, (∫ w, the_thermalWeight γ ψ w)⁻¹ * the_thermalWeight γ ψ z = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hZ.ne'

theorem thp_datum_tail (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∃ c A G : ℝ, CoulombCutoff.Thp.TheTail c A G (the_datum γ ψ) := by
  obtain ⟨hsm, hpos, -⟩ := the_datum_facts γ hγ ψ hψ hψ'
  obtain ⟨Cg, hCg⟩ := the_datum_decay γ hγ ψ hψ hψ' 2
  have hCg0 : 0 ≤ Cg := by
    have h := hCg 0 (by norm_num) 0
    rw [norm_iteratedFDeriv_zero, norm_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hg0 : ∀ z, the_datum γ ψ z ≤ Cg * Real.exp (-(1 / 4) * ‖z‖) := fun z => by
    have := hCg 0 (by norm_num) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hpos z).le] at this
  have htail : ∀ j ≤ 2, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (the_datum γ ψ) z‖ ≤ Cg * Real.exp (-(1 / 8 * ‖z.2‖)) := by
    intro j hj z
    refine (hCg j hj z).trans (mul_le_mul_of_nonneg_left ?_ hCg0)
    apply Real.exp_le_exp.2
    linarith [norm_snd_le z, norm_nonneg z]
  have hcont : Continuous (fun z : Phase => Real.exp (1 / 8 * ‖z.2‖) * the_datum γ ψ z) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)).mul hsm.continuous
  refine ⟨1 / 8, max Cg (∫ z, Real.exp (1 / 8 * ‖z.2‖) * the_datum γ ψ z), Cg, ?_⟩
  exact
    { c_pos := by norm_num
      pos := hpos
      contDiff := hsm.of_le (by norm_num)
      integrable := (the_thermalWeight_integrable γ hγ ψ hψ hψ').const_mul _
      integral_eq_one := the_datum_integral γ hγ ψ hψ hψ'
      exp_integrable := by
        refine ((the_integrable_exp_rate (1 / 8) (by norm_num)).const_mul Cg).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpos z).le)]
        calc Real.exp (1 / 8 * ‖z.2‖) * the_datum γ ψ z
            ≤ Real.exp (1 / 8 * ‖z.2‖) * (Cg * Real.exp (-(1 / 4) * ‖z‖)) :=
              mul_le_mul_of_nonneg_left (hg0 z) (Real.exp_pos _).le
          _ = Cg * Real.exp (1 / 8 * ‖z.2‖ + -(1 / 4) * ‖z‖) := by rw [Real.exp_add]; ring
          _ ≤ Cg * Real.exp (-(1 / 8) * ‖z‖) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [norm_snd_le z])) hCg0
      exp_moment_le := le_max_right _ _
      le_exp := fun z => by
        calc the_datum γ ψ z ≤ Cg * Real.exp (-(1 / 4) * ‖z‖) := hg0 z
          _ ≤ Cg * Real.exp (-(1 / 8 * ‖z.2‖)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [norm_snd_le z, norm_nonneg z])) hCg0
          _ ≤ max Cg (∫ z, Real.exp (1 / 8 * ‖z.2‖) * the_datum γ ψ z) * Real.exp (-(1 / 8 * ‖z.2‖)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      grad_le := fun z => by
        rw [← norm_iteratedFDeriv_one]
        exact htail 1 (by norm_num) z
      hess_le := fun z => htail 2 le_rfl z
      grad_integrable := by
        refine ((the_integrable_exp_rate (1 / 4) (by norm_num)).const_mul Cg).mono'
          (hsm.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
        rw [norm_norm, ← norm_iteratedFDeriv_one]
        exact hCg 1 (by norm_num) z }

/-- The log-density of the datum, shifted by `γ|v|²/2`: `log g + γ|v|²/2 = -√(1+|x|²) + ψ - log Z`, so its
derivatives of order `1 ≤ j ≤ 4` are bounded (this is the hypothesis `hg` of the thermal score). -/
theorem the_datum_log (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ B : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (the_datum γ ψ w) + γ / 2 * ‖w.2‖ ^ 2) z‖ ≤ B := by
  intro j hj _
  have hZ := the_Z_pos γ hγ ψ hψ hψ'
  have hfun : (fun w : Phase => Real.log (the_datum γ ψ w) + γ / 2 * ‖w.2‖ ^ 2)
      = (fun w : Phase => (-the_sX w + ψ w) + -Real.log (∫ x, the_thermalWeight γ ψ x)) := by
    funext w
    have e : Real.log (the_datum γ ψ w)
        = -Real.log (∫ x, the_thermalWeight γ ψ x)
          + (-Real.sqrt (1 + ‖w.1‖ ^ 2) - γ * ‖w.2‖ ^ 2 / 2 + ψ w) := by
      show Real.log ((∫ x, the_thermalWeight γ ψ x)⁻¹
        * Real.exp (-Real.sqrt (1 + ‖w.1‖ ^ 2) - γ * ‖w.2‖ ^ 2 / 2 + ψ w)) = _
      rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    rw [e]
    simp only [the_sX]
    ring
  rw [hfun]
  have hshift : ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => -the_sX w + ψ w + -Real.log (∫ x, the_thermalWeight γ ψ x)) z‖
        = ‖iteratedFDeriv ℝ j (fun w : Phase => -the_sX w + ψ w) z‖ := fun z =>
    congrArg norm (iteratedFDeriv_add_const_apply (f := fun w : Phase => -the_sX w + ψ w) hj _)
  obtain ⟨Cs, hCs⟩ := the_sX_iteratedFDeriv_bound j hj
  obtain ⟨Bψ, hBψ⟩ := hψ' j
  refine ⟨|Cs| + |Bψ|, fun z => ?_⟩
  rw [hshift z]
  have h := the_iter_add_le j (fun z => -the_sX z) ψ (the_sX_contDiff.neg) hψ z
  have hneg : ‖iteratedFDeriv ℝ j (fun z => -the_sX z) z‖ = ‖iteratedFDeriv ℝ j the_sX z‖ := by
    have e : (fun z => -the_sX z) = -the_sX := rfl
    rw [e, iteratedFDeriv_neg_apply, norm_neg]
  rw [hneg] at h
  have h' : ‖iteratedFDeriv ℝ j ((fun z => -the_sX z) + ψ) z‖ ≤ ‖iteratedFDeriv ℝ j (fun z => -the_sX z) z‖ + ‖iteratedFDeriv ℝ j ψ z‖ := by
    exact the_iter_add_le j (fun z => -the_sX z) ψ (the_sX_contDiff.neg) hψ z
  have h2 : ‖iteratedFDeriv ℝ j (fun w : Phase => -the_sX w + ψ w) z‖
      = ‖iteratedFDeriv ℝ j ((fun z => -the_sX z) + ψ) z‖ := rfl
  rw [h2]
  linarith [le_abs_self Cs, le_abs_self Bψ, hCs z, hBψ z, hneg, h']

end ChaosF.Proofs
