module

public import RieszChaos.ProofsB.SignCore.SgeFactor
public import RieszChaos.ProofsB.S5.Local.S5LocalDerivBase

@[expose] public section

open Set Function
open scoped ContDiff

namespace RieszChaos.ProofsB

variable {ι κ P Y : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded linear readout, a positive normalization, and the conversion
to physical phase coordinates give the scaled symbol estimates. -/
theorem sge_factor_scale {U : P → Set (ι × κ → ℝ)} {β b h q : P → ℝ} {M : ℕ}
    {F : P → (ι × κ → ℝ) → Phase} {a : P → Phase → Y} (L : P → Y →L[ℝ] ℝ)
    (hL : ∀ p, ‖L p‖ ≤ 1)
    (hb : ∀ p, 0 < b p) (hh : ∀ p, 0 < h p ∧ h p ≤ 1)
    (hs : ∀ p, b p / h p ≤ 1 ∧ b p / h p ≤ β p)
    (hq : ∀ p, 0 < q p) (ha : ∀ p, ContDiff ℝ ∞ (a p))
    (hJet : ∃ C : ℝ, 0 ≤ C ∧ ∀ p x, x ∈ U p → ∀ j ≤ M+1,
      ‖iteratedFDeriv ℝ j (a p) (unscalePhase (b p) (h p) (F p x))‖ ≤ C * q p) :
    SgeFactorOuter U β M F
      (fun p z => (q p)⁻¹ * L p (a p (unscalePhase (b p) (h p) z))) := by
  let K (p : P) : Phase →L[ℝ] Phase := unscalePhaseCLM (b p) (h p)
  let J (p : P) : Y →L[ℝ] ℝ := (q p)⁻¹ • L p
  have hK (p : P) : ‖K p‖ ≤ b p / h p := norm_unscalePhaseCLM_le (hb p) (hh p).1 (hh p).2
  have hJ (p : P) : ‖J p‖ ≤ (q p)⁻¹ := by
    simp only [J,norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hq p))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hL p) (inv_nonneg.mpr (hq p).le)
  have hfun :
      (fun (p : P) z => (q p)⁻¹ * L p (a p (unscalePhase (b p) (h p) z))) =
        fun p => J p ∘ (a p ∘ K p) := by
    funext p z
    simp [J, K, unscalePhaseCLM_apply]
  rw [hfun]
  obtain ⟨C,hC,hJet⟩ := hJet
  refine ⟨fun p => ?_, C, hC, fun p x hx => ⟨?_, ?_⟩⟩
  · exact (J p).contDiff.comp ((ha p).comp (K p).contDiff)
  · have hj := hJet p x hx 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at hj
    change |J p (a p (K p (F p x)))| ≤ C
    rw [← Real.norm_eq_abs]
    calc
      ‖J p (a p (K p (F p x)))‖ ≤ ‖J p‖ * ‖a p (K p (F p x))‖ := (J p).le_opNorm _
      _ ≤ (q p)⁻¹ * (C * q p) := mul_le_mul (hJ p) (by simpa [K, unscalePhaseCLM_apply] using hj)
        (norm_nonneg _) (inv_nonneg.mpr (hq p).le)
      _ = C := by field_simp [(hq p).ne']
  · intro j hj hjM
    have haj : ContDiff ℝ j (a p) := (ha p).of_le (by simp)
    have hcomp : ContDiffAt ℝ j (a p ∘ K p) (F p x) := (haj.comp (K p).contDiff).contDiffAt
    have hk := (K p).iteratedFDeriv_comp_right haj (F p x) le_rfl
    have hpow : (b p / h p) ^ j ≤ b p / h p := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [pow_add, pow_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (b p / h p) ^ k ≤ 1 from pow_le_one₀ (div_nonneg (hb p).le (hh p).1.le) (hs p).1)
        (div_nonneg (hb p).le (hh p).1.le)
    have hprod : (∏ _ : Fin j, ‖K p‖) ≤ β p := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hK p) _).trans (hpow.trans (hs p).2)
    have hβ : 0 ≤ β p := (div_nonneg (hb p).le (hh p).1.le).trans (hs p).2
    have hjB := hJet p x hx j hjM
    calc
      ‖iteratedFDeriv ℝ j (J p ∘ (a p ∘ K p)) (F p x)‖
          ≤ ‖J p‖ * ‖iteratedFDeriv ℝ j (a p ∘ K p) (F p x)‖ :=
        (J p).norm_iteratedFDeriv_comp_left hcomp le_rfl
      _ ≤ ‖J p‖ * (‖iteratedFDeriv ℝ j (a p) (K p (F p x))‖ * β p) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [hk]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ ≤ (q p)⁻¹ * (C * q p * β p) := by
        apply mul_le_mul (hJ p) _ (mul_nonneg (norm_nonneg _) hβ) (inv_nonneg.mpr (hq p).le)
        exact mul_le_mul_of_nonneg_right (by simpa [K, unscalePhaseCLM_apply] using hjB) hβ
      _ = C * β p := by field_simp [(hq p).ne']

#print axioms sge_factor_scale

end RieszChaos.ProofsB
