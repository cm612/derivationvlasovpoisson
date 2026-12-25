module
public import ChaosF.Section7.Proofs.SignedGroupedUnscaled

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Exact weighted objectives used by the near placement decomposition.
The independent source block used in each colour remains unscaled;
the powers of two occur only in the three deterministic multipliers. -/
theorem signed_near_grouped_objectives {N m : ℕ}
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0 ≤ w t)
    (X : Fin N → Fin N → Phase) (J : Fin N → Fin N → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (p : ℝ) (hp : 0 ≤ p) :
    open Classical in
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let π := fun c i => signedColourPlacement c (fun t _ => w t) (fun _ => (0:Phase)) i
    let Y := fun (c : Fin N → Bool) i => ∑ j, if c j=false then X i j else 0
    let L := fun (c : Fin N → Bool) i => ∑ j, if c j=false then J i j else 0
    let ρ := signedColourLaw (Fin N)
    ENNReal.ofReal (∑ t∈E, w t*‖∑ j∈Finset.univ \ T t, X (t 0) j‖)  ≤ 
      (2:ℝ≥0∞)^(m+2)*(∫⁻ c, ENNReal.ofReal (∑ i, π c i*‖Y c i‖) ∂ρ) ∧
    ENNReal.ofReal (∑ t∈E, w t*signedHuber p ‖(2:ℝ) • (∑ j∈Finset.univ \ T t, X (t 0) j)‖)  ≤ 
      (2:ℝ≥0∞)^(m+5)*(∫⁻ c, ENNReal.ofReal (∑ i, π c i*signedHuber p ‖Y c i‖) ∂ρ) ∧
    ENNReal.ofReal (∑ t∈E, w t*(∑ j∈Finset.univ \ T t, J (t 0) j)) =
      (2:ℝ≥0∞)^(m+2)*(∫⁻ c, ENNReal.ofReal (∑ i, π c i*L c i) ∂ρ) := by
  classical
  dsimp only
  have hH (x : Phase) : 0 ≤ signedHuber p ‖x‖ :=
    (sq_nonneg _).trans (signed_huber_bounds p ‖x‖ hp (norm_nonneg _)).1
  have h1 := signed_grouped_unscaled w hw X (fun x => ‖x‖) (fun x => ‖x‖) (convexOn_norm convex_univ)
    continuous_norm (fun _ => norm_nonneg _) 1 2 (by norm_num)
    (fun x => by simp [norm_smul])
  have h₂ := signed_grouped_unscaled w hw X (fun x => signedHuber p ‖x‖) (fun x => signedHuber p ‖x‖)
    (signed_huber_convex p hp) (signed_huber_continuous p) hH 2 16 (by norm_num)
    (fun x => by
      rw [norm_smul]
      norm_num
      simpa only [show (4:ℝ)^2 = 16 by norm_num] using
        signed_huber_dilate p 4 ‖x‖ hp (by norm_num) (norm_nonneg _))
  have e1 : ENNReal.ofReal ((2:ℝ)^(m+1)*2)=(2:ℝ≥0∞)^(m+2) := by
    rw [←pow_succ (2:ℝ) (m+1),ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have e₂ : ENNReal.ofReal ((2:ℝ)^(m+1)*16)=(2:ℝ≥0∞)^(m+5) := by
    rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,←pow_add,ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e1] at h1
  rw [e₂] at h₂
  refine ⟨by simpa only [one_smul] using h1,h₂,?_⟩
  let ρ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure ρ := by unfold ρ signedColourLaw; infer_instance
  have hc (c : Fin N → Bool) : 0 ≤ 
      ∑ i, signedColourPlacement c (fun t (_ : Fin (m+1) → Phase) => w t) (fun _ => 0) i *
        (∑ j, if c j=false then J i j else 0) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg
    · apply Finset.sum_nonneg
      intro t _
      split_ifs <;> simp [hw]
    · apply Finset.sum_nonneg
      intro j _
      split_ifs <;> simp [hJ]
  have h := congrArg ENNReal.ofReal (signed_grouped_flags w hw J)
  dsimp only at h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)] at h
  have hcast : ENNReal.ofReal (2:ℝ)=(2:ℝ≥0∞) := by norm_num
  rw [hcast] at h
  have hc' := ofReal_integral_eq_lintegral_ofReal (μ:=ρ) Integrable.of_finite (ae_of_all _ hc)
  rw [←hc']
  exact h

end ChaosF.S7
