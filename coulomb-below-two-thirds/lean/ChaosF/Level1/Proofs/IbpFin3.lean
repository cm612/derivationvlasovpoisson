module

public import ChaosF.MathlibImports
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

/-! Integration by parts on `Fin 3 → ℝ` for a function vanishing outside a sup-norm ball, differentiable off `0`. -/

open MeasureTheory Set

namespace ChaosF.Proofs

theorem ibp_fin3 (φ : (Fin 3 → ℝ) → ℝ) (φ' : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ)) (M : ℝ) (hM : 0 < M)
    (hc : Continuous φ) (hφ0 : ∀ y, M ≤ ‖y‖ → φ y = 0)
    (hd : ∀ y, y ≠ 0 → HasFDerivAt φ (φ' y) y)
    (u : Fin 3 → ℝ) (hint : Integrable (fun y => φ' y u)) :
    ∫ y, φ' y u = 0 := by
  set a : Fin 3 → ℝ := fun _ => -M with ha
  set b : Fin 3 → ℝ := fun _ => M with hb
  have hab : a ≤ b := fun _ => by simp [ha, hb, hM.le]
  have memBox : ∀ y : Fin 3 → ℝ, y ∈ Icc a b ↔ ‖y‖ ≤ M := by
    intro y
    rw [pi_norm_le_iff_of_nonneg hM.le]
    simp only [Set.mem_Icc, ha, hb, Pi.le_def, Real.norm_eq_abs, abs_le]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hzero : ∀ y, M < ‖y‖ → φ' y = 0 := by
    intro y hy
    have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
    have hev : (fun _ : Fin 3 → ℝ => (0 : ℝ)) =ᶠ[nhds y] φ := by
      have hopen : IsOpen {z : Fin 3 → ℝ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact (hφ0 z (le_of_lt hz)).symm
    have h1 : HasFDerivAt (fun _ : Fin 3 → ℝ => (0 : ℝ)) (φ' y) y := (hd y hy0).congr_of_eventuallyEq hev
    exact h1.unique (hasFDerivAt_const (0 : ℝ) y)
  have hface : ∀ (i : Fin 3) (c : ℝ), |c| = M → ∀ x : Fin 2 → ℝ,
      φ (Fin.insertNth (α := fun _ => ℝ) i c x) = 0 := by
    intro i c hc' x
    apply hφ0
    have h1 := norm_le_pi_norm (Fin.insertNth (α := fun _ => ℝ) i c x) i
    rw [Fin.insertNth_apply_same, Real.norm_eq_abs, hc'] at h1
    exact h1
  -- the divergence field `f i = u i * φ`
  let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y => u i * φ y
  let f' : Fin 3 → (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun i x => u i • φ' x
  have hfun : (fun x => ∑ i, f' i x (Pi.single i 1)) = fun x => φ' x u := by
    funext x
    conv_rhs => rw [pi_eq_sum_univ u, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsingle : (Pi.single i (1:ℝ) : Fin 3 → ℝ) = fun j => if i = j then 1 else 0 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [hsingle]
    simp [f', smul_eq_mul, map_smul]
  have hDiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (n := 2) a b hab f f'
    ({0} : Set (Fin 3 → ℝ)) (Set.countable_singleton _)
    (fun i => (continuous_const.mul hc).continuousOn)
    (fun x hx i => by
      have hx0 : x ≠ 0 := by
        intro h; exact hx.2 (by simp [h])
      exact (hd x hx0).const_mul (u i))
    (by
      rw [hfun]
      exact hint.integrableOn)
  have hcompl : ∀ y ∉ Icc a b, φ' y u = 0 := by
    intro y hy
    have hMy : M < ‖y‖ := not_le.mp (fun h => hy ((memBox y).2 h))
    rw [hzero y hMy]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, ← hfun, hDiv]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have e1 : |b i| = M := by simp [hb, abs_of_pos hM]
  have e2 : |a i| = M := by simp [ha, abs_of_pos hM]
  simp only [f, hface i _ e1, hface i _ e2, mul_zero, integral_zero, sub_self]

end ChaosF.Proofs
