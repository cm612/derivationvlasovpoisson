module
public import RepulsiveChaos.Fast.PassageDefs
public import RepulsiveChaos.Fast.Impact.ForceDifference

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Split the mutual interaction from the common sources. -/
theorem fast_internal_split {n : ℕ} (p : StressParams) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) (hij : i ≠ j) :
    (dimAccel p a t i-a.f t i)-(dimAccel p a t j-a.f t j) =
      fastSourceForce p (relX a t i j) - fastSourceForce p (relX a t j i) +
        ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          (fastSourceForce p (relX a t i l)-fastSourceForce p (relX a t j l)) := by
  classical
  let S := Finset.univ.filter (fun l : Fin n => l ≠ i ∧ l ≠ j)
  have hi : Finset.univ.filter (fun l : Fin n => i ≠ l) = insert j S := by
    ext l
    by_cases h : l = j
    · subst l; simp [S,hij]
    · simp [S,h,Ne.symm h,ne_comm]
  have hj : Finset.univ.filter (fun l : Fin n => j ≠ l) = insert i S := by
    ext l
    by_cases h : l = i
    · subst l; simp [S,Ne.symm hij]
    · simp [S,h,Ne.symm h,ne_comm]
  have hjS : j ∉ S := by simp [S]
  have hiS : i ∉ S := by simp [S]
  unfold dimAccel
  simp only [add_sub_cancel_right]
  rw [hi,hj,Finset.sum_insert hjS,Finset.sum_insert hiS,Finset.sum_sub_distrib]
  simp only [fastSourceForce,relN,relR]
  dsimp [S]
  abel

/-- P3.2: norm of the relative acceleration using cancellation from common sources. -/
theorem relative_internal_accel_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      p.sigma ≤ 1 / 2 → ∀ (H τ : ℝ), 1 ≤ H → τ / H ∈ Icc 0 p.T → ∀ i j : Fin n, i ≠ j →
        scaledR a H τ i j ≤ 1 →
        ‖(H ^ 2)⁻¹ • ((dimAccel p a (τ / H) i - a.f (τ / H) i) -
            (dimAccel p a (τ / H) j - a.f (τ / H) j))‖ ≤
          C₀ * ell p H * (localCountM a H τ i + localCountM a H τ j) := by
  refine ⟨250*ProfileFamily.Cg,by have := zero_lt_one.trans_le (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg); positivity,?_⟩
  intro n p a ha hσ H τ hH ht i j hij hclose
  classical
  let S := Finset.univ.filter (fun l : Fin n => l ≠ i ∧ l ≠ j)
  let r (l : Fin n) := scaledR a H τ i l
  have hl := ha.valid.2.2.2.2.2.2.2.1
  have hterm (l : Fin n) : 0 ≤ (1+r l)^(-3:ℝ) := by
    dsimp [r,scaledR,relR]; positivity
  have hi : Finset.univ.filter (fun l : Fin n => i ≠ l) = insert j S := by
    ext l
    by_cases h : l = j
    · subst l; simp [S,hij]
    · simp [S,h,Ne.symm h,ne_comm]
  have hjS : j ∉ S := by simp [S]
  have hMi : localCountM a H τ i = (1+r j)^(-3:ℝ) + ∑ l ∈ S, (1+r l)^(-3:ℝ) := by
    unfold localCountM
    rw [hi,Finset.sum_insert hjS]
  have hMj : 0 ≤ localCountM a H τ j := by
    unfold localCountM
    exact Finset.sum_nonneg (fun l _ => by unfold scaledR relR; positivity)
  have hmut : 2*(ProfileFamily.Cg*p.lam) ≤ (250*ProfileFamily.Cg)*p.lam*(1+r j)^(-3:ℝ) := by
    have hnon : 0 ≤ r j := norm_nonneg _
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have hpow : (1+r j)^3 ≤ 8 := by
      exact (pow_le_pow_left₀ (by positivity) (show 1+r j ≤ 2 by dsimp [r]; linarith) 3).trans (by norm_num)
    have hc : 0 ≤ ProfileFamily.Cg * p.lam := mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hl.le
    nlinarith [mul_le_mul_of_nonneg_left hpow hc]
  have hcom (l : Fin n) :
      ‖fastSourceForce p (relX a (τ/H) i l)-fastSourceForce p (relX a (τ/H) j l)‖ ≤
      (250*ProfileFamily.Cg)*p.lam*(1+r l)^(-3:ℝ) := by
    apply fastSourceForce_difference p ha.valid
    have e : relX a (τ/H) i l - relX a (τ/H) j l = relX a (τ/H) i j := by unfold relX; abel
    rw [e]
    exact hclose
  rw [fast_internal_split p a (τ/H) i j hij,norm_smul,Real.norm_of_nonneg (by positivity)]
  change _ ≤ (250*ProfileFamily.Cg)*ell p H*(localCountM a H τ i+localCountM a H τ j)
  have hbound : ‖fastSourceForce p (relX a (τ/H) i j)-fastSourceForce p (relX a (τ/H) j i) +
      ∑ l ∈ S, (fastSourceForce p (relX a (τ/H) i l)-fastSourceForce p (relX a (τ/H) j l))‖ ≤
      (250*ProfileFamily.Cg)*p.lam*(localCountM a H τ i+localCountM a H τ j) := by
    calc
      _ ≤ ‖fastSourceForce p (relX a (τ/H) i j)-fastSourceForce p (relX a (τ/H) j i)‖ +
         ∑ l ∈ S, ‖fastSourceForce p (relX a (τ/H) i l)-fastSourceForce p (relX a (τ/H) j l)‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ (250*ProfileFamily.Cg)*p.lam*(1+r j)^(-3:ℝ) + ∑ l ∈ S, (250*ProfileFamily.Cg)*p.lam*(1+r l)^(-3:ℝ) := by
        apply add_le_add
        · exact (norm_sub_le _ _).trans ((show ‖fastSourceForce p (relX a (τ/H) i j)‖ + ‖fastSourceForce p (relX a (τ/H) j i)‖ ≤ 2*(ProfileFamily.Cg*p.lam) by
            linarith [fastSourceForce_norm_le p ha.valid (relX a (τ/H) i j),fastSourceForce_norm_le p ha.valid (relX a (τ/H) j i)]).trans hmut)
        · exact Finset.sum_le_sum (fun l _ => hcom l)
      _ ≤ _ := by
        rw [← Finset.mul_sum,← mul_add,← hMi]
        have hCg1 := (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg)
        gcongr
        linarith
  calc
    _ ≤ (H^2)⁻¹*((250*ProfileFamily.Cg)*p.lam*(localCountM a H τ i+localCountM a H τ j)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by unfold ell; ring

end RepulsiveChaos
