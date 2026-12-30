module

public import RieszChaos.ProofsB.Lead.CltCoord

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Partial sum of `f` over the coordinates `i` with `i.val < m`. -/
noncomputable def cltT {n : ℕ} (f : X → ℝ) (m : ℕ) (Z : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin (n + 1), if (i : ℕ) < m then f (Z i) else 0

lemma cltT_zero {n : ℕ} (f : X → ℝ) (Z : Fin (n + 1) → X) : cltT f 0 Z = 0 := by
  simp [cltT]

lemma cltT_update {n : ℕ} (f : X → ℝ) (m : ℕ) (k : Fin (n + 1)) (hk : ¬ ((k : ℕ) < m))
    (Z : Fin (n + 1) → X) (x : X) : cltT f m (Function.update Z k x) = cltT f m Z := by
  unfold cltT
  apply Finset.sum_congr rfl
  intro i _
  by_cases hik : i = k
  · subst hik
    simp [hk]
  · rw [Function.update_of_ne hik]

lemma cltT_succ {n : ℕ} (f : X → ℝ) (m : ℕ) (k : Fin (n + 1)) (hk : (k : ℕ) = m)
    (Z : Fin (n + 1) → X) : cltT f (m + 1) Z = cltT f m Z + f (Z k) := by
  unfold cltT
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i : Fin (n + 1) => if (i : ℕ) < m then f (Z i) else 0)
      (Finset.mem_univ k)]
  have h1 : ∑ i ∈ Finset.univ.erase k, (if (i : ℕ) < m + 1 then f (Z i) else 0) =
      ∑ i ∈ Finset.univ.erase k, (if (i : ℕ) < m then f (Z i) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    have hval : (i : ℕ) ≠ m := by
      intro h
      apply hne
      apply Fin.ext
      omega
    have hiff : (i : ℕ) < m + 1 ↔ (i : ℕ) < m := by omega
    simp only [hiff]
  rw [h1]
  have hk1 : (k : ℕ) < m + 1 := by omega
  have hk2 : ¬ ((k : ℕ) < m) := by omega
  simp only [if_pos hk1, if_neg hk2]
  ring

lemma cltT_abs_le {n : ℕ} {f : X → ℝ} {L : ℝ} (hL : ∀ x, |f x| ≤ L) (hL0 : 0 ≤ L)
    (m : ℕ) (Z : Fin (n + 1) → X) : |cltT f m Z| ≤ ((n : ℝ) + 1) * L := by
  unfold cltT
  calc |∑ i : Fin (n + 1), if (i : ℕ) < m then f (Z i) else 0|
      ≤ ∑ i : Fin (n + 1), |if (i : ℕ) < m then f (Z i) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n + 1), L := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact hL _
        · simpa using hL0
    _ = ((n : ℝ) + 1) * L := by simp

lemma cltT_measurable {n : ℕ} {f : X → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (fun Z : Fin (n + 1) → X => cltT f m Z) := by
  unfold cltT
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : (i : ℕ) < m
  · simp only [h, if_true]
    exact hf.comp (measurable_pi_apply i)
  · simp only [h, if_false]
    exact measurable_const

lemma clt_abs_pow_mul {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) {a g : ℝ} (ha : |a| ≤ B)
    (hg : |g| ≤ L) (j l : ℕ) : |a ^ j * g ^ l| ≤ B ^ j * L ^ l := by
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha j) (pow_le_pow_left₀ (abs_nonneg _) hg l)
    (by positivity) (by positivity)

/-- Marginal of a single coordinate. -/
lemma clt_marg {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] (k : Fin (n + 1))
    (g : X → ℝ) (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ Z, g (Z k) ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ x, g x ∂μ := by
  have h := clt_prod_coord (μ := μ) k (A := fun _ => (1 : ℝ)) measurable_const (CA := 1)
    (fun _ => by simp) hg hC (fun _ _ => rfl)
  simpa using h

/-- Fourth moment and first and second moments of the partial sums of an
i.i.d.-type centred sum over the first `m` coordinates. -/
lemma cltT_moments {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, |f x| ≤ L)
    (hcent : ∫ x, f x ∂μ = 0) :
    ∀ m : ℕ, m ≤ n + 1 →
      ∫ Z, cltT f m Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 ∧
      ∫ Z, (cltT f m Z) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        (m : ℝ) * ∫ x, f x ^ 2 ∂μ ∧
      ∫ Z, (cltT f m Z) ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        (m : ℝ) * ∫ x, f x ^ 4 ∂μ + 3 * (m : ℝ) * ((m : ℝ) - 1) * (∫ x, f x ^ 2 ∂μ) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [cltT_zero]
  | succ m ih =>
    intro hm
    obtain ⟨ih1, ih2, ih4⟩ := ih (by omega)
    have hB : (0 : ℝ) ≤ ((n : ℝ) + 1) * L := by positivity
    let k : Fin (n + 1) := ⟨m, by omega⟩
    have hk : (k : ℕ) = m := rfl
    have hkm : ¬ ((k : ℕ) < m) := by omega
    have hsucc : ∀ Z, cltT f (m + 1) Z = cltT f m Z + f (Z k) := fun Z => cltT_succ f m k hk Z
    have hTm : Measurable (fun Z : Fin (n + 1) → X => cltT f m Z) := cltT_measurable hf m
    have hgk : Measurable (fun Z : Fin (n + 1) → X => f (Z k)) :=
      hf.comp (measurable_pi_apply k)
    have hTb : ∀ Z : Fin (n + 1) → X, |cltT f m Z| ≤ ((n : ℝ) + 1) * L := fun Z => cltT_abs_le hL hL0 m Z
    have hgb : ∀ Z : Fin (n + 1) → X, |f (Z k)| ≤ L := fun Z => hL _
    -- integrability of the monomials
    have hint : ∀ j l : ℕ, Integrable
        (fun Z : Fin (n + 1) → X => cltT f m Z ^ j * f (Z k) ^ l)
        (Measure.pi fun _ : Fin (n + 1) => μ) := fun j l =>
      clt_integrable_bdd ((hTm.pow_const j).mul (hgk.pow_const l))
        (fun Z => clt_abs_pow_mul hB hL0 (hTb Z) (hgb Z) j l)
    have hinvar : ∀ j : ℕ, ∀ Z x, cltT f m (Function.update Z k x) ^ j = cltT f m Z ^ j :=
      fun j Z x => by rw [cltT_update f m k hkm]
    -- the cross-term identities
    have hX : ∀ j l : ℕ, ∫ Z, cltT f m Z ^ j * f (Z k) ^ l ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        = (∫ x, f x ^ l ∂μ) * ∫ Z, cltT f m Z ^ j ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
      intro j l
      refine clt_prod_coord (μ := μ) k (A := fun Z => cltT f m Z ^ j) (hTm.pow_const j)
        (CA := ((((n : ℝ) + 1) * L)) ^ j) (fun Z => ?_) (g := fun x => f x ^ l) (hf.pow_const l)
        (Cg := L ^ l) (fun x => ?_) (fun Z x => hinvar j Z x)
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hTb Z) j
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL x) l
    have hTint : ∀ j : ℕ, Integrable (fun Z : Fin (n + 1) → X => cltT f m Z ^ j)
        (Measure.pi fun _ : Fin (n + 1) => μ) := fun j =>
      clt_integrable_bdd (hTm.pow_const j)
        (fun Z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hTb Z) j)
    have hgint : ∀ l : ℕ, Integrable (fun Z : Fin (n + 1) → X => f (Z k) ^ l)
        (Measure.pi fun _ : Fin (n + 1) => μ) := fun l =>
      clt_integrable_bdd (hgk.pow_const l)
        (fun Z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb Z) l)
    have hP1 : ∫ Z, f (Z k) ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
      rw [clt_marg k f hf hL]; exact hcent
    have hP2 : ∫ Z, f (Z k) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ x, f x ^ 2 ∂μ :=
      clt_marg k (fun x => f x ^ 2) (hf.pow_const 2)
        (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL x) 2)
    have hP4 : ∫ Z, f (Z k) ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ x, f x ^ 4 ∂μ :=
      clt_marg k (fun x => f x ^ 4) (hf.pow_const 4)
        (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL x) 4)
    -- the second moment step
    have e2 : ∀ Z, cltT f (m + 1) Z ^ 2 =
        (cltT f m Z ^ 2 + 2 * (cltT f m Z ^ 1 * f (Z k) ^ 1)) + f (Z k) ^ 2 := by
      intro Z; rw [hsucc]; ring
    have Q2 : ∫ Z, cltT f (m + 1) Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ Z, cltT f m Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) +
          2 * ∫ Z, cltT f m Z ^ 1 * f (Z k) ^ 1 ∂(Measure.pi fun _ : Fin (n + 1) => μ) +
          ∫ Z, f (Z k) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
      have I1 : Integrable (fun Z : Fin (n + 1) → X =>
          cltT f m Z ^ 2 + 2 * (cltT f m Z ^ 1 * f (Z k) ^ 1))
          (Measure.pi fun _ : Fin (n + 1) => μ) :=
        (hTint 2).add ((hint 1 1).const_mul 2)
      have I2 : Integrable (fun Z : Fin (n + 1) → X => 2 * (cltT f m Z ^ 1 * f (Z k) ^ 1))
          (Measure.pi fun _ : Fin (n + 1) => μ) := (hint 1 1).const_mul 2
      simp_rw [e2]
      rw [integral_add I1 (hgint 2), integral_add (hTint 2) I2, integral_const_mul]
    have hc1 : ∫ Z, cltT f m Z ^ 1 * f (Z k) ^ 1 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
      rw [hX 1 1]; simp only [pow_one, hcent, zero_mul]
    -- the fourth moment step
    have e4 : ∀ Z, cltT f (m + 1) Z ^ 4 =
        ((cltT f m Z ^ 4 + 4 * (cltT f m Z ^ 3 * f (Z k) ^ 1)) +
          6 * (cltT f m Z ^ 2 * f (Z k) ^ 2)) +
        (4 * (cltT f m Z ^ 1 * f (Z k) ^ 3) + f (Z k) ^ 4) := by
      intro Z; rw [hsucc]; ring
    have Q4 : ∫ Z, cltT f (m + 1) Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ Z, cltT f m Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) +
          4 * ∫ Z, cltT f m Z ^ 3 * f (Z k) ^ 1 ∂(Measure.pi fun _ : Fin (n + 1) => μ) +
          6 * ∫ Z, cltT f m Z ^ 2 * f (Z k) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) +
          4 * ∫ Z, cltT f m Z ^ 1 * f (Z k) ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ) +
          ∫ Z, f (Z k) ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
      have Ia : Integrable (fun Z : Fin (n + 1) → X =>
          cltT f m Z ^ 4 + 4 * (cltT f m Z ^ 3 * f (Z k) ^ 1))
          (Measure.pi fun _ : Fin (n + 1) => μ) :=
        (hTint 4).add ((hint 3 1).const_mul 4)
      have Ib : Integrable (fun Z : Fin (n + 1) → X => 6 * (cltT f m Z ^ 2 * f (Z k) ^ 2))
          (Measure.pi fun _ : Fin (n + 1) => μ) := (hint 2 2).const_mul 6
      have Ic : Integrable (fun Z : Fin (n + 1) → X =>
          (cltT f m Z ^ 4 + 4 * (cltT f m Z ^ 3 * f (Z k) ^ 1)) + 6 * (cltT f m Z ^ 2 * f (Z k) ^ 2))
          (Measure.pi fun _ : Fin (n + 1) => μ) := Ia.add Ib
      have Id : Integrable (fun Z : Fin (n + 1) → X => 4 * (cltT f m Z ^ 1 * f (Z k) ^ 3))
          (Measure.pi fun _ : Fin (n + 1) => μ) := (hint 1 3).const_mul 4
      have Ie : Integrable (fun Z : Fin (n + 1) → X =>
          4 * (cltT f m Z ^ 1 * f (Z k) ^ 3) + f (Z k) ^ 4)
          (Measure.pi fun _ : Fin (n + 1) => μ) := Id.add (hgint 4)
      have Ig : Integrable (fun Z : Fin (n + 1) → X => 4 * (cltT f m Z ^ 3 * f (Z k) ^ 1))
          (Measure.pi fun _ : Fin (n + 1) => μ) := (hint 3 1).const_mul 4
      simp_rw [e4]
      rw [integral_add Ic Ie, integral_add Ia Ib, integral_add (hTint 4) Ig,
        integral_add Id (hgint 4), integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    have c3 : ∫ Z, cltT f m Z ^ 3 * f (Z k) ^ 1 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
      rw [hX 3 1]; simp only [pow_one, hcent, zero_mul]
    have c13 : ∫ Z, cltT f m Z ^ 1 * f (Z k) ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
      rw [hX 1 3]; simp only [pow_one, ih1, mul_zero]
    have c22 : ∫ Z, cltT f m Z ^ 2 * f (Z k) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        (∫ x, f x ^ 2 ∂μ) * ((m : ℝ) * ∫ x, f x ^ 2 ∂μ) := by
      rw [hX 2 2, ih2]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hTi : Integrable (fun Z : Fin (n + 1) → X => cltT f m Z)
        (Measure.pi fun _ : Fin (n + 1) => μ) := clt_integrable_bdd hTm hTb
    have hgi : Integrable (fun Z : Fin (n + 1) → X => f (Z k))
        (Measure.pi fun _ : Fin (n + 1) => μ) := clt_integrable_bdd hgk hgb
    refine ⟨?_, ?_, ?_⟩
    · simp only [hsucc]
      rw [integral_add hTi hgi, ih1, hP1, add_zero]
    · rw [Q2, ih2, hP2, hc1]
      push_cast
      ring
    · rw [Q4, ih4, c3, c13, c22, hP4]
      push_cast
      ring

end RieszChaos.ProofsB
