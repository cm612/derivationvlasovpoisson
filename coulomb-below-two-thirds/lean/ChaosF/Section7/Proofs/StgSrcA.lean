module

public import ChaosF.Section7.Proofs.ArrProbeCount

/-! # Source clause, part A: the additive upper tail (prefix `sts_`)

Abstract statement `stg_upper_tail`. A finite family of tuples `t : T` carries weights `w t Z ≥ 0`
(depending on the datum `Z`). Two tuples conflict when `Cf t s`. If each tuple blocks at most `Δ` of the total
weight (`∑_{s conflicting with t} w s Z ≤ Δ`), and the weighted first moment of the ordered free `k`-families is at
most `m^k`, then `P(X ≥ e m + k Δ) ≤ e^{-k}` for the total weight `X = ∑ w`.

Deterministic part (`sts_fam_lower`): `(X - jΔ)^j ≤ (weighted free j-families)`, by induction on `j`, removing the
tuples conflicting with the first chosen tuple. Probabilistic part: Markov for the family count. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal

section Abstract

open Classical

variable {T : Type*} [Fintype T]

/-- An ordered family `f : Fin k → T` is free when no two of its entries conflict. -/
def sts_free (Cf : T → T → Prop) {k : ℕ} (f : Fin k → T) : Prop :=
  ∀ a b : Fin k, a ≠ b → ¬ Cf (f a) (f b)

/-- The weighted count of ordered free `k`-families (weights multiplied along the family). -/
noncomputable def sts_fam (Cf : T → T → Prop) (w : T → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∑ f : Fin k → T, if sts_free Cf f then ∏ a, w (f a) else 0

/-- The weight with the tuples conflicting with `t` removed. -/
noncomputable def sts_cut (Cf : T → T → Prop) (w : T → ℝ≥0∞) (t : T) : T → ℝ≥0∞ :=
  fun r => if Cf t r then 0 else w r

theorem sts_fam_zero (Cf : T → T → Prop) (w : T → ℝ≥0∞) : sts_fam Cf w 0 = 1 := by
  simp [sts_fam, sts_free]

theorem sts_free_cons (Cf : T → T → Prop) (hs : ∀ t s, Cf t s → Cf s t) {k : ℕ} (t : T) (g : Fin k → T) :
    sts_free Cf (Fin.cons t g : Fin (k + 1) → T) ↔ (∀ a, ¬ Cf t (g a)) ∧ sts_free Cf g := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · have := h 0 a.succ (Fin.succ_ne_zero a).symm
      simpa using this
    · have := h a.succ b.succ (fun e => hab (Fin.succ_injective _ e))
      simpa using this
  · rintro ⟨h1, h2⟩ a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact absurd rfl hab
    · simpa using h1 b'
    · intro hc
      exact h1 a' (hs _ _ (by simpa using hc))
    · simpa using h2 a' b' (fun e => hab (by rw [e]))

theorem sts_fam_succ (Cf : T → T → Prop) (hs : ∀ t s, Cf t s → Cf s t) (w : T → ℝ≥0∞) (k : ℕ) :
    sts_fam Cf w (k + 1) = ∑ t, w t * sts_fam Cf (sts_cut Cf w t) k := by
  unfold sts_fam
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => T))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hcons : (Fin.consEquiv (fun _ : Fin (k + 1) => T)) (t, g) = (Fin.cons t g : Fin (k + 1) → T) := rfl
  rw [hcons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases hA : ∀ a, ¬ Cf t (g a)
  · by_cases hg : sts_free Cf g
    · have hf : sts_free Cf (Fin.cons t g : Fin (k + 1) → T) := (sts_free_cons Cf hs t g).mpr ⟨hA, hg⟩
      rw [if_pos hf, if_pos hg]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [sts_cut, hA a]
    · have hf : ¬ sts_free Cf (Fin.cons t g : Fin (k + 1) → T) := fun h => hg ((sts_free_cons Cf hs t g).mp h).2
      rw [if_neg hf, if_neg hg, mul_zero]
  · obtain ⟨a, ha⟩ := not_forall.mp hA
    have hf : ¬ sts_free Cf (Fin.cons t g : Fin (k + 1) → T) := fun h => ((sts_free_cons Cf hs t g).mp h).1 a (not_not.mp ha)
    have hp : ∏ b, sts_cut Cf w t (g b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [sts_cut, not_not.mp ha])
    rw [if_neg hf]
    by_cases hg : sts_free Cf g
    · rw [if_pos hg, hp, mul_zero]
    · rw [if_neg hg, mul_zero]

theorem sts_cut_block (Cf : T → T → Prop) (w : T → ℝ≥0∞) (Δ : ℝ≥0∞)
    (h : ∀ t, ∑ s, (if Cf t s then w s else 0) ≤ Δ) (t u : T) :
    ∑ s, (if Cf u s then sts_cut Cf w t s else 0) ≤ Δ := by
  refine (Finset.sum_le_sum fun s _ => ?_).trans (h u)
  unfold sts_cut
  split_ifs <;> simp_all

theorem sts_cut_total (Cf : T → T → Prop) (w : T → ℝ≥0∞) (Δ : ℝ≥0∞)
    (h : ∀ t, ∑ s, (if Cf t s then w s else 0) ≤ Δ) (t : T) :
    ∑ r, w r - Δ ≤ ∑ r, sts_cut Cf w t r := by
  rw [tsub_le_iff_right]
  have hsplit : ∀ r, w r = sts_cut Cf w t r + (if Cf t r then w r else 0) := by
    intro r
    unfold sts_cut
    split_ifs <;> simp
  calc ∑ r, w r = ∑ r, (sts_cut Cf w t r + (if Cf t r then w r else 0)) :=
        Finset.sum_congr rfl fun r _ => hsplit r
    _ = ∑ r, sts_cut Cf w t r + ∑ r, (if Cf t r then w r else 0) := Finset.sum_add_distrib
    _ ≤ ∑ r, sts_cut Cf w t r + Δ := add_le_add le_rfl (h t)

/-- Deterministic lower bound: `(X - jΔ)^j ≤` weighted count of free `j`-families. -/
theorem sts_fam_lower (Cf : T → T → Prop) (hs : ∀ t s, Cf t s → Cf s t) (Δ : ℝ≥0∞) (j : ℕ) :
    ∀ w : T → ℝ≥0∞, (∀ t, ∑ s, (if Cf t s then w s else 0) ≤ Δ) →
      (∑ t, w t - (j : ℝ≥0∞) * Δ) ^ j ≤ sts_fam Cf w j := by
  induction j with
  | zero => intro w _; simp [sts_fam_zero]
  | succ j ih =>
    intro w hw
    rw [sts_fam_succ Cf hs w j]
    set X := ∑ t, w t with hX
    set c := X - ((j + 1 : ℕ) : ℝ≥0∞) * Δ with hc
    have hterm : ∀ t, c ^ j * w t ≤ w t * sts_fam Cf (sts_cut Cf w t) j := by
      intro t
      have h1 : X - Δ ≤ ∑ r, sts_cut Cf w t r := sts_cut_total Cf w Δ hw t
      have h2 : c ≤ ∑ r, sts_cut Cf w t r - (j : ℝ≥0∞) * Δ := by
        refine le_trans ?_ (tsub_le_tsub_right h1 _)
        rw [hc, tsub_tsub]
        apply le_of_eq
        congr 1
        push_cast
        ring
      have h3 : c ^ j ≤ sts_fam Cf (sts_cut Cf w t) j :=
        (pow_le_pow_left₀ zero_le h2 j).trans
          (ih (sts_cut Cf w t) (fun u => sts_cut_block Cf w Δ hw t u))
      rw [mul_comm]
      gcongr
    have hsum : c ^ j * X ≤ ∑ t, w t * sts_fam Cf (sts_cut Cf w t) j := by
      rw [hX, Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hterm t
    calc c ^ (j + 1) = c ^ j * c := pow_succ _ _
      _ ≤ c ^ j * X := by gcongr; exact tsub_le_self
      _ ≤ _ := hsum

/-- **Additive upper tail** (abstract). Tuples `t` with weights `w t Z`, conflicts `Cf`, each tuple blocks at most
`Δ` of the total weight, and the weighted first moment of ordered free `k`-families is at most `m^k`. Then
`P(X ≥ e m + k Δ) ≤ e^{-k}` for the total weight `X = ∑ t, w t Z`. -/
theorem stg_upper_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Cf : T → T → Prop)
    (hs : ∀ t s, Cf t s → Cf s t) (w : T → Ω → ℝ≥0∞) (hw : ∀ t, Measurable (w t))
    (Δ m : ℝ) (hΔ : 0 ≤ Δ) (hm : 0 < m)
    (hblock : ∀ Z t, ∑ s, (if Cf t s then w s Z else 0) ≤ ENNReal.ofReal Δ) (k : ℕ)
    (hfm : ∫⁻ Z, sts_fam Cf (fun t => w t Z) k ∂μ ≤ ENNReal.ofReal (m ^ k)) :
    μ {Z | ENNReal.ofReal (Real.exp 1 * m + k * Δ) ≤ ∑ t, w t Z} ≤ ENNReal.ofReal (Real.exp (-k)) := by
  set G : Ω → ℝ≥0∞ := fun Z => sts_fam Cf (fun t => w t Z) k with hGdef
  have hG : Measurable G := by
    refine Finset.measurable_sum _ fun f _ => ?_
    by_cases hf : sts_free Cf f
    · simp only [hf, if_true]
      exact Finset.measurable_prod _ fun a _ => hw (f a)
    · simp only [hf, if_false]
      exact measurable_const
  have hem : 0 ≤ Real.exp 1 * m := mul_nonneg (Real.exp_pos 1).le hm.le
  set E : ℝ≥0∞ := ENNReal.ofReal ((Real.exp 1 * m) ^ k) with hEdef
  have hEpos : E ≠ 0 := by
    rw [hEdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (mul_pos (Real.exp_pos 1) hm) k
  have hEtop : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {Z | ENNReal.ofReal (Real.exp 1 * m + k * Δ) ≤ ∑ t, w t Z} ⊆ {Z | E ≤ G Z} := by
    intro Z hZ
    simp only [mem_setOf_eq] at hZ ⊢
    have hd := sts_fam_lower Cf hs (ENNReal.ofReal Δ) k (fun t => w t Z) (fun t => hblock Z t)
    have hkD : (k : ℝ≥0∞) * ENNReal.ofReal Δ = ENNReal.ofReal (k * Δ) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    have h1 : ENNReal.ofReal (Real.exp 1 * m) ≤ ∑ t, w t Z - (k : ℝ≥0∞) * ENNReal.ofReal Δ := by
      rw [hkD]
      apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_add hem (mul_nonneg (Nat.cast_nonneg k) hΔ)]
      exact hZ
    have h2 : E ≤ (∑ t, w t Z - (k : ℝ≥0∞) * ENNReal.ofReal Δ) ^ k := by
      rw [hEdef, ENNReal.ofReal_pow hem]
      exact pow_le_pow_left₀ zero_le h1 k
    exact h2.trans hd
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hG.aemeasurable E
  have hEB : E * ENNReal.ofReal (Real.exp (-k)) = ENNReal.ofReal (m ^ k) := by
    rw [hEdef, ← ENNReal.ofReal_mul (pow_nonneg hem k)]
    congr 1
    have h1 : Real.exp 1 ^ k * Real.exp (-k) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    calc (Real.exp 1 * m) ^ k * Real.exp (-k) = (Real.exp 1 ^ k * Real.exp (-k)) * m ^ k := by ring
      _ = m ^ k := by rw [h1, one_mul]
  have key : E * μ {Z | ENNReal.ofReal (Real.exp 1 * m + k * Δ) ≤ ∑ t, w t Z} ≤
      E * ENNReal.ofReal (Real.exp (-k)) := by
    calc E * μ {Z | ENNReal.ofReal (Real.exp 1 * m + k * Δ) ≤ ∑ t, w t Z}
        ≤ E * μ {Z | E ≤ G Z} := by gcongr
      _ ≤ ∫⁻ Z, G Z ∂μ := hmk
      _ ≤ ENNReal.ofReal (m ^ k) := hfm
      _ = E * ENNReal.ofReal (Real.exp (-k)) := hEB.symm
  calc μ {Z | ENNReal.ofReal (Real.exp 1 * m + k * Δ) ≤ ∑ t, w t Z}
      = E⁻¹ * (E * μ {Z | ENNReal.ofReal (Real.exp 1 * m + k * Δ) ≤ ∑ t, w t Z}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hEpos hEtop, one_mul]
    _ ≤ E⁻¹ * (E * ENNReal.ofReal (Real.exp (-k))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-k)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hEpos hEtop, one_mul]

end Abstract

end ChaosF.Proofs
