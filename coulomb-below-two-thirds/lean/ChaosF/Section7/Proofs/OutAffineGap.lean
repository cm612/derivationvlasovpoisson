module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Pigeonhole
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

/-! # A separating gap for the projected subsystem -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- Among one more bands than labels, a band is empty. -/
private lemma out_affine_empty_band {n : ℕ} (p : Fin n → ℝ) (w : ℝ) (hw : 0 < w) :
    ∃ k : Fin (n + 1), ∀ i, p i ∉ Ico ((k.val : ℝ) * w) (((k.val : ℝ) + 1) * w) := by
  classical
  by_contra! h
  choose f hf using h
  have hmono : StrictMono (fun k => p (f k)) := by
    intro k l hkl
    have hn : k.val + 1 ≤ l.val := Nat.succ_le_of_lt hkl
    have hreal : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hn
    exact (hf k).2.trans_le ((mul_le_mul_of_nonneg_right hreal hw.le).trans (hf l).1)
  have hfinj : Function.Injective f := fun k l hkl => hmono.injective (congrArg p hkl)
  exact (Nat.not_succ_le_self n) (Fin.le_of_injective f hfinj)

/-- Two endpoint labels spanning length `r` force a gap of size at least `r/(n+1)`. -/
theorem out_affine_gap {n : ℕ} (p : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hi : ∃ i, p i ≤ 0) (hj : ∃ j, r ≤ p j) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∀ i ∈ A, ∀ j ∉ A, p i + r / (n + 1 : ℝ) ≤ p j := by
  classical
  let w := r / (n + 1 : ℝ)
  have hw : 0 < w := div_pos hr (by positivity)
  obtain ⟨k, hk⟩ := out_affine_empty_band p w hw
  let L := (k.val : ℝ) * w
  let U := ((k.val : ℝ) + 1) * w
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hw.le
  have hLU : L + w = U := by simp only [L, U, add_mul, one_mul]
  have hU : U ≤ r := by
    have hkn : k.val + 1 ≤ n + 1 := Nat.succ_le_of_lt k.isLt
    have hreal : (k.val : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast hkn
    calc
      U ≤ (n + 1 : ℝ) * w := mul_le_mul_of_nonneg_right hreal hw.le
      _ = r := by
        unfold w
        rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  let A := Finset.univ.filter (fun i => p i < L)
  have hA (i : Fin n) : i ∈ A ↔ p i < L := by simp [A]
  refine ⟨A, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hi
    refine ⟨i, (hA i).mpr (lt_of_not_ge fun hLi => hk i ⟨hLi, ?_⟩)⟩
    have hpos : 0 < U := by linarith
    exact hi.trans_lt hpos
  · obtain ⟨j, hj⟩ := hj
    refine ⟨j, Finset.mem_compl.mpr fun hjA => ?_⟩
    have hlt := (hA j).mp hjA
    linarith
  · intro i hi j hj
    have hLi := (hA i).mp hi
    have hLj := le_of_not_gt (fun hj' : p j < L => hj ((hA j).mpr hj'))
    have hUj : U ≤ p j := le_of_not_gt fun hj' => hk j ⟨hLj, hj'⟩
    change p i + w ≤ p j
    linarith

/-- A motion of at most a quarter of the initial gap preserves half the gap. -/
theorem out_affine_gap_stable {n : ℕ} (q : ℝ → Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    {a b : ℝ} (hab : a ≤ b) (hi : ∃ i, q a i ≤ 0) (hj : ∃ j, r ≤ q a j)
    (hmov : ∀ t ∈ Icc a b, ∀ i, |q t i - q a i| ≤ r / (4 * (n + 1 : ℝ))) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∀ t ∈ Icc a b, ∀ i ∈ A, ∀ j ∉ A, q t i + r / (2 * (n + 1 : ℝ)) ≤ q t j := by
  obtain ⟨A, hA, hAc, hsep⟩ := out_affine_gap (q a) r hr hi hj
  refine ⟨A, hA, hAc, ?_⟩
  intro t ht i hiA j hjA
  have hii := (abs_le.mp (hmov t ht i)).2
  have hjj := (abs_le.mp (hmov t ht j)).1
  rw [mul_comm 4, ← div_div] at hii hjj
  rw [mul_comm 2, ← div_div]
  linarith [hsep i hiA j hjA]

end ChaosF.Proofs
