module

public import ChaosF.Section3.Proofs.SparseDlow6
public import ChaosF.Setting.Sanity

/-! # Part F, Section 3: the chain for `sk_L`, helper lemmas (symmetry, double sums, mark distance) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `F_ij` is symmetric in the labels. -/
lemma sk_pairF_symm (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (i j : Fin N) :
    Sparse.pairF ζ ε Z i j = Sparse.pairF ζ ε Z j i := by
  unfold Sparse.pairF
  rw [show (Z j).1 - (Z i).1 = -((Z i).1 - (Z j).1) from (neg_sub _ _).symm, coreForce_neg, norm_neg]

/-- Sum over `S.erase i` as a sum over `A` with an indicator. -/
lemma sk_erase_eq (S A : Finset (Fin N)) (hS : S ⊆ A) (i : Fin N) (F : Fin N → ℝ) :
    ∑ l ∈ S.erase i, F l = ∑ l ∈ A, if (l ≠ i ∧ l ∈ S) then F l else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hS h2, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

/-- **Symmetric double sum.** For a symmetric nonnegative `G`, the sum over `i ∈ S`, `l ≠ i` is at most twice
the sum over the pairs `i < j` with one endpoint in `S`. -/
lemma sk_sym_sum (S A : Finset (Fin N)) (hS : S ⊆ A) (G : Fin N → Fin N → ℝ)
    (hG : ∀ i j, G i j = G j i) (hGn : ∀ i j, 0 ≤ G i j) :
    ∑ i ∈ S, ∑ l ∈ A.erase i, G i l ≤
      2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ S ∨ j ∈ S)), G i j := by
  have h1 : ∑ i ∈ S, ∑ l ∈ A.erase i, G i l =
      ∑ i ∈ A, ∑ l ∈ A, if (l ≠ i ∧ i ∈ S) then G i l else 0 := by
    have e1 : ∀ i ∈ A, ∑ l ∈ A, (if (l ≠ i ∧ i ∈ S) then G i l else 0) =
        if i ∈ S then ∑ l ∈ A.erase i, G i l else 0 := by
      intro i _
      by_cases hi : i ∈ S
      · simp only [hi, and_true, if_true]
        rw [← Finset.sum_filter]
        congr 1
        ext l
        simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      · simp [hi]
    rw [Finset.sum_congr rfl e1, Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
  have h2 : ∑ i ∈ A, ∑ l ∈ A, (if (l ≠ i ∧ i ∈ S) then G i l else 0) ≤
      ∑ i ∈ A, ∑ l ∈ A, (if (l ≠ i ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hc : l ≠ i ∧ i ∈ S
    · rw [if_pos hc, if_pos ⟨hc.1, Or.inl hc.2⟩]
    · by_cases hd : l ≠ i ∧ (i ∈ S ∨ l ∈ S)
      · rw [if_neg hc, if_pos hd]
        exact hGn i l
      · rw [if_neg hc, if_neg hd]
  -- split each ordered pair into its two orientations
  have h3 : ∀ i l : Fin N, (if (l ≠ i ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) =
      (if (i < l ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) +
      (if (l < i ∧ (l ∈ S ∨ i ∈ S)) then G l i else 0) := by
    intro i l
    rcases lt_trichotomy i l with hil | rfl | hli
    · have hli' : l ≠ i := ne_of_gt hil
      have hnl : ¬ (l < i ∧ (l ∈ S ∨ i ∈ S)) := fun h => (not_lt.2 hil.le) h.1
      by_cases hP : (i ∈ S ∨ l ∈ S)
      · rw [if_pos ⟨hli', hP⟩, if_pos ⟨hil, hP⟩, if_neg hnl]
        ring
      · rw [if_neg (fun h => hP h.2), if_neg (fun h => hP h.2), if_neg hnl]
        ring
    · simp
    · have hli' : l ≠ i := ne_of_lt hli
      have hnl : ¬ (i < l ∧ (i ∈ S ∨ l ∈ S)) := fun h => (not_lt.2 hli.le) h.1
      by_cases hP : (i ∈ S ∨ l ∈ S)
      · rw [if_pos ⟨hli', hP⟩, if_neg hnl, if_pos ⟨hli, Or.comm.mp hP⟩, hG i l]
        ring
      · rw [if_neg (fun h => hP h.2), if_neg hnl, if_neg (fun h => hP (Or.comm.mp h.2))]
        ring
  have hc : ∑ i ∈ A, ∑ l ∈ A, (if (l < i ∧ (l ∈ S ∨ i ∈ S)) then G l i else 0) =
      ∑ i ∈ A, ∑ l ∈ A, (if (i < l ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) :=
    Finset.sum_comm
  have hk : ∑ i ∈ A, ∑ l ∈ A, (if (i < l ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) =
      ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ S ∨ j ∈ S)), G i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  calc ∑ i ∈ S, ∑ l ∈ A.erase i, G i l
      = ∑ i ∈ A, ∑ l ∈ A, (if (l ≠ i ∧ i ∈ S) then G i l else 0) := h1
    _ ≤ ∑ i ∈ A, ∑ l ∈ A, (if (l ≠ i ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) := h2
    _ = ∑ i ∈ A, ∑ l ∈ A, ((if (i < l ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0) +
          (if (l < i ∧ (l ∈ S ∨ i ∈ S)) then G l i else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => h3 i l
    _ = (∑ i ∈ A, ∑ l ∈ A, (if (i < l ∧ (i ∈ S ∨ l ∈ S)) then G i l else 0)) +
          ∑ i ∈ A, ∑ l ∈ A, (if (l < i ∧ (l ∈ S ∨ i ∈ S)) then G l i else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ S ∨ j ∈ S)), G i j := by
        rw [hc, hk]
        ring

/-- The mark difference of two phases at time `t ∈ [0, 2H]` is at most twice their relative size. -/
lemma sk_mark_dist (H t : ℝ) (hH : 0 < H) (ht0 : 0 ≤ t) (ht : t ≤ 2 * H) (z z' : Phase) :
    ‖mark H 0 t z - mark H 0 t z'‖ ≤ 2 * relSize H z z' := by
  have hxv : mark H 0 t z - mark H 0 t z' =
      (H⁻¹ • ((z.1 - z'.1) - t • (z.2 - z'.2)), z.2 - z'.2) := by
    refine Prod.ext ?_ ?_ <;> simp only [mark, Prod.fst_sub, Prod.snd_sub, sub_zero] <;> module
  have ha : 0 ≤ ‖z.1 - z'.1‖ / H := div_nonneg (norm_nonneg _) hH.le
  have hb : 0 ≤ ‖z.2 - z'.2‖ := norm_nonneg _
  have h1 : ‖(z.1 - z'.1) - t • (z.2 - z'.2)‖ ≤ ‖z.1 - z'.1‖ + t * ‖z.2 - z'.2‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht0]
  have k1 : H⁻¹ * ‖(z.1 - z'.1) - t • (z.2 - z'.2)‖ ≤ H⁻¹ * (‖z.1 - z'.1‖ + t * ‖z.2 - z'.2‖) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hH.le)
  have k2 : H⁻¹ * (‖z.1 - z'.1‖ + t * ‖z.2 - z'.2‖) = ‖z.1 - z'.1‖ / H + (t / H) * ‖z.2 - z'.2‖ := by
    simp only [div_eq_mul_inv]
    ring
  have k3 : t / H ≤ 2 := (div_le_iff₀ hH).2 (by linarith)
  have k4 : (t / H) * ‖z.2 - z'.2‖ ≤ 2 * ‖z.2 - z'.2‖ := mul_le_mul_of_nonneg_right k3 hb
  have hfst : ‖H⁻¹ • ((z.1 - z'.1) - t • (z.2 - z'.2))‖ ≤ 2 * relSize H z z' := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le)]
    unfold relSize
    linarith
  rw [hxv, Prod.norm_def]
  refine max_le hfst ?_
  unfold relSize
  linarith

/-- `R₁ ≤ R₀` for admissible parameters. -/
lemma sk_R1_le_R0 {c C₁ : ℝ} {m : ℕ} (P : Params) (hN : 2 ≤ N) (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) : P.R1 N ≤ P.R0 N := by
  obtain ⟨hp, hk, hε, hH, hWr, hW⟩ := hA.pos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hA1 : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ (2 * P.ν) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hWR := hA.W_R0
  have hc1 : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith)
  have hR0nn : 0 ≤ P.R0 N := by
    by_contra hneg
    push_neg at hneg
    have hNc : 0 < (N : ℝ) ^ (-c) := Real.rpow_pos_of_pos hN0 _
    have h1 : (N : ℝ) ^ (-c) * P.R0 N < 0 := mul_neg_of_pos_of_neg hNc hneg
    have h2 : 0 ≤ (N : ℝ) ^ (2 * P.ν) * P.W :=
      mul_nonneg (Real.rpow_nonneg hN0.le _) hW.le
    linarith
  show (N : ℝ) ^ P.ν * P.W ≤ P.R0 N
  calc (N : ℝ) ^ P.ν * P.W ≤ (N : ℝ) ^ (2 * P.ν) * P.W := mul_le_mul_of_nonneg_right hA1 hW.le
    _ ≤ (N : ℝ) ^ (-c) * P.R0 N := hWR
    _ ≤ P.R0 N := mul_le_of_le_one_left hR0nn hc1

end ChaosF.Proofs
