module

public import RieszChaos.ProofsB.SchattenDuhamel

/-! # Schatten-4 Duhamel on the library interval without a positive-path-loss horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal NNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

lemma infoGram_short_duhamel_riemann_bound
    (D : LinearisedPropagatorData α T f)
    {C4 M : ℝ} (hC4 : 0 ≤ C4) (hM0 : 0 ≤ M)
    (hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4b : ∀ s (hs : s ∈ profileTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4)
    (hM : ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    ∃ h : IsSchatten4 (sd_duhamelRiemann D t N),
      schatten4Norm (sd_duhamelRiemann D t N) h ≤ C4 * M * t := by
  classical
  let d : ℝ := (N : ℝ) + 1
  have hdpos : 0 < d := by positivity
  let c : ℝ := t / d
  have hc0 : 0 ≤ c := div_nonneg ht.1 hdpos.le
  let term : ℕ → Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := fun i =>
    if hi : i < N + 1 then
      c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)
    else 0
  have hgrid_mem : ∀ i : ℕ, i < N + 1 →
      ((i : ℝ) * t / d) ∈ profileTimeInterval T := by
    intro i hi
    have hi_le : (i : ℝ) ≤ d := by
      have hile : i ≤ N + 1 := Nat.le_of_lt hi
      simpa [d] using (show (i : ℝ) ≤ (N : ℝ) + 1 by exact_mod_cast hile)
    have hsi_nonneg : 0 ≤ (i : ℝ) * t / d := by
      refine div_nonneg ?_ hdpos.le
      exact mul_nonneg (Nat.cast_nonneg i) ht.1
    have hsi_le_t : (i : ℝ) * t / d ≤ t := by
      rw [div_le_iff₀ hdpos]
      calc (i : ℝ) * t ≤ d * t := mul_le_mul_of_nonneg_right hi_le ht.1
        _ = t * d := by ring
    exact ⟨hsi_nonneg, hsi_le_t.trans ht.2⟩
  have hterm4 : ∀ i, IsSchatten4 (term i) := by
    intro i
    by_cases hi : i < N + 1
    · have hsi := hgrid_mem i hi
      have hcomp : IsSchatten4
          (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) :=
        sd_isSchatten4_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
          (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      have hsmul : IsSchatten4
          (c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)) :=
        sd_isSchatten4_smul _ hcomp c
      have hterm_eq : term i =
          c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
        dsimp only [term]
        rw [dif_pos hi]
      rw [hterm_eq]
      exact hsmul
    · have hterm_eq : term i = 0 := by
        dsimp only [term]
        rw [dif_neg hi]
      rw [hterm_eq]
      exact isSchatten4_zero
  have hterm_bound : ∀ i ∈ Finset.range (N + 1),
      schatten4Norm (term i) (hterm4 i) ≤ c * (C4 * M) := by
    intro i hi_range
    have hi : i < N + 1 := Finset.mem_range.mp hi_range
    have hsi := hgrid_mem i hi
    have hcomp : IsSchatten4
        (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) :=
      sd_isSchatten4_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
        (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
    have hsmul : IsSchatten4
        (c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)) :=
      sd_isSchatten4_smul _ hcomp c
    have hterm_eq : term i =
        c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
      dsimp only [term]
      rw [dif_pos hi]
    let X : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
      D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0
    have hnorm1 : schatten4Norm (term i) (hterm4 i) =
        schatten4Norm (c • X) hsmul := by
      exact sd_schatten4Norm_congr_op hterm_eq (hterm4 i) hsmul
    have hproofeq : schatten4Norm (c • X) hsmul =
        schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) :=
      sd_schatten4Norm_congr_proof hsmul (sd_isSchatten4_smul X hcomp c)
    have hnorm2 : schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) =
        |c| * schatten4Norm X hcomp := sd_schatten4Norm_smul X hcomp c
    rw [hnorm1, hproofeq, hnorm2, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    calc schatten4Norm X hcomp
        ≤ schatten4Norm (D.Tfam ((i : ℝ) * t / d)) (hT4 _ hsi) *
            ‖D.Ufam ((i : ℝ) * t / d) 0‖ := by
          exact sd_schatten4Norm_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
            (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      _ ≤ C4 * M := by
          exact mul_le_mul (hT4b _ hsi) (hM _ hsi) (norm_nonneg _) hC4
  have hsum4 := sd_schatten4_finset_sum (Finset.range (N + 1)) term hterm4
  have hsum_eq : (∑ i ∈ Finset.range (N + 1), term i) =
      ∑ i ∈ Finset.range (N + 1),
        c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_lt := Finset.mem_range.mp hi
    dsimp only [term]
    rw [dif_pos hi_lt]
  let S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    ∑ i ∈ Finset.range (N + 1),
      c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)
  have hS4 : IsSchatten4 S := by
    dsimp only [S]
    rw [← hsum_eq]
    exact hsum4.1
  have hSb : schatten4Norm S hS4 ≤ C4 * M * t := by
    have h1 : schatten4Norm S hS4 = schatten4Norm (∑ i ∈ Finset.range (N + 1), term i)
        hsum4.1 := sd_schatten4Norm_congr_op hsum_eq.symm hS4 hsum4.1
    rw [h1]
    calc schatten4Norm (∑ i ∈ Finset.range (N + 1), term i) hsum4.1
        ≤ ∑ i ∈ Finset.range (N + 1), schatten4Norm (term i) (hterm4 i) :=
          hsum4.2 hsum4.1
      _ ≤ ∑ i ∈ Finset.range (N + 1), c * (C4 * M) :=
          Finset.sum_le_sum hterm_bound
      _ = (N + 1 : ℝ) * (c * (C4 * M)) := by simp
      _ = C4 * M * t := by
          simp only [c, d]
          field_simp
  have hneg4 : IsSchatten4 (-S) := by
    have h := sd_isSchatten4_smul S hS4 (-1)
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have h4 : IsSchatten4 (-S) := by rw [← heq]; exact h
    exact h4
  have hnegb : schatten4Norm (-S) hneg4 ≤ C4 * M * t := by
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have hsmul := sd_isSchatten4_smul S hS4 (-1)
    have h1 : schatten4Norm (-S) hneg4 = schatten4Norm ((-1 : ℝ) • S) hsmul :=
      sd_schatten4Norm_congr_op heq.symm hneg4 hsmul
    rw [h1, sd_schatten4Norm_smul]
    have hcabs : |(-1 : ℝ)| = 1 := by norm_num
    rw [hcabs, one_mul]
    exact hSb
  have hRS_eq : sd_duhamelRiemann D t N = -S := by
    simp only [sd_duhamelRiemann, S, c, d]
  have hRS4 : IsSchatten4 (sd_duhamelRiemann D t N) := by
    rw [hRS_eq]; exact hneg4
  refine ⟨hRS4, ?_⟩
  have hnorm : schatten4Norm (sd_duhamelRiemann D t N) hRS4 = schatten4Norm (-S) hneg4 :=
    sd_schatten4Norm_congr_op hRS_eq hRS4 hneg4
  rw [hnorm]
  exact hnegb

end RieszChaos.ProofsB
