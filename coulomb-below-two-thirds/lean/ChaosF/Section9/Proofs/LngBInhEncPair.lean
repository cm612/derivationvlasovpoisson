module

public import ChaosF.Section9.Proofs.LngBInhEncCentre
public import ChaosF.Section9.Proofs.LngBInhEncLevel
public import ChaosF.Section9.Proofs.LngBInhEncExt
public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: the pair contribution of encounter tests (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

theorem lngB_inh_enc_pair {L L2 : ℝ} (hL0 : 0 ≤ L) (hL20 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖)
    {D : Block N} {H : Entries N} (hH : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (hL3 : 3 ≤ logScale N ^ 2) {cA C₁ : ℝ} {mA : ℕ} (hA : (par D).Admissible N cA C₁ mA)
    {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (𝒜 : Finset ℕ) (jj : ℕ → Fin N)
    (h𝒜 : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ grp D (H.rep α) ∧ ¬ Marked D H α (H.time α) (jj α))
    {R : ℝ} (hR : 2 * sc xr N ≤ R) {i l : Fin N} :
    |∑ α ∈ 𝒜, (ec_G (sc xT N) (sc xr N) (Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α)))
          (Sparse.mark (sc xT N) 0 u (D.γ u i)) u (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)) -
        ec_G (sc xT N) (sc xr N) (Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α)))
          (Sparse.mark (sc xT N) 0 u (D.γ u l)) u (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)))| ≤
      48 * (L2 + 2 * L) * (if Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i l ≤ R then
        Sparse.pairF D.ζ D.ε (D.γ u) i l * min (Sparse.relSize (sc xT N) (D.γ u i) (D.γ u l))
          (Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i l) /
          (Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i l) ^ 2 else 0) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc xT N := Real.rpow_pos_of_pos hNpos _
  have hW : 0 < sc xr N := Real.rpow_pos_of_pos hNpos _
  have hpar := lngB_inh_enc_par_pos D hN
  have hR1 : 0 < (par D).R1 N := lp_R1_pos N (by exact_mod_cast hN) D.β D.k
  have hq := ec_charge_nonneg N
  set v : Pos := charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1) with hv
  set pF : ℝ := Sparse.pairF D.ζ D.ε (D.γ u) i l with hpF
  set mi : Phase := Sparse.mark (sc xT N) 0 u (D.γ u i) with hmi
  set ml : Phase := Sparse.mark (sc xT N) 0 u (D.γ u l) with hml
  set cc : ℕ → Phase := fun α => Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α)) with hcc
  set K : ℝ := Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i l with hK
  set rel : ℝ := Sparse.relSize (sc xT N) (D.γ u i) (D.γ u l) with hrel
  have hpF0 : 0 ≤ pF := by
    rw [hpF, Sparse.pairF]
    exact mul_nonneg hq (norm_nonneg _)
  have hvn : ‖v‖ = pF := by
    rw [hv, hpF, Sparse.pairF, norm_smul, Real.norm_of_nonneg hq]
  have hu2 : ∀ α ∈ 𝒜, u ≤ 2 * sc xT N := fun α hα =>
    ((h𝒜 α hα).2.2.1.le.trans (hH.range α (h𝒜 α hα).2.1).2).trans hD.range.2
  have hterm : ∀ α ∈ 𝒜, ‖ec_G (sc xT N) (sc xr N) (cc α) mi u v - ec_G (sc xT N) (sc xr N) (cc α) ml u v‖ ≤
      2 * (L2 + 2 * L) * min ‖mi - ml‖ (sc xr N) / (sc xr N) ^ 2 * pF := by
    intro α hα
    have h := ec_G_bound_two hL0 hL20 hL hL2 (cc α) mi ml v hHs hW hu0 (hu2 α hα)
    rw [hvn] at h
    exact h
  have hzero : ∀ α ∈ 𝒜, ¬ (‖mi - cc α‖ ≤ 10 * sc xr N ∨ ‖ml - cc α‖ ≤ 10 * sc xr N) →
      ec_G (sc xT N) (sc xr N) (cc α) mi u v - ec_G (sc xT N) (sc xr N) (cc α) ml u v = 0 := by
    intro α _ hnot
    push Not at hnot
    rw [ec_G_zero (cc α) mi v hW hnot.1, ec_G_zero (cc α) ml v hW hnot.2, sub_self]
  have hcard : (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N ∨ ‖ml - cc α‖ ≤ 10 * sc xr N)).card ≤ 2 := by
    have hsub : 𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N ∨ ‖ml - cc α‖ ≤ 10 * sc xr N) ⊆
        𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N) ∪ 𝒜.filter (fun α => ‖ml - cc α‖ ≤ 10 * sc xr N) := by
      intro α hα
      rw [Finset.mem_filter] at hα
      rw [Finset.mem_union]
      rcases hα.2 with h | h
      · exact Or.inl (Finset.mem_filter.2 ⟨hα.1, h⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hα.1, h⟩)
    have c1 : (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact lngB_inh_enc_eq_of_close hH hD.omitted hN (h𝒜 a ha.1).2.1 (h𝒜 b hb.1).2.1 (h𝒜 a ha.1).2.2.2.1 (h𝒜 b hb.1).2.2.2.1 ha.2 hb.2
    have c2 : (𝒜.filter (fun α => ‖ml - cc α‖ ≤ 10 * sc xr N)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact lngB_inh_enc_eq_of_close hH hD.omitted hN (h𝒜 a ha.1).2.1 (h𝒜 b hb.1).2.1 (h𝒜 a ha.1).2.2.2.1 (h𝒜 b hb.1).2.2.2.1 ha.2 hb.2
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  set B : ℝ := 2 * (L2 + 2 * L) * min ‖mi - ml‖ (sc xr N) / (sc xr N) ^ 2 * pF with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h1 : 0 ≤ 2 * (L2 + 2 * L) := by linarith
    have h2 : 0 ≤ min ‖mi - ml‖ (sc xr N) := le_min (norm_nonneg _) hW.le
    exact mul_nonneg (div_nonneg (mul_nonneg h1 h2) (sq_nonneg _)) hpF0
  have hsumabs : |∑ α ∈ 𝒜, (ec_G (sc xT N) (sc xr N) (cc α) mi u v - ec_G (sc xT N) (sc xr N) (cc α) ml u v)| ≤ 2 * B := by
    calc _ ≤ ∑ α ∈ 𝒜, |ec_G (sc xT N) (sc xr N) (cc α) mi u v - ec_G (sc xT N) (sc xr N) (cc α) ml u v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α ∈ 𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N ∨ ‖ml - cc α‖ ≤ 10 * sc xr N),
            |ec_G (sc xT N) (sc xr N) (cc α) mi u v - ec_G (sc xT N) (sc xr N) (cc α) ml u v| := by
          rw [Finset.sum_filter_of_ne]
          intro α hα hne
          by_contra hc
          exact hne (by rw [hzero α hα hc, abs_zero])
      _ ≤ (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N ∨ ‖ml - cc α‖ ≤ 10 * sc xr N)).card • B := by
          apply Finset.sum_le_card_nsmul
          intro α hα
          rw [Finset.mem_filter] at hα
          rw [(Real.norm_eq_abs _).symm]
          exact hterm α hα.1
      _ ≤ 2 * B := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
  have hK1 : sc xr N ≤ K :=
    le_min (sl_ge (par D) (before D H n) (entry D H) D.γ u mi hpar.1 hpar.2.1 hR1)
      (sl_ge (par D) (before D H n) (entry D H) D.γ u ml hpar.1 hpar.2.1 hR1)
  by_cases hT : (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc xr N ∨ ‖ml - cc α‖ ≤ 10 * sc xr N)).Nonempty
  · obtain ⟨α₀, hα₀⟩ := hT
    rw [Finset.mem_filter] at hα₀
    obtain ⟨hα₀𝒜, hact⟩ := hα₀
    have hα₀n : α₀ ≤ n := (h𝒜 α₀ hα₀𝒜).1.le
    have hlev : K ≤ 2 * sc xr N := by
      rcases hact with h | h
      · have h1 := lngB_inh_enc_centre hH hD hN hL3 hA (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.2.2 hu0 (h𝒜 α₀ hα₀𝒜).2.2.1 h
        have h2 := lngB_inh_enc_level hH hD hα₀n (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.1 mi
        calc K ≤ Sparse.level (par D) (before D H n) (entry D H) D.γ u mi := min_le_left _ _
          _ = Sparse.level (par D) (before D H α₀) (entry D H) D.γ u mi := h2
          _ ≤ 2 * (par D).Wr := h1
          _ = 2 * sc xr N := rfl
      · have h1 := lngB_inh_enc_centre hH hD hN hL3 hA (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.2.2 hu0 (h𝒜 α₀ hα₀𝒜).2.2.1 h
        have h2 := lngB_inh_enc_level hH hD hα₀n (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.1 ml
        calc K ≤ Sparse.level (par D) (before D H n) (entry D H) D.γ u ml := min_le_right _ _
          _ = Sparse.level (par D) (before D H α₀) (entry D H) D.γ u ml := h2
          _ ≤ 2 * (par D).Wr := h1
          _ = 2 * sc xr N := rfl
    have hdist : ‖mi - ml‖ ≤ 3 * rel :=
      ec_mark_diff_le (sc xT N) u hHs hu0 (hu2 α₀ hα₀𝒜) (D.γ u i) (D.γ u l)
    have hrel0 : 0 ≤ rel := add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hHs.le)
    have hmin := ec_min_bound (d := ‖mi - ml‖) (rel := rel) (K := K) hW hK1 hlev hrel0 hdist
    have hKR : K ≤ R := hlev.trans (by linarith)
    rw [ite_eq_left hKR]
    have hB_le : B ≤ 2 * (L2 + 2 * L) * (12 * (min rel K / K ^ 2)) * pF := by
      rw [hB]
      have h3 : 2 * (L2 + 2 * L) * min ‖mi - ml‖ (sc xr N) / (sc xr N) ^ 2 =
          2 * (L2 + 2 * L) * (min ‖mi - ml‖ (sc xr N) / (sc xr N) ^ 2) := by ring
      rw [h3]
      apply mul_le_mul_of_nonneg_right _ hpF0
      exact mul_le_mul_of_nonneg_left hmin (by linarith)
    calc _ ≤ 2 * B := hsumabs
      _ ≤ 2 * (2 * (L2 + 2 * L) * (12 * (min rel K / K ^ 2)) * pF) := mul_le_mul_of_nonneg_left hB_le (by norm_num)
      _ = 48 * (L2 + 2 * L) * (pF * min rel K / K ^ 2) := by ring
  · have hz : ∑ α ∈ 𝒜, (ec_G (sc xT N) (sc xr N) (cc α) mi u v - ec_G (sc xT N) (sc xr N) (cc α) ml u v) = 0 :=
      Finset.sum_eq_zero fun α hα => hzero α hα (fun hc => hT ⟨α, Finset.mem_filter.2 ⟨hα, hc⟩⟩)
    rw [hz, abs_zero]
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith))
    split_ifs
    · exact div_nonneg (mul_nonneg hpF0 (le_min (add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hHs.le))
        (by linarith))) (sq_nonneg _)
    · exact le_refl 0

end ChaosF.Proofs
