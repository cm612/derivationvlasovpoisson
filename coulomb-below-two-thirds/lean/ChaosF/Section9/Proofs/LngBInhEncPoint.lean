module

public import ChaosF.Section9.Proofs.LngBInhEncPair

/-! # Part F, Section 9: pointwise bound for the total encounter derivative (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The derivative of the label `l` at the centre `c`, with the force of `i` on `l`. -/
noncomputable def lngB_inh_Gr (D : Block N) (u : ℝ) (c : Phase) (i l : Fin N) : ℝ :=
  ec_G (sc xT N) (sc xr N) c (Sparse.mark (sc xT N) 0 u (D.γ u l)) u
    (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))

/-- The integrand of the pair term of `sparseSum` at the radius `R`. -/
noncomputable def lngB_inh_T (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) (i j : Fin N) : ℝ :=
  if Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i j ≤ R then
    Sparse.pairF D.ζ D.ε (D.γ u) i j * min (Sparse.relSize (sc xT N) (D.γ u i) (D.γ u j))
      (Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i j) /
      (Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i j) ^ 2
  else 0

/-- The lower bound `W_r ≤ K_ij` for the pair level. -/
lemma lngB_inh_enc_K_ge (D : Block N) (H : Entries N) (hN : 2 ≤ N) (A : Finset (Fin N)) (u : ℝ) (i l : Fin N) :
    sc xr N ≤ Sparse.pairLevel (par D) A (entry D H) D.γ u i l := by
  have hpar := lngB_inh_enc_par_pos D hN
  have hR1 : 0 < (par D).R1 N := lp_R1_pos N (by exact_mod_cast hN) D.β D.k
  exact le_min (sl_ge (par D) A (entry D H) D.γ u _ hpar.1 hpar.2.1 hR1)
    (sl_ge (par D) A (entry D H) D.γ u _ hpar.1 hpar.2.1 hR1)

/-- **The point estimate (item b4).** At a time `u < t_α` for all `α ∈ 𝒜`, the sum over the entries of the derivatives over the
current set is bounded by the pair term of `sparseSum` and by the external term of `extB`. -/
theorem lngB_inh_enc_point {L L2 : ℝ} (hL0 : 0 ≤ L) (hL20 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖)
    {D : Block N} {H : Entries N} (hH : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (hL3 : 3 ≤ logScale N ^ 2) {cA C₁ : ℝ} {mA : ℕ} (hA : (par D).Admissible N cA C₁ mA)
    {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (𝒜 : Finset ℕ) (jj : ℕ → Fin N)
    (h𝒜 : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ grp D (H.rep α) ∧ ¬ Marked D H α (H.time α) (jj α))
    {R : ℝ} (hR : 2 * sc xr N ≤ R) (hS : cur D H u ⊆ before D H n) :
    ∑ α ∈ 𝒜, ∑ i ∈ cur D H u, ec_gi D (sc xT N) (sc xr N) (lngB_inh_cen D jj α) i u ≤
      48 * (L2 + 2 * L) * (∑ i ∈ before D H n, ∑ j ∈ before D H n, if i < j then lngB_inh_T D H n R u i j else 0) +
      2 * L / sc xr N * ∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u),
        Sparse.pairF D.ζ D.ε (D.γ u) i j := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc xT N := Real.rpow_pos_of_pos hNpos _
  have hW : 0 < sc xr N := Real.rpow_pos_of_pos hNpos _
  have hq := ec_charge_nonneg N
  have hT0 : ∀ i j, 0 ≤ lngB_inh_T D H n R u i j := by
    intro i j
    unfold lngB_inh_T
    split_ifs with h
    · have hpF : 0 ≤ Sparse.pairF D.ζ D.ε (D.γ u) i j := by
        unfold Sparse.pairF
        exact mul_nonneg hq (norm_nonneg _)
      exact div_nonneg (mul_nonneg hpF (le_min (add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hHs.le))
        (le_trans hW.le (lngB_inh_enc_K_ge D H hN _ u i j)))) (sq_nonneg _)
    · exact le_refl 0
  have hg0 : ∀ i j, 0 ≤ (if i < j then 48 * (L2 + 2 * L) * lngB_inh_T D H n R u i j else 0) := by
    intro i j
    split_ifs
    · exact mul_nonneg (by linarith) (hT0 i j)
    · exact le_refl 0
  -- the pair symmetrisation, for each entry
  have hA1 : ∀ α ∈ 𝒜, ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i, lngB_inh_Gl D u (lngB_inh_cen D jj α) i l =
      ∑ i ∈ cur D H u, ∑ l ∈ cur D H u,
        (if i < l then lngB_inh_Gl D u (lngB_inh_cen D jj α) i l - lngB_inh_Gr D u (lngB_inh_cen D jj α) i l else 0) := by
    intro α _
    have hk : ∀ i l : Fin N, coreForce D.ζ D.ε ((D.γ u l).1 - (D.γ u i).1) =
        -coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1) := by
      intro i l
      rw [← coreForce_neg, neg_sub]
    have h := ec_pair_sym (cur D H u)
      (fun i a => ec_G (sc xT N) (sc xr N) (lngB_inh_cen D jj α) (Sparse.mark (sc xT N) 0 u (D.γ u i)) u (charge N • a))
      (fun i l => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))
      (fun l a => by simp only [smul_neg, ec_G_neg]) hk
    simp only [Finset.sum_filter] at h
    exact h
  -- the internal part
  have hI1 : |∑ α ∈ 𝒜, ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i, lngB_inh_Gl D u (lngB_inh_cen D jj α) i l| ≤
      48 * (L2 + 2 * L) * ∑ i ∈ before D H n, ∑ j ∈ before D H n, (if i < j then lngB_inh_T D H n R u i j else 0) := by
    rw [Finset.sum_congr rfl hA1]
    calc _ = |∑ i ∈ cur D H u, ∑ l ∈ cur D H u, ∑ α ∈ 𝒜,
          (if i < l then lngB_inh_Gl D u (lngB_inh_cen D jj α) i l - lngB_inh_Gr D u (lngB_inh_cen D jj α) i l else 0)| := by
          congr 1
          calc _ = ∑ i ∈ cur D H u, ∑ α ∈ 𝒜, ∑ l ∈ cur D H u,
                (if i < l then lngB_inh_Gl D u (lngB_inh_cen D jj α) i l - lngB_inh_Gr D u (lngB_inh_cen D jj α) i l else 0) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ i ∈ cur D H u, |∑ l ∈ cur D H u, ∑ α ∈ 𝒜,
          (if i < l then lngB_inh_Gl D u (lngB_inh_cen D jj α) i l - lngB_inh_Gr D u (lngB_inh_cen D jj α) i l else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ cur D H u, ∑ l ∈ cur D H u, |∑ α ∈ 𝒜,
          (if i < l then lngB_inh_Gl D u (lngB_inh_cen D jj α) i l - lngB_inh_Gr D u (lngB_inh_cen D jj α) i l else 0)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ cur D H u, ∑ l ∈ cur D H u, (if i < l then 48 * (L2 + 2 * L) * lngB_inh_T D H n R u i l else 0) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro l _
          by_cases h : i < l
          · simp only [h, ite_true]
            exact lngB_inh_enc_pair hL0 hL20 hL hL2 hH hD hN hL3 hA hu0 𝒜 jj h𝒜 hR
          · simp [h]
      _ ≤ ∑ i ∈ before D H n, ∑ l ∈ before D H n, (if i < l then 48 * (L2 + 2 * L) * lngB_inh_T D H n R u i l else 0) := by
          calc _ ≤ ∑ i ∈ cur D H u, ∑ l ∈ before D H n, (if i < l then 48 * (L2 + 2 * L) * lngB_inh_T D H n R u i l else 0) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hS (fun l _ _ => hg0 i l)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => Finset.sum_nonneg fun l _ => hg0 i l)
      _ = 48 * (L2 + 2 * L) * ∑ i ∈ before D H n, ∑ j ∈ before D H n, (if i < j then lngB_inh_T D H n R u i j else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i < j <;> simp [h]
  -- the external part
  have hI2 : |∑ α ∈ 𝒜, ∑ i ∈ cur D H u, ∑ l ∈ Finset.univ.filter (fun j => j ∉ cur D H u), lngB_inh_Gl D u (lngB_inh_cen D jj α) i l| ≤
      2 * L / sc xr N * ∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u),
        Sparse.pairF D.ζ D.ε (D.γ u) i j := by
    calc _ = |∑ i ∈ cur D H u, ∑ α ∈ 𝒜, ∑ l ∈ Finset.univ.filter (fun j => j ∉ cur D H u), lngB_inh_Gl D u (lngB_inh_cen D jj α) i l| := by
          rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ cur D H u, |∑ α ∈ 𝒜, ∑ l ∈ Finset.univ.filter (fun j => j ∉ cur D H u), lngB_inh_Gl D u (lngB_inh_cen D jj α) i l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ cur D H u, 2 * L / sc xr N * ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u),
          Sparse.pairF D.ζ D.ε (D.γ u) i j :=
          Finset.sum_le_sum fun i _ => lngB_inh_enc_ext hL0 hL hH hD hN hu0 𝒜 jj h𝒜 i _
      _ = _ := (Finset.mul_sum _ _ _).symm
  -- splitting the sum
  have hsplit : ∑ α ∈ 𝒜, ∑ i ∈ cur D H u, ec_gi D (sc xT N) (sc xr N) (lngB_inh_cen D jj α) i u =
      ∑ α ∈ 𝒜, ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i, lngB_inh_Gl D u (lngB_inh_cen D jj α) i l +
      ∑ α ∈ 𝒜, ∑ i ∈ cur D H u, ∑ l ∈ Finset.univ.filter (fun j => j ∉ cur D H u), lngB_inh_Gl D u (lngB_inh_cen D jj α) i l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ec_gi_eq_sum]
    exact ec_split_erase2 hi (fun l => lngB_inh_Gl D u (lngB_inh_cen D jj α) i l)
  rw [hsplit]
  exact (add_le_add (le_abs_self _) (le_abs_self _)).trans (add_le_add hI1 hI2)

end ChaosF.Proofs
