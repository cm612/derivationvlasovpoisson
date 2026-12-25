module

public import ChaosF.Section3.Proofs.RegFinalDisp
public import ChaosF.Section3.Proofs.RegSystemVirial

/-! # Part F, Section 3: the velocity of a secondary label, exterior part (FILE RegSecA, prefix `rsa_`)

For a label `j` with group `A`, the velocity difference from the reference is the time integral of the force of the
labels of `A` (bounded by the projected virial bound `sv_projected_virial`) plus the time integral of the exterior
acceleration minus the mean field at the reference position of `j`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The exterior acceleration of the labels of `A`: the force of the labels outside `A`. -/
noncomputable def rsa_ext (D : Block N) (A : Finset (Fin N)) (v : ℝ) (i : Fin N) : Pos :=
  charge N • ∑ l ∈ Finset.univ \ A, coreForce D.ζ D.ε ((D.γ v i).1 - (D.γ v l).1)

/-- The mean field at the reference position of `j`. -/
noncomputable def rsa_g (D : Block N) (f : ℝ → Phase → ℝ) (j : Fin N) (v : ℝ) : Pos :=
  E f (D.t₀ + v) (D.bar v j).1

/-- The row sum of a pair function over the labels of `A` after `i`. -/
noncomputable def rsa_row (P : Fin N → Fin N → ℝ) (A : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ l ∈ A.filter (fun l => i < l), P i l

lemma rsa_sum_split {M : Type*} [AddCommMonoid M] (A : Finset (Fin N)) {i : Fin N} (hi : i ∈ A)
    (c : Fin N → M) :
    ∑ l ∈ Finset.univ.erase i, c l = ∑ l ∈ A.erase i, c l + ∑ l ∈ Finset.univ \ A, c l := by
  rw [← Finset.sum_union]
  · congr 1
    ext l
    by_cases hl : l = i
    · subst hl
      simp [hi]
    · by_cases hA : l ∈ A <;> simp [hl, hA]
  · rw [Finset.disjoint_left]
    intro l h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_of_mem_erase h1)

lemma rsa_ext_cont (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (A : Finset (Fin N)) {i : Fin N}
    (hi : i ∈ A) : ContinuousOn (rsa_ext D A · i) (Icc 0 D.tf) := by
  have hsum : ContinuousOn (fun s => ∑ l ∈ Finset.univ \ A,
      coreForce D.ζ D.ε ((D.γ s i).1 - (D.γ s l).1)) (Icc 0 D.tf) := by
    refine continuousOn_finsetSum _ (fun l hl => ?_)
    have hli : i ≠ l := by
      rintro rfl
      exact (Finset.mem_sdiff.1 hl).2 hi
    have hdiff : ContinuousOn (fun v => (D.γ v i).1 - (D.γ v l).1) (Icc 0 D.tf) :=
      (phys_gamma D hD i).sub (phys_gamma D hD l)
    intro u hu
    have hx : (D.γ u i).1 - (D.γ u l).1 ≠ 0 := sub_ne_zero.2 (phys_dist D hD u hu i l hli)
    have hc := coreForce_contAt hD.cut.smooth.continuousOn (block_eps_pos D hN) hx
    exact ContinuousAt.comp_continuousWithinAt (f := fun v => (D.γ v i).1 - (D.γ v l).1) hc (hdiff u hu)
  exact ContinuousOn.smul (f := fun _ : ℝ => charge N) continuousOn_const hsum

/-- The labels of `A` move under the interior forces of `A` and the exterior acceleration `rsa_ext`, on `[0,t]`. -/
lemma rsa_isSystem (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (A : Finset (Fin N)) {t : ℝ}
    (ht0 : 0 ≤ t) (htf : t ≤ D.tf) :
    Sparse.IsSystem D.ζ D.ε A 0 t D.γ (rsa_ext D A) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 D.tf := Icc_subset_Icc_right htf
  refine ⟨fun s hs i _ j _ hij => phys_dist D hD s (hsub hs) i j hij, fun i _ s hs => ?_,
    fun i hi s hs => ?_, fun i hi => (rsa_ext_cont D hD hN A hi).mono hsub⟩
  · exact ((hD.system.position i (Finset.mem_univ _) s (hsub hs))).mono hsub
  · have h := (hD.system.velocity i (Finset.mem_univ _) s (hsub hs)).mono hsub
    refine h.congr_deriv ?_
    unfold rsa_ext
    rw [rsa_sum_split A hi, smul_add]
    simp

lemma rsa_g_cont (hC : ChaosData T pad Cf cf f) (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (j : Fin N) : ContinuousOn (rsa_g D f j) (Icc 0 D.tf) :=
  rbv_E_cont hC hD.start hD.range.1 hpad (fun s => (D.bar s j).1)
    (continuous_fst.comp_continuousOn (bar_contOn D hD hpad j))

lemma rsa_pair_sum {P : Fin N → Fin N → ℝ} (hP : ∀ i l, 0 ≤ P i l) (hsym : ∀ i l, P i l = P l i)
    (A : Finset (Fin N)) {j : Fin N} (hj : j ∈ A) :
    ∑ i ∈ A.erase j, P j i ≤ 2 * ∑ i ∈ A, rsa_row P A i := by
  have hgnn : ∀ i, 0 ≤ rsa_row P A i := fun i => Finset.sum_nonneg fun l _ => hP i l
  have hsplit : ∀ i ∈ A.erase j, P j i = (if j < i then P j i else 0) + (if i < j then P i j else 0) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add, hsym j i]
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ A.erase j, (if j < i then P j i else 0) ≤ ∑ i ∈ A, rsa_row P A i := by
    calc ∑ i ∈ A.erase j, (if j < i then P j i else 0)
        = ∑ i ∈ (A.erase j).filter (fun i => j < i), P j i := (Finset.sum_filter _ _).symm
      _ ≤ ∑ i ∈ A.filter (fun i => j < i), P j i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨Finset.mem_of_mem_erase hx.1, hx.2⟩
          · intro x _ _
            exact hP j x
      _ = rsa_row P A j := rfl
      _ ≤ ∑ i ∈ A, rsa_row P A i := Finset.single_le_sum (fun i _ => hgnn i) hj
  have h2 : ∑ i ∈ A.erase j, (if i < j then P i j else 0) ≤ ∑ i ∈ A, rsa_row P A i := by
    calc ∑ i ∈ A.erase j, (if i < j then P i j else 0)
        ≤ ∑ i ∈ A.erase j, rsa_row P A i := Finset.sum_le_sum fun i hi => by
          split_ifs with h
          · exact Finset.single_le_sum (f := fun l => P i l) (fun l _ => hP i l)
              (Finset.mem_filter.2 ⟨hj, h⟩)
          · exact hgnn i
      _ ≤ ∑ i ∈ A, rsa_row P A i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => hgnn i)
  linarith

/-- The velocity difference of `j` from its reference, as the time integral of the force minus the mean field. -/
lemma rsa_vel_ftc (D : Block N) (hC : ChaosData T pad Cf cf f) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    (D.γ u j).2 - (D.bar u j).2 = ∫ s in (0 : ℝ)..u,
      ((charge N • ∑ l ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s l).1)) - rsa_g D f j s) := by
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hint1 := ContinuousOn.intervalIntegrable (μ := volume) ((rbv_force_cont hD hN j).mono hsub)
  have hint2 := ContinuousOn.intervalIntegrable (μ := volume) ((rsa_g_cont hC D hD hpad j).mono hsub)
  have e1 := rbv_vel_ftc hD hN j hu
  have e2 : (D.bar u j).2 - (D.γ 0 j).2 = ∫ s in (0 : ℝ)..u, rsa_g D f j s := by
    rw [← rg_bar_zero D hD hpad j]
    exact rbv_bar_ftc hD hpad hC j hu
  rw [intervalIntegral.integral_sub hint1 hint2]
  have key : (D.γ u j).2 - (D.bar u j).2 = ((D.γ u j).2 - (D.γ 0 j).2) - ((D.bar u j).2 - (D.γ 0 j).2) := by
    abel
  rw [key, e1, e2]

/-- The integrand of the velocity identity, split into the force of the labels of `A` and the exterior part. -/
lemma rsa_pt (D : Block N) (f : ℝ → Phase → ℝ) (j : Fin N) (s : ℝ) :
    (charge N • ∑ l ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s l).1)) - rsa_g D f j s
      = (charge N • ∑ i ∈ (D.grp j).erase j, coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1))
        + (rsa_ext D (D.grp j) s j - rsa_g D f j s) := by
  rw [rsa_sum_split (D.grp j) (rs_self_mem D j), smul_add]
  unfold rsa_ext
  abel

lemma rsa_norm_smul_sum_le {ι : Type*} (c : ℝ) (hc : 0 ≤ c) (s : Finset ι) (x : ι → Pos) :
    ‖c • ∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, c * ‖x i‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc

/-- Pointwise: the force of the group of `j` on `j` is at most the pair forces inside the group, plus the exterior part. -/
lemma rsa_pt_bound (D : Block N) (f : ℝ → Phase → ℝ) (j : Fin N) (s : ℝ) :
    ‖(charge N • ∑ l ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s l).1)) - rsa_g D f j s‖
      ≤ ∑ i ∈ (D.grp j).erase j, D.F s j i + ‖rsa_ext D (D.grp j) s j - rsa_g D f j s‖ := by
  rw [rsa_pt D f j s]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact rsa_norm_smul_sum_le (charge N) (sv_charge_nonneg N) _ _

/-- The velocity difference, integrated: at most the time integral of the pair forces of `j` in its group plus the
time integral of the exterior part. -/
lemma rsa_vel_int (D : Block N) (hC : ChaosData T pad Cf cf f) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ (∫ s in (0 : ℝ)..u, ∑ i ∈ (D.grp j).erase j, D.F s j i)
      + ∫ s in (0 : ℝ)..u, ‖rsa_ext D (D.grp j) s j - rsa_g D f j s‖ := by
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hP : IntervalIntegrable (fun s => ∑ i ∈ (D.grp j).erase j, D.F s j i) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      ((continuousOn_finsetSum _ fun i _ => phys_F D hD hN j i).mono hsub)
  have hG : IntervalIntegrable (fun s => ‖rsa_ext D (D.grp j) s j - rsa_g D f j s‖) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      ((((rsa_ext_cont D hD hN _ (rs_self_mem D j)).sub (rsa_g_cont hC D hD hpad j)).norm).mono hsub)
  have hF : IntervalIntegrable (fun s => (charge N • ∑ l ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s l).1)) - rsa_g D f j s) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      (((rbv_force_cont hD hN j).sub (rsa_g_cont hC D hD hpad j)).mono hsub)
  rw [rsa_vel_ftc D hC hD hN hpad j hu]
  refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
  rw [← intervalIntegral.integral_add hP hG]
  exact intervalIntegral.integral_mono_on hu.1 hF.norm (hP.add hG) (fun s _ => rsa_pt_bound D f j s)

/-- The projected virial bound on the velocity difference of a label `j` with group of size at most `k`, with a
constant depending only on `k`: `‖V_j(u) − V̄_j(u)‖ ≤ C (√(charge/ε) + ∫_0^u ∑_{i∈A} ‖e_i − g‖)`, `A` the group of `j`. -/
lemma rsa_vel_bound (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (T pad Cf cf : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ)
    (D : Block N) (hC : ChaosData T pad Cf cf f) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf), (D.grp j).card ≤ k →
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ C * (Real.sqrt (charge N / D.ε)
      + ∫ s in (0 : ℝ)..u, ∑ i ∈ D.grp j, ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖) := by
  obtain ⟨Cv, hCv, hv⟩ := sv_projected_virial
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < 2 * Cv * (k : ℝ) ^ 3 := by positivity
  have hb : 0 < 2 * Cv * k + 1 := by positivity
  refine ⟨2 * Cv * (k : ℝ) ^ 3 + (2 * Cv * k + 1), by linarith,
    fun T pad Cf cf N f D hC hD hN hpad j u hu hcard => ?_⟩
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hsys := rsa_isSystem D hD hN (D.grp j) hu.1 hu.2
  have hgc : ContinuousOn (rsa_g D f j) (Icc 0 u) := (rsa_g_cont hC D hD hpad j).mono (Icc_subset_Icc_right hu.2)
  have hvir := hv D.ζ hD.cut (block_eps_pos D hN) (by omega : 1 ≤ N) (D.grp j) k hk
    (by exact_mod_cast hcard) hu.1 D.γ (rsa_ext D (D.grp j)) hsys (rsa_g D f j) hgc
  have hmem : j ∈ D.grp j := rs_self_mem D j
  set I := ∫ s in (0 : ℝ)..u, ∑ i ∈ D.grp j, ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖ with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hu.1
    (fun s _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
  -- the pair part
  have hQc : ContinuousOn (fun s => ∑ i ∈ D.grp j, rsa_row (fun a b => D.F s a b) (D.grp j) i) (Icc 0 D.tf) := by
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    unfold rsa_row
    exact continuousOn_finsetSum _ (fun l _ => phys_F D hD hN i l)
  have hQ : IntervalIntegrable (fun s => ∑ i ∈ D.grp j, rsa_row (fun a b => D.F s a b) (D.grp j) i) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume) (hQc.mono hsub)
  have hP : IntervalIntegrable (fun s => ∑ i ∈ (D.grp j).erase j, D.F s j i) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      ((continuousOn_finsetSum _ fun i _ => phys_F D hD hN j i).mono hsub)
  have hpair : (∫ s in (0 : ℝ)..u, ∑ i ∈ (D.grp j).erase j, D.F s j i)
      ≤ 2 * ∫ s in (0 : ℝ)..u, ∑ i ∈ D.grp j, rsa_row (fun a b => D.F s a b) (D.grp j) i := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hu.1 hP (hQ.const_mul 2) (fun s _ => ?_)
    exact rsa_pair_sum (fun i l => rg_F_nonneg D s i l) (fun i l => rbv_F_symm D s i l) (D.grp j) hmem
  have hvir' : (∫ s in (0 : ℝ)..u, ∑ i ∈ D.grp j, rsa_row (fun a b => D.F s a b) (D.grp j) i)
      ≤ Cv * ((k : ℝ) ^ 3 * Real.sqrt (charge N / D.ε) + k * I) := hvir
  -- the single term of the exterior part is at most the sum over the group
  have hI : IntervalIntegrable (fun s => ∑ i ∈ D.grp j, ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      ((continuousOn_finsetSum (D.grp j) (fun i hi =>
        ((rsa_ext_cont D hD hN (D.grp j) hi).sub (rsa_g_cont hC D hD hpad j)).norm)).mono hsub)
  have hG : IntervalIntegrable (fun s => ‖rsa_ext D (D.grp j) s j - rsa_g D f j s‖) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      ((((rsa_ext_cont D hD hN (D.grp j) hmem).sub (rsa_g_cont hC D hD hpad j)).norm).mono hsub)
  have hGI : (∫ s in (0 : ℝ)..u, ‖rsa_ext D (D.grp j) s j - rsa_g D f j s‖) ≤ I := by
    refine intervalIntegral.integral_mono_on hu.1 hG hI (fun s _ => ?_)
    exact Finset.single_le_sum (f := fun i => ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖)
      (fun i _ => norm_nonneg _) hmem
  have hs0 : 0 ≤ Real.sqrt (charge N / D.ε) := Real.sqrt_nonneg _
  have hcharge := sv_charge_nonneg N
  have hbound := rsa_vel_int D hC hD hN hpad j hu
  have hsum : (2 * Cv * (k : ℝ) ^ 3) * Real.sqrt (charge N / D.ε) + (2 * Cv * k + 1) * I
      ≤ (2 * Cv * (k : ℝ) ^ 3 + (2 * Cv * k + 1)) * (Real.sqrt (charge N / D.ε) + I) := by
    nlinarith
  nlinarith [hbound, hpair, hvir', hGI, hsum]

end ChaosF.Proofs
