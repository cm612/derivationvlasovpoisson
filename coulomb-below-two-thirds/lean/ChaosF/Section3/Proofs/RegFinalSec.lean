module

public import ChaosF.Section3.Proofs.RegFinalExt
public import ChaosF.Section3.Proofs.RegSecA

/-! # Part F, Section 3: the secondary clause of `RegularBounds` (FILE RegFinalSec, prefix `rfs_`, `rf_sec`)

For a secondary label `j` with group `A = grp j`, the velocity difference is bounded by the projected virial bound
`rsa_vel_bound`. Each exterior force of a label `i ∈ A` on the labels outside `A` is split pair by pair, as in `rf_ext`:
a pair at distance `> b` is an absolute force test, a current label at distance `≤ b` is in the mixed impulse `A`,
a displaced label at distance `≤ b` is in the impulse `C`, and a regular partner is in `crossI`. All these integrals
are taken up to the entry of the group, which is common to the group (`rh_grp`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-! ## Sums and indicators -/

lemma rfs_sum_mem (S : Finset (Fin N)) (g : Fin N → ℝ) :
    ∑ x ∈ S, g x = ∑ x, if x ∈ S then g x else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma rfs_filter_sum (S : Finset (Fin N)) (Q : Fin N → Prop) [DecidablePred Q] (g : Fin N → ℝ) :
    ∑ x ∈ S.filter Q, g x = ∑ x, if (x ∈ S ∧ Q x) then g x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp [Finset.mem_filter]

lemma rfs_ite_nonneg {x : ℝ} (hx : 0 ≤ x) (P : Prop) [Decidable P] : 0 ≤ (if P then x else 0) := by
  split_ifs <;> linarith

lemma rfs_ite4 {A P1 P2 P3 P4 : Prop} [Decidable A] [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] {x : ℝ} (hx : 0 ≤ x) (h : A → P1 ∨ P2 ∨ P3 ∨ P4) :
    (if A then x else 0) ≤ (if P1 then x else 0) + (if P2 then x else 0) + (if P3 then x else 0) +
      (if P4 then x else 0) := by
  by_cases hA : A
  · rw [if_pos hA]
    rcases h hA with h1 | h1 | h1 | h1 <;> split_ifs <;> first | linarith | (exfalso; tauto)
  · rw [if_neg hA]; split_ifs <;> linarith

/-- The pair force of `i` on `l ∉ grp i` is at most its four classes (far, mixed, displaced, partner). -/
lemma rfs_pt (D : Block N) (H : Entries N) (hN1 : 1 ≤ N) (i l : Fin N) (s : ℝ) (hl : l ∉ D.grp i) :
    D.F s i l ≤ (if sc eb N < D.r s i l then D.F s i l else 0) +
      (if (l ∈ H.cur D s ∧ l ≠ i ∧ D.r s l i ≤ D.bj i) then D.F s i l else 0) +
      (if (H.Displaced D s l ∧ (l ∉ D.grp i ∧ D.r s l i ≤ sc eb N)) then D.F s i l else 0) +
      (if l ∈ H.partners D s i then D.F s i l else 0) := by
  have hx := rg_F_nonneg D s i l
  have hli : l ≠ i := fun h => hl (by rw [h]; exact rs_self_mem D i)
  have hdisj : sc eb N < D.r s i l ∨
      (l ∈ H.cur D s ∧ l ≠ i ∧ D.r s l i ≤ D.bj i) ∨
      (H.Displaced D s l ∧ (l ∉ D.grp i ∧ D.r s l i ≤ sc eb N)) ∨
      l ∈ H.partners D s i := by
    by_cases hr : sc eb N < D.r s i l
    · exact Or.inl hr
    have hr' : D.r s i l ≤ sc eb N := not_lt.1 hr
    by_cases hc : l ∈ H.cur D s
    · exact Or.inr (Or.inl ⟨hc, hli, by rw [rfd_r_symm D s l i]; exact hr'.trans (rfe_eb_le_bj D hN1 i)⟩)
    by_cases hd : H.Displaced D s l
    · exact Or.inr (Or.inr (Or.inl ⟨hd, hl, by rw [rfd_r_symm D s l i]; exact hr'⟩))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hl, hd, hr'⟩)))
  have h := rfs_ite4 (A := True) (P1 := sc eb N < D.r s i l)
    (P2 := l ∈ H.cur D s ∧ l ≠ i ∧ D.r s l i ≤ D.bj i)
    (P3 := H.Displaced D s l ∧ (l ∉ D.grp i ∧ D.r s l i ≤ sc eb N)) (P4 := l ∈ H.partners D s i) hx
    (fun _ => hdisj)
  rw [if_pos trivial] at h
  exact h

/-! ## Conversions of the mixed and displaced impulses to rows -/

/-- The mixed impulse `A` of `i`, as a row of pair forces. -/
lemma rfs_A_eq (D : Block N) (H : Entries N) (i : Fin N) {u : ℝ} (hue : u ≤ H.entry D i) :
    ∫ s in (0:ℝ)..u, ∑ l, (if (l ∈ H.cur D s ∧ l ≠ i ∧ D.r s l i ≤ D.bj i) then D.F s i l else 0) = H.A D u i := by
  unfold Entries.A
  rw [min_eq_left hue]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [rfs_filter_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rfd_F_symm D s i l]

/-- The displaced impulse `C` of `i`, as a row of pair forces. -/
lemma rfs_C_eq (D : Block N) (H : Entries N) (i : Fin N) {u : ℝ} (hue : u ≤ H.entry D i) :
    ∫ s in (0:ℝ)..u, ∑ l, (if (H.Displaced D s l ∧ (l ∉ D.grp i ∧ D.r s l i ≤ sc eb N)) then D.F s i l else 0) =
      H.Cimp D u i := by
  unfold Entries.Cimp
  rw [min_eq_left hue]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rfd_F_symm D s i l]

/-- The absolute test on the pairs at distance `> b` from `i`. -/
lemma rfs_small (N : ℕ) (hN : 1 ≤ N) : (N:ℝ) ^ (-10:ℝ) ≤ sc eH N := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [eH, eta])

lemma rfs_g_bound (hC : ChaosData T pad Cf cf f) (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 D.tf) : ‖rsa_g D f j s‖ ≤ Cf := by
  unfold rsa_g
  exact rg_E_bound hC (rg_shift_mem D hD hpad hs) (D.bar s j)

lemma rfs_ext_norm (D : Block N) (A : Finset (Fin N)) (s : ℝ) (i : Fin N) :
    ‖rsa_ext D A s i‖ ≤ ∑ l ∈ Finset.univ \ A, D.F s i l := by
  unfold rsa_ext
  exact rsa_norm_smul_sum_le (charge N) (sv_charge_nonneg N) _ _

/-! ## The integrated row bound -/

/-- **The row bound.** For a label `i` whose group entry is at least `u`, the integral of the exterior pair forces of
`i` on the labels outside its group, up to `u`, is at most `CR (u + N^{-10}) + A_i(u) + C_i(u) + sc eH` (the last term
from the regular partners, `rx_whole`). -/
lemma rfs_row_bound (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hN2 : 2 ≤ N) (hH : H.IsHistory D)
    {Λ CR : ℝ} (hF : D.ForceTests f Λ CR) (i : Fin N) (S : Finset (Fin N)) (hS : ∀ l, l ∈ S ↔ l ∉ D.grp i)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) (hue : u ≤ H.entry D i) (hcr : H.crossI D 0 u i ≤ sc eH N) :
    ∫ s in (0:ℝ)..u, ∑ l ∈ S, D.F s i l ≤
      CR * (u - 0 + (N:ℝ) ^ (-10:ℝ)) + H.A D u i + H.Cimp D u i + sc eH N := by
  have hN1 : 1 ≤ N := by omega
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hpt : ∀ s, ∑ l ∈ S, D.F s i l ≤
      (∑ l, if sc eb N < D.r s i l then D.F s i l else 0) +
      (∑ l, if (l ∈ H.cur D s ∧ l ≠ i ∧ D.r s l i ≤ D.bj i) then D.F s i l else 0) +
      (∑ l, if (H.Displaced D s l ∧ (l ∉ D.grp i ∧ D.r s l i ≤ sc eb N)) then D.F s i l else 0) +
      (∑ l, if l ∈ H.partners D s i then D.F s i l else 0) := by
    intro s
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ l ∈ S, D.F s i l
        ≤ ∑ l ∈ S, ((if sc eb N < D.r s i l then D.F s i l else 0) +
            (if (l ∈ H.cur D s ∧ l ≠ i ∧ D.r s l i ≤ D.bj i) then D.F s i l else 0) +
            (if (H.Displaced D s l ∧ (l ∉ D.grp i ∧ D.r s l i ≤ sc eb N)) then D.F s i l else 0) +
            (if l ∈ H.partners D s i then D.F s i l else 0)) :=
          Finset.sum_le_sum fun l hl => rfs_pt D H hN1 i l s ((hS l).1 hl)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => by
          have := rg_F_nonneg D s i l
          split_ifs <;> linarith
  have hc1 : IntervalIntegrable (fun s => ∑ l ∈ S, D.F s i l) volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume)
      ((continuousOn_finsetSum _ fun l _ => phys_F D hD hN2 i l).mono hsub)
  have hr1 := rfe_row_int D hD hN2 hu i (fun v l => sc eb N < D.r v i l)
    (fun l => rfe_gt_meas D hD hN2 _ i l)
  have hr2 := rfe_row_int D hD hN2 hu i (fun v l => l ∈ H.cur D v ∧ l ≠ i ∧ D.r v l i ≤ D.bj i)
    (fun l => rfe_and_meas _ (rfe_cur_meas D H l)
      (rfe_and_meas _ (rfe_const_meas D (l ≠ i)) (rfe_le_meas D hD hN2 (D.bj i) l i)))
  have hr3 := rfe_row_int D hD hN2 hu i
    (fun v l => H.Displaced D v l ∧ (l ∉ D.grp i ∧ D.r v l i ≤ sc eb N))
    (fun l => rfe_and_meas _ (rbc_disp_meas D hD hN2 H hH.range l)
      (rfe_and_meas _ (rfe_const_meas D (l ∉ D.grp i)) (rfe_le_meas D hD hN2 (sc eb N) l i)))
  have hr4 := rfe_row_int D hD hN2 hu i (fun v l => l ∈ H.partners D v i)
    (fun l => rfe_partner_meas D hD hN2 H hH.range i l)
  have hInt := intervalIntegral.integral_mono_on hu.1 hc1 (((hr1.add hr2).add hr3).add hr4)
    (fun s _ => hpt s)
  rw [intervalIntegral.integral_add (((hr1.add hr2).add hr3)) hr4,
    intervalIntegral.integral_add ((hr1.add hr2)) hr3, intervalIntegral.integral_add hr1 hr2] at hInt
  have e1 : ∫ s in (0:ℝ)..u, (∑ l, if sc eb N < D.r s i l then D.F s i l else 0) ≤
      CR * (u - 0 + (N:ℝ) ^ (-10:ℝ)) :=
    (intervalIntegral.integral_congr fun s _ => rfe_abs_eq D hN1 s i).trans_le
      (hF.absolute i 0 ⟨le_rfl, hD.range.1⟩ u hu)
  have e2 := rfs_A_eq D H i hue
  have e3 := rfs_C_eq D H i hue
  have e4 : ∫ s in (0:ℝ)..u, (∑ l, if l ∈ H.partners D s i then D.F s i l else 0) = H.crossI D 0 u i :=
    intervalIntegral.integral_congr fun s _ => (rfs_sum_mem _ _).symm
  linarith [hInt, e1, e2, e3, e4, hcr]

/-! ## The square root of the charge over the core radius -/

lemma rfs_sqrt_le (β : ℝ) (hβ : BetaRange β) (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (charge N / coreRadius β N) ≤ sc (-1305 / 10000) N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq : charge N / coreRadius β N = sc (β - 1) N := by
    unfold sc charge coreRadius
    rw [Real.rpow_sub hNr, Real.rpow_neg hNr.le, Real.rpow_one]
    field_simp
  have hsq : sc (-1305 / 10000) N ^ 2 = sc (2 * (-1305 / 10000)) N := by
    unfold sc
    rw [sq, ← Real.rpow_add hNr]
    congr 1
    ring
  have hle : sc (β - 1) N ≤ sc (2 * (-1305 / 10000)) N :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])
  calc Real.sqrt (charge N / coreRadius β N) = Real.sqrt (sc (β - 1) N) := by rw [hq]
    _ ≤ Real.sqrt (sc (-1305 / 10000) N ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; exact hle)
    _ = sc (-1305 / 10000) N := Real.sqrt_sq (Real.rpow_nonneg hNr.le _)

/-! ## The secondary clause -/

/-- **The secondary clause**: a secondary label whose velocity has left the guard satisfies `sc eds ≤ C Y'`. -/
theorem rf_sec (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ m₁ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      D.ForceTests f (CR * logScale N ^ m₁) CR → ∀ H : Entries N, H.IsHistory D → rb_Hyp D H D.tf →
        ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → D.kind j = Cls.secondary →
          sc eds N / 2 ≤ ‖(D.γ u j).2 - (D.bar u j).2‖ → sc eds N ≤ C * H.Ysec D u j := by
  obtain ⟨K, hK, hX⟩ := rx_whole T pad Cf cf
  refine ⟨K, hK, fun m₀ m₁ CR hCR => ?_⟩
  obtain ⟨c, hc, Nx, hX'⟩ := hX m₀ CR hCR
  obtain ⟨Cv, hCv, hv⟩ := rsa_vel_bound (max m₀ 1) (le_max_right _ _)
  have hMnn : 0 ≤ 2 * |Cf| + 3 * CR + 1 := by linarith [abs_nonneg Cf]
  obtain ⟨N₁, hN₁⟩ := rg_pow_small (-1305 / 10000) eds (8 * Cv) 1 (by norm_num [eds, eta])
    (by linarith) one_pos
  obtain ⟨N₂, hN₂⟩ := rg_pow_small eH eds (8 * Cv * m₀ * (2 * |Cf| + 3 * CR + 1)) 1
    (by norm_num [eH, eds, eta]) (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hMnn) one_pos
  refine ⟨4 * Cv, by linarith, max (max Nx N₁) (max N₂ 2), fun f hC N hN D hD hpad hm hR hF H hH hyp u hu j hj hkj hhalf => ?_⟩
  have hNx : Nx ≤ N := by omega
  have hN1' : N₁ ≤ N := by omega
  have hN2' : N₂ ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub' : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  -- the secondary label is not omitted, since `u > 0` there
  have hjO : j ∉ D.O := by
    intro hO
    have he : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hO]
    rw [he] at hj
    have hu0 : u = 0 := le_antisymm hj hu.1
    subst hu0
    rw [rg_bar_zero D hD hpad j, sub_self, norm_zero] at hhalf
    linarith [rs_sc_pos eds N hN1]
  have hcard : (D.grp j).card ≤ m₀ := hR.size j hjO
  have hV := hv T pad Cf cf N f D hC hD hN2 hpad j hu (le_trans hcard (le_max_left _ _))
  -- the pointwise bound of the group velocity forces
  have hrow : ∀ i ∈ D.grp j, ∀ s ∈ Icc 0 u,
      ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖ ≤ |Cf| + ∑ l ∈ Finset.univ \ D.grp j, D.F s i l := by
    intro i _ s hs
    have hs' : s ∈ Icc 0 D.tf := ⟨hs.1, hs.2.trans hu.2⟩
    have h1 := rfs_ext_norm D (D.grp j) s i
    have h2 := rfs_g_bound hC D hD hpad j hs'
    have h3 := norm_sub_le (rsa_ext D (D.grp j) s i) (rsa_g D f j s)
    have h4 := le_abs_self Cf
    linarith
  have hLcont : IntervalIntegrable (fun s => ∑ i ∈ D.grp j, ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖)
      volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume) (continuousOn_finsetSum _ fun i hi =>
      (((rsa_ext_cont D hD hN2 _ hi).sub (rsa_g_cont hC D hD hpad j)).norm).mono hsub')
  have hRcont : ∀ i ∈ D.grp j, IntervalIntegrable (fun s => ∑ l ∈ Finset.univ \ D.grp j, D.F s i l) volume 0 u :=
    fun i _ => ContinuousOn.intervalIntegrable (μ := volume)
      ((continuousOn_finsetSum _ fun l _ => phys_F D hD hN2 i l).mono hsub')
  have hRcontC : ∀ i, ContinuousOn (fun s => ∑ l ∈ Finset.univ \ D.grp j, D.F s i l) (Icc 0 D.tf) :=
    fun i => continuousOn_finsetSum _ fun l _ => phys_F D hD hN2 i l
  have hRHS : IntervalIntegrable (fun s => ∑ i ∈ D.grp j, (|Cf| + ∑ l ∈ Finset.univ \ D.grp j, D.F s i l))
      volume 0 u :=
    ContinuousOn.intervalIntegrable (μ := volume) ((continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.add (hRcontC i)).mono hsub')
  have hmono := intervalIntegral.integral_mono_on hu.1 hLcont hRHS
    (fun s hs => Finset.sum_le_sum fun i hi => hrow i hi s hs)
  have hsplit : ∫ s in (0:ℝ)..u, ∑ i ∈ D.grp j, (|Cf| + ∑ l ∈ Finset.univ \ D.grp j, D.F s i l)
      = ∑ i ∈ D.grp j, (|Cf| * u + ∫ s in (0:ℝ)..u, ∑ l ∈ Finset.univ \ D.grp j, D.F s i l) := by
    rw [intervalIntegral.integral_finsetSum fun i hi => intervalIntegrable_const.add (hRcont i hi)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (hRcont i hi), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  have hbd : ∑ i ∈ D.grp j, (|Cf| * u + ∫ s in (0:ℝ)..u, ∑ l ∈ Finset.univ \ D.grp j, D.F s i l)
      ≤ ∑ i ∈ D.grp j, ((2 * |Cf| + 3 * CR + 1) * sc eH N + (H.A D u i + H.Cimp D u i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hki, hgi, -, hei⟩ := rh_grp D hD H hi
    have hue : u ≤ H.entry D i := by rw [hei]; exact hj
    have hS : ∀ l, l ∈ Finset.univ \ D.grp j ↔ l ∉ D.grp i := fun l => by rw [hgi]; simp
    have hcr : H.crossI D 0 u i ≤ sc eH N := by
      have h1 := (hX' f hC N hNx D hD hpad hm hR H hH D.tf hyp le_rfl i u hu hue).2.1 (hki.trans hkj)
      have hsc0 : 0 ≤ sc (-c) N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hsc1 : sc (-c) N ≤ 1 := by
        unfold sc
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
      have hscH : 0 ≤ sc eH N := (rs_sc_pos eH N hN1).le
      calc H.crossI D 0 u i ≤ sc (-c) N * min (sc eH N) (sc eds N) := h1
        _ ≤ sc (-c) N * sc eH N := mul_le_mul_of_nonneg_left (min_le_left _ _) hsc0
        _ ≤ 1 * sc eH N := mul_le_mul_of_nonneg_right hsc1 hscH
        _ = sc eH N := one_mul _
    have hrb := rfs_row_bound D H hD hN2 hH hF i (Finset.univ \ D.grp j) hS hu hue hcr
    have hu2 : u ≤ 2 * sc eH N := le_trans hu.2 hD.range.2
    have hsm := rfs_small N hN1
    have h1 : |Cf| * u ≤ |Cf| * (2 * sc eH N) := mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)
    have h2 : CR * (u - 0 + (N:ℝ) ^ (-10:ℝ)) ≤ CR * (3 * sc eH N) :=
      mul_le_mul_of_nonneg_left (by linarith [hu2]) hCR.le
    linarith
  have hI : ∫ s in (0:ℝ)..u, ∑ i ∈ D.grp j, ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖
      ≤ (m₀:ℝ) * (2 * |Cf| + 3 * CR + 1) * sc eH N + H.Ysec D u j := by
    have hcardR : ((D.grp j).card : ℝ) ≤ m₀ := by exact_mod_cast hcard
    have hM0 : 0 ≤ (2 * |Cf| + 3 * CR + 1) * sc eH N :=
      mul_nonneg hMnn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc _ ≤ _ := hmono
      _ = _ := hsplit
      _ ≤ _ := hbd
      _ = ((D.grp j).card : ℝ) * ((2 * |Cf| + 3 * CR + 1) * sc eH N) + H.Ysec D u j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hcardR hM0]
  have hsqD : Real.sqrt (charge N / D.ε) ≤ sc (-1305 / 10000) N := rfs_sqrt_le D.β hD.beta N hN1
  have hN₁' := hN₁ N hN1'
  have hN₂' := hN₂ N hN2'
  have hCI : Cv * (Real.sqrt (charge N / D.ε)
        + ∫ s in (0:ℝ)..u, ∑ i ∈ D.grp j, ‖rsa_ext D (D.grp j) s i - rsa_g D f j s‖)
      ≤ Cv * (sc (-1305 / 10000) N + ((m₀:ℝ) * (2 * |Cf| + 3 * CR + 1) * sc eH N + H.Ysec D u j)) :=
    mul_le_mul_of_nonneg_left (add_le_add hsqD hI) hCv.le
  have key := le_trans hhalf (le_trans hV hCI)
  linarith [key, hN₁', hN₂']

end ChaosF.Proofs
