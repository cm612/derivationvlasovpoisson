module

public import ChaosF.Section9.Proofs.LngBInhEncPoint
public import ChaosF.Section9.Proofs.LngBInhEncSum
public import ChaosF.Section9.Proofs.LngBSubsystem
public import ChaosF.Section9.Proofs.LngBExtPre
public import ChaosF.Section3.Proofs.SparseMeas

/-! # Part F, Section 9: counting encounter entries on the long prefix (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

noncomputable def lngB_inh_enc_Xs {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) : ℝ :=
  ∑ i ∈ before D H n, ∑ j ∈ (before D H n).filter (fun j => i < j ∧
      Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i j ≤ R),
    Sparse.pairF D.ζ (par D).ε (D.γ u) i j * min (Sparse.relSize (par D).H (D.γ u i) (D.γ u j))
      (Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i j) /
      Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i j ^ 2

lemma lngB_inh_T_sum_eq {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) :
    ∑ i ∈ before D H n, ∑ j ∈ before D H n, (if i < j then lngB_inh_T D H n R u i j else 0) =
      lngB_inh_enc_Xs D H n R u := by
  unfold lngB_inh_enc_Xs
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lngB_inh_T
  by_cases h₁ : i < j <;> by_cases h₂ : Sparse.pairLevel (par D) (before D H n)
    (entry D H) D.γ u i j ≤ R <;> (simp [h₁, h₂]; try rfl)

theorem lngB_inh_enc_count {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {L L2 : ℝ} (hL0 : 0 ≤ L) (hL20 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖)
    {D : Block N} {H : Entries N} (hh : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (hfree : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ sc xr N / 100)
    {cA C₁ : ℝ} {mA : ℕ} (hA : (par D).Admissible N cA C₁ mA) (hL3 : 3 ≤ logScale N ^ 2)
    {R : ℝ} (hR : 2 * sc xr N ≤ R) {n : ℕ} {t Cs : ℝ} (hp : Prefix D H Cs n t) :
    (((Finset.range (min n H.len)).filter (ByEncounter D H)).card : ℝ) ≤
      48 * (L2 + 2 * L) * Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t R +
        2 * L / sc xr N * extB D H t := by
  let A := (Finset.range (min n H.len)).filter (ByEncounter D H)
  have ht : t ∈ Icc 0 D.tf := ⟨hp.1.2.1, hp.1.2.2.1⟩
  obtain ⟨jj, hjj, hi, hcard, hsplit⟩ := lngB_inh_enc_sum D H hN hh hD hfree hp
  have hmem (α : ℕ) (ha : α ∈ A) : α < n ∧ α < H.len ∧ ByEncounter D H α := by
    obtain ⟨ha', henc⟩ := Finset.mem_filter.mp ha
    obtain ⟨han, hal⟩ := lt_min_iff.mp (Finset.mem_range.mp ha')
    exact ⟨han, hal, henc⟩
  let Y := fun u => ∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j
  have hpt (u : ℝ) (hu : u ∈ Ioo 0 t) :
      (∑ α ∈ A, lngB_inh_ga D H jj α u) ≤
        48 * (L2 + 2 * L) * lngB_inh_enc_Xs D H n R u + 2 * L / sc xr N * Y u := by
    have hcur := lngB_cur_subset D H hh hp.1 hu.2
    have hact : ∀ α ∈ A.filter (fun α => u < H.time α),
        α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ grp D (H.rep α) ∧
          ¬ Marked D H α (H.time α) (jj α) := by
      intro α ha
      obtain ⟨ha', hu'⟩ := Finset.mem_filter.mp ha
      obtain ⟨han, hal, he⟩ := hmem α ha'
      exact ⟨han, hal, hu', hjj α ha', fun hm => he.1 ⟨jj α, hjj α ha', hm⟩⟩
    have h := lngB_inh_enc_point hL0 hL20 hL hL2 hh hD hN hL3 hA hu.1.le _ jj hact hR hcur
    rw [lngB_inh_T_sum_eq] at h
    exact (hsplit u hu.1.le hu.2).le.trans h
  have hX : IntervalIntegrable (lngB_inh_enc_Xs D H n R) volume 0 t := by
    have hsys := lngB_subsystem hN D hD (before D H n) ht
    have hs := sm_D hD.cut (par D) (before D H n) (entry D H) D.γ
      (lngB_exterior D (before D H n)) t cA C₁ mA hA hN hL3 ht.1
      (ht.2.trans hD.range.2) hsys R
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hs
  have hY : IntervalIntegrable Y volume 0 t := lngB_extB_integrable hN D hD H ht
  have hmain := intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hi
    ((hX.const_mul (48 * (L2 + 2 * L))).add (hY.const_mul (2 * L / sc xr N))) hpt
  rw [intervalIntegral.integral_add (hX.const_mul _) (hY.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmain
  exact hcard.trans hmain

end ChaosF.Proofs
