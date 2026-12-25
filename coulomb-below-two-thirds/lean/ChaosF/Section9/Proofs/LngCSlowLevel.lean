module

public import ChaosF.Section9.Proofs.LngBInhMarkFirst

/-! # Sparse levels at launch points before entry -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

lemma lngC_slow_level {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (H : Entries N) (hH : IsHistory D H) (hD : S9.Physical D T pad f) (hN : 2 ≤ N)
    {n : ℕ} {t : ℝ} (hc : Current D H n t) (j : Fin N) {u : ℝ} (hu : u < t)
    (he : u < entry D H j) :
    Sparse.level (par D) (before D H n) (entry D H) D.γ u
      (Sparse.mark (par D).H 0 0 (D.γ 0 j)) ≤ (par D).Wr := by
  refine lngB_mark_level D H hH hD hN hc j (tj := min t (entry D H j))
    (min_le_left _ _) ?_ u (lt_min hu he)
  intro v hv hm
  have hvD : v ∈ Icc 0 D.tf :=
    ⟨lngB_marked_nonneg D H hm, hv.le.trans ((min_le_left _ _).trans hc.2.2.1)⟩
  have hj : j ∉ cur D H v := fun hj =>
    (hv.trans_le (min_le_right _ _)).not_ge ((lngB_mem_cur D H j hvD).mp hj)
  apply (hH.complete v hvD j hj).1
  obtain ⟨k, hk, a, ha, hcur, hmark⟩ := hm
  exact ⟨k, hk.trans hc.1, a, ha, hcur, hmark⟩

lemma lngC_slow_level_near {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (H : Entries N) (hH : IsHistory D H) (hD : S9.Physical D T pad f) (hN : 2 ≤ N)
    {n : ℕ} {t : ℝ} (hc : Current D H n t) (j : Fin N) {u : ℝ} (hu : u < t)
    (he : u < entry D H j) {c C₁ : ℝ} {m : ℕ} (hA : (par D).Admissible N c C₁ m)
    (hL : 3 ≤ logScale N ^ 2) {U : ℝ} (hU : sc xr N / 4 ≤ U)
    {z : Phase} (hz : ‖z - Sparse.mark (par D).H 0 0 (D.γ 0 j)‖ ≤ 100 * U) :
    Sparse.level (par D) (before D H n) (entry D H) D.γ u z ≤ 10 * U := by
  have ht : u ≤ 2 * (par D).H := (hu.le.trans hc.2.2.1).trans hD.range.2
  have hlip := sl_lip (par D) (before D H n) (entry D H) D.γ c C₁ m hA hN hL u ht z
    (Sparse.mark (par D).H 0 0 (D.γ 0 j))
  have hcen := lngC_slow_level D H hH hD hN hc j hu he
  change _ ≤ sc xr N at hcen
  have hdiff := (abs_sub_le_iff.1 hlip).1
  have hU₀ : 0 ≤ U := (div_nonneg (show 0 ≤ sc xr N from Real.rpow_nonneg (Nat.cast_nonneg N) _) (by norm_num)).trans hU
  linarith only [hdiff, hcen, hU, hz, hU₀]

end ChaosF.Proofs
