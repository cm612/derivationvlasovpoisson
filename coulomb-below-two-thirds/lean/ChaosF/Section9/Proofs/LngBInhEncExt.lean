module

public import ChaosF.Section9.Proofs.LngBInhEncData
public import ChaosF.Section3.Proofs.EncCountB

/-! # Part F, Section 9: exterior contributions of the encounter tests (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The centre of the encounter entry `α`. -/
noncomputable def lngB_inh_cen (D : Block N) (jj : ℕ → Fin N) (α : ℕ) : Phase :=
  Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α))

/-- The internal derivative of the label `i` at the centre `c`, with the force of `l`. -/
noncomputable def lngB_inh_Gl (D : Block N) (u : ℝ) (c : Phase) (i l : Fin N) : ℝ :=
  ec_G (sc xT N) (sc xr N) c (Sparse.mark (sc xT N) 0 u (D.γ u i)) u
    (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))

/-- An encounter centre within the cutoff radius of a fixed mark is unique. -/
lemma lngB_inh_enc_eq_of_close {D : Block N} {H : Entries N} (hh : IsHistory D H)
    (hO : Closed D D.O) (hN : 2 ≤ N) {a b : ℕ} (ha : a < H.len) (hb : b < H.len)
    {i j : Fin N} (hi : i ∈ grp D (H.rep a)) (hj : j ∈ grp D (H.rep b)) {z : Phase}
    (h₁ : ‖z - Sparse.mark (sc xT N) 0 0 (D.γ 0 i)‖ ≤ 10 * sc xr N)
    (h₂ : ‖z - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ 10 * sc xr N) : a = b := by
  by_contra hne
  have hsep := lngB_inh_enc_disj_ne hh hO hN hne ha hb hi hj
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (Sparse.mark (sc xT N) 0 0 (D.γ 0 i)) z (Sparse.mark (sc xT N) 0 0 (D.γ 0 j))
  rw [norm_sub_rev (Sparse.mark (sc xT N) 0 0 (D.γ 0 i)) z] at ht
  linarith

/-- The external part for one label: the sum over the encounter entries is bounded by the external force. -/
lemma lngB_inh_enc_ext {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L) {D : Block N} {H : Entries N}
    (hH : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N) {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (𝒜 : Finset ℕ)
    (jj : ℕ → Fin N)
    (h𝒜 : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ grp D (H.rep α) ∧ ¬ Marked D H α (H.time α) (jj α))
    (i : Fin N) (E : Finset (Fin N)) :
    |∑ α ∈ 𝒜, ∑ l ∈ E, lngB_inh_Gl D u (lngB_inh_cen D jj α) i l| ≤
      2 * L / sc xr N * ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc xT N := Real.rpow_pos_of_pos hNpos _
  have hW : 0 < sc xr N := Real.rpow_pos_of_pos hNpos _
  have hq := ec_charge_nonneg N
  have hL' : 0 ≤ 2 * L / sc xr N := div_nonneg (by linarith) hW.le
  have hu2 : ∀ α ∈ 𝒜, u ≤ 2 * sc xT N := fun α hα =>
    ((h𝒜 α hα).2.2.1.le.trans (hH.range α (h𝒜 α hα).2.1).2).trans hD.range.2
  set w : Pos := charge N • ∑ l ∈ E, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1) with hw
  have hsum : ∀ α, ∑ l ∈ E, lngB_inh_Gl D u (lngB_inh_cen D jj α) i l =
      ec_G (sc xT N) (sc xr N) (lngB_inh_cen D jj α) (Sparse.mark (sc xT N) 0 u (D.γ u i)) u w := by
    intro α
    unfold lngB_inh_Gl
    rw [hw, Finset.smul_sum, ec_G_sum]
  rw [Finset.sum_congr rfl (fun α _ => hsum α)]
  have hnorm : ‖w‖ ≤ ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := by
    rw [hw, norm_smul, Real.norm_of_nonneg hq]
    calc charge N * ‖∑ l ∈ E, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)‖
        ≤ charge N * ∑ l ∈ E, ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq
      _ = ∑ l ∈ E, charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)‖ := Finset.mul_sum _ _ _
      _ = ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := by
          apply Finset.sum_congr rfl
          intro l _
          unfold Sparse.pairF
          rfl
  have hc : (𝒜.filter (fun α => ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - lngB_inh_cen D jj α‖ ≤ 10 * sc xr N)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact lngB_inh_enc_eq_of_close hH hD.omitted hN (h𝒜 a ha.1).2.1 (h𝒜 b hb.1).2.1 (h𝒜 a ha.1).2.2.2.1 (h𝒜 b hb.1).2.2.2.1 ha.2 hb.2
  calc _ ≤ 2 * L / sc xr N * ‖w‖ := by
        apply ec_sum_act 𝒜 (fun α => ec_G (sc xT N) (sc xr N) (lngB_inh_cen D jj α)
          (Sparse.mark (sc xT N) 0 u (D.γ u i)) u w) (fun α => ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - lngB_inh_cen D jj α‖ ≤ 10 * sc xr N)
          (mul_nonneg hL' (norm_nonneg _))
        · intro α hα
          rw [← Real.norm_eq_abs]
          exact ec_G_bound_one hL0 hL _ _ w hHs hW hu0 (hu2 α hα)
        · intro α _ hnot
          exact ec_G_zero _ _ _ hW (not_le.1 hnot)
        · exact hc
    _ ≤ 2 * L / sc xr N * ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := mul_le_mul_of_nonneg_left hnorm hL'

end ChaosF.Proofs
