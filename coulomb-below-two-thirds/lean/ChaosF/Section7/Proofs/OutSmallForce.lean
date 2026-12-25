module

public import ChaosF.Section7.Proofs.OutSmallNear
public import ChaosF.Section7.Proofs.OutSmallPacking

/-! # Pointwise exterior force split for a target of a small pair -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S7

/-- The packing, omitted-source, and near-reference rows bound the
physical exterior force minus the reference force at the larger cutoff. -/
theorem out_small_force (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (E : Env) (I : Step N) (Z : ℝ → Config N)
      (b : Bool) (S : Finset (Fin N)) (M r : ℝ),
      Cutoff E.ζ → 0 < E.ε N → E.ε N ≤ I.d / 4 → I.d ≤ scDprime N → scD N ≤ r →
      I.d ≤ r → 1 ≤ M → I.InTime E.T →
      ∀ i ∈ S, Isolated E I Z S i → ∀ t ∈ Icc I.a I.b,
        (∀ j ∈ S, ‖(Z t j).1 - (I.ref E Z b t j).1‖ ≤ I.d / 8) →
        (∀ x : Pos, ((S.filter fun j => ‖(I.ref E Z b t j).1 - x‖ ≤ scD N).card : ℝ) ≤ M) →
        0 < I.h →
        let X := fun j => (Z t j).1
        let Y := fun j => (I.ref E Z b t j).1
        ‖∑ k ∈ Finset.univ.erase i, charge N •
          (outForce χ E.ζ (E.ε N) I.d (X i - X k) - outForce χ E.ζ (E.ε N) r (Y i - Y k))‖ ≤
          C * (M * logScale N * (r + charge N / scDprime N ^ 2) +
            (Sᶜ.card : ℝ) * charge N / I.h ^ 2 +
            ∑ k ∈ (S.erase i).filter (fun k =>
              I.pr E b (Z (I.from' b) i) (Z (I.from' b) k) ≤ scDprime N),
                charge N / max I.d ‖Y i - Y k‖ ^ 2) := by
  classical
  obtain ⟨Cs, hCs, hsec⟩ := out_small_secant χ hχ
  obtain ⟨Cp, hCp, hpacking⟩ := out_small_packing
  refine ⟨Cs * Cp + 2 * Cs + 2, by positivity, ?_⟩
  intro N hN E I Z b S M r hζ hε hed hd' hDr hdr hM ht i hi hiso t hu herr hball hh X Y
  have hd : 0 < I.d := by linarith only [hε, hed]
  have hr : 0 < r := hd.trans_le hdr
  let q := charge N
  have hq : 0 ≤ q := by unfold q charge; positivity
  let F := fun k => outForce χ E.ζ (E.ε N) I.d (X i - X k) -
    outForce χ E.ζ (E.ε N) r (Y i - Y k)
  let R := fun k => ‖Y i - Y k‖
  let d' := scDprime N
  let P := fun k => I.pr E b (Z (I.from' b) i) (Z (I.from' b) k) ≤ d'
  let A := (S.erase i).filter P
  let W := fun k => q / (max I.d (R k)) ^ 2
  let B := fun k => q * ((if R k ≤ 2 * r then 1 / (max d' (R k)) ^ 2 else 0) +
    I.d / (max d' (R k)) ^ 3)
  have hB (k : Fin N) : 0 ≤ B k := by
    have hm : 0 ≤ max d' (R k) := hd.le.trans (hd'.trans (le_max_left _ _))
    unfold B
    split_ifs <;> positivity
  have hW (k : Fin N) : 0 ≤ W k := by unfold W; positivity
  have hclose (k : Fin N) (hk : k ∈ S) : ‖(X i - X k) - (Y i - Y k)‖ ≤ I.d / 4 := by
    rw [show (X i - X k) - (Y i - Y k) = (X i - Y i) - (X k - Y k) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (herr i hi) (herr k hk)).trans_eq (by ring))
  have hpoint (k : Fin N) (hk : k ∈ S) : q * ‖F k‖ ≤ Cs * (B k + 2 * (if P k then W k else 0)) := by
    have hs := hsec E.ζ hζ _ _ _ hε hed hdr (X i - X k) (Y i - Y k) (hclose k hk)
    change ‖F k‖ ≤ Cs * ((if R k ≤ 2 * r then 1 / (max I.d (R k)) ^ 2 else 0) +
      I.d / (max I.d (R k)) ^ 3) at hs
    by_cases hp : P k
    · have hw : 0 < max I.d (R k) := hd.trans_le (le_max_left _ _)
      have hD : I.d / (max I.d (R k)) ^ 3 ≤ 1 / (max I.d (R k)) ^ 2 := by
        calc
          _ ≤ max I.d (R k) / (max I.d (R k)) ^ 3 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = _ := by field_simp [hw.ne']
      have hS : (if R k ≤ 2 * r then 1 / (max I.d (R k)) ^ 2 else 0) ≤
          1 / (max I.d (R k)) ^ 2 := by
        split_ifs
        · exact le_rfl
        · positivity
      rw [ite_eq_left hp]
      calc
        _ ≤ q * (Cs * (1 / (max I.d (R k)) ^ 2 + 1 / (max I.d (R k)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (add_le_add hS hD) hCs.le)) hq
        _ = Cs * (2 * W k) := by unfold W; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hB k)) hCs.le
    · have hmin :
          I.pr E b (Z (I.from' b) i) (Z (I.from' b) k) ≤ max (E.ε N) (R k) := by
        apply csInf_le
        · refine ⟨E.ε N, ?_⟩
          rintro _ ⟨v, _, rfl⟩
          exact le_max_left _ _
        · exact ⟨t, hu, rfl⟩
      have hd'R : d' ≤ R k := by
        have hr' : d' < max (E.ε N) (R k) := (lt_of_not_ge hp).trans_le hmin
        have hε' : E.ε N ≤ d' := (show E.ε N ≤ I.d by linarith only [hed, hd]).trans hd'
        by_contra! hbad
        exact (not_lt_of_ge (max_le hε' hbad.le)) hr'
      have heq : max I.d (R k) = max d' (R k) := by
        rw [max_eq_right (hd'.trans hd'R), max_eq_right hd'R]
      rw [heq] at hs
      rw [ite_eq_right hp, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left hs hq).trans_eq (by unfold B; ring)
  have hins : (∑ k ∈ S.erase i, q * ‖F k‖) ≤ Cs *
      (Cp * M * logScale N * (r + q / d' ^ 2) + 2 * ∑ k ∈ A, W k) := by
    calc
      _ ≤ ∑ k ∈ S.erase i, Cs * (B k + 2 * (if P k then W k else 0)) :=
        sum_le_sum fun k hk => hpoint k (mem_of_mem_erase hk)
      _ = Cs * ((∑ k ∈ S.erase i, B k) + 2 * ∑ k ∈ A, W k) := by
        rw [← mul_sum _ _ Cs, sum_add_distrib, ← mul_sum _ _ 2, ← sum_filter]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hCs.le
        refine add_le_add ?_ le_rfl
        exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ => hB k)).trans
          (hpacking N hN Y S M hM hball (Y i) r I.d hd.le hd' hDr)
  have hout (k : Fin N) (hk : k ∈ Sᶜ) : q * ‖F k‖ ≤ 2 * q / I.h ^ 2 := by
    obtain ⟨hx, hy⟩ := hiso k (mem_compl.mp hk) t hu
    have hbnd (x : Pos) (hs : I.h ≤ ‖x‖) : (‖x‖ ^ 2)⁻¹ ≤ (I.h ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hh.le hs _)
    have h1 := (xt_out_le hχ hζ hε hd (X i - X k)).1.trans (hbnd _ hx)
    have h2 := (xt_out_le hχ hζ hε hr (Y i - Y k)).1.trans (hbnd _ (hy b))
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) hq).trans_eq (by ring)
  have houts : (∑ k ∈ Sᶜ, q * ‖F k‖) ≤ 2 * ((Sᶜ.card : ℝ) * q / I.h ^ 2) := by
    exact (sum_le_sum hout).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring)
  have hsplit : (∑ k ∈ univ.erase i, q * ‖F k‖) =
      (∑ k ∈ S.erase i, q * ‖F k‖) + ∑ k ∈ Sᶜ, q * ‖F k‖ := by
    apply add_right_cancel (b := q * ‖F i‖)
    rw [sum_erase_add _ _ (mem_univ i), add_right_comm, sum_erase_add _ _ hi, sum_add_sum_compl]
  let V := M * logScale N * (r + q / d' ^ 2)
  let O := (Sᶜ.card : ℝ) * q / I.h ^ 2
  let G := ∑ k ∈ A, W k
  have hlog := (zero_le_one : (0 : ℝ) ≤ 1).trans (mid_logScale_one_le N hN)
  have hM0 := (zero_le_one : (0 : ℝ) ≤ 1).trans hM
  have hV : 0 ≤ V := by unfold V; positivity
  have hO : 0 ≤ O := by unfold O; positivity
  have hG : 0 ≤ G := sum_nonneg fun k _ => hW k
  change ‖∑ k ∈ univ.erase i, q • F k‖ ≤ (Cs * Cp + 2 * Cs + 2) * (V + O + G)
  calc
    _ ≤ ∑ k ∈ univ.erase i, q * ‖F k‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg hq] using
        norm_sum_le (univ.erase i) (fun k => q • F k)
    _ ≤ Cs * (Cp * M * logScale N * (r + q / d' ^ 2) + 2 * G) + 2 * O := by
      rw [hsplit]
      exact add_le_add hins houts
    _ = (Cs * Cp) * V + (2 * Cs) * G + 2 * O := by unfold V; ring
    _ ≤ _ := by
      have hC0 : 0 ≤ Cs * Cp := by positivity
      nlinarith only [mul_nonneg hC0 hO, mul_nonneg hC0 hG, mul_nonneg hCs.le hV,
        mul_nonneg hCs.le hO, hV, hG]

end ChaosF.Proofs
