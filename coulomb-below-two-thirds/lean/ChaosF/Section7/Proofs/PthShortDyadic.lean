module

public import ChaosF.Section7.Proofs.PthOmitRadii
public import ChaosF.Section7.Proofs.PthOmitCover

/-! # A weighted inverse-cube column from ball counts -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_short_dyadic {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin N))
    (W : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ W i j) (x : Fin N → ℝ)
    (h M D Λ : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hr : scRf N ≤ h)
    (hm : 0 ≤ M) (hd : 0 ≤ D) (hl : 0 ≤ Λ)
    (hb : ∀ r ∈ Icc h 2, pth_total S (fun i _ => r = 1 ∨ x i ≤ r) W ≤ Λ * (M + D*r^2)) :
    pth_total S (fun _ _ => True) (fun i j => W i j * ((max h (x i))^3)⁻¹) ≤
      72 * logScale N * Λ * (M / h^3 + D / h) := by
  obtain ⟨V,hcard,hV,hcover⟩ := pth_omit_radii hN
  let R := insert 1 (V.filter (fun r => h ≤ r))
  have hR (r) (h' : r ∈ R) : r ∈ Icc h 2 := by
    rcases Finset.mem_insert.mp h' with rfl|hv
    · exact ⟨hh₁,by norm_num⟩
    obtain ⟨hv,hr'⟩ := Finset.mem_filter.mp hv
    exact ⟨hr',(hV r hv).2⟩
  have hc : (R.card : ℝ) ≤ 9 * logScale N := by
    have hnat : R.card ≤ V.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) _)
    have hx : (R.card : ℝ) ≤ (V.card : ℝ) + 1 := by exact_mod_cast hnat
    linarith [st_logScale_one hN]
  let H := fun (r : ℝ) (i : Fin N) (_ : Fin N) => r = 1 ∨ x i ≤ r
  let g := fun r i j => 8 * (r^3)⁻¹ * (@ite ℝ (H r i j) (Classical.propDecidable _) (W i j) 0)
  have hg (r) (hr' : r ∈ R) (i j) : 0 ≤ g r i j := by
    have h₀ := hh.trans_le (hR r hr').1
    have hw' := hw i j
    unfold g
    split <;> positivity
  have hcvr (i j) : ∃ r ∈ R, H r i j ∧ r ≤ 2 * max h (x i) := by
    by_cases hx : max h (x i) ≤ 1
    · have hmx := le_max_left h (x i)
      obtain ⟨r,hv,hr₁,hr₂⟩ := hcover _ (hh.le.trans hmx) hx
      rw [max_eq_right (hr.trans hmx)] at hr₂
      exact ⟨r,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv,hmx.trans hr₁⟩),
        .inr ((le_max_right _ _).trans hr₁),hr₂⟩
    exact ⟨1,Finset.mem_insert_self _ _,.inl rfl,by linarith⟩
  let B := 8 * Λ * (M / h^3 + D / h)
  calc
    _ ≤ pth_total S (fun _ _ => True) (fun i j => ∑ r ∈ R, g r i j) := by
      refine pth_total_mono S _ _ _ fun i _ j _ _ _ => ?_
      obtain ⟨r,hrr,hhit,hx⟩ := hcvr i j
      have hr₀ := hh.trans_le (hR r hrr).1
      refine le_trans ?_ (Finset.single_le_sum (f := fun r => g r i j)
        (fun r h => hg r h i j) hrr)
      unfold g
      rw [ite_eq_left hhit,mul_comm (W i j)]
      refine mul_le_mul_of_nonneg_right ?_ (hw i j)
      have hx₀ := hh.trans_le (le_max_left h (x i))
      have hx' := pow_le_pow_left₀ hr₀.le hx 3
      rw [mul_pow] at hx'
      field_simp
      linarith
    _ = ∑ r ∈ R, pth_total S (fun _ _ => True) (g r) := pth_total_sum _ _ R g
    _ ≤ ∑ _r ∈ R, B := by
      apply Finset.sum_le_sum
      intro r hrr
      have hh' := (hR r hrr).1
      have hr₀ := hh.trans_le hh'
      unfold g
      rw [pth_total_mul,pth_omit_indicator S (fun _ _ => True) (H r) W]
      simp only [true_and]
      refine (mul_le_mul_of_nonneg_left (hb r (hR r hrr)) (by positivity :
        0 ≤ 8 * (r^3)⁻¹)).trans ?_
      calc
        _ = 8 * Λ * (M / r^3 + D / r) := by field_simp
        _ ≤ B := by unfold B; gcongr
    _ = (R.card : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by unfold B; positivity : 0 ≤ B)).trans_eq
      (by unfold B; ring)

end ChaosF.Proofs
