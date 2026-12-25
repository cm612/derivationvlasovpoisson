module

public import ChaosF.Section7.Proofs.PdoC

/-! # The missing and omitted labels after removing a set `D` from the frozen list of a step -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

/-- The omitted labels of the contact list, with the speed at either end of the step. -/
theorem pdo_sumD {N : ℕ} {I : Step N} {E : Env} {Z : ℝ → Config N} {r Λ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)}
    (h : I.IsContactList E Z r Λ m₁ S₀) (back : Bool) :
    ∑ k ∈ S₀ᶜ, (1 + ‖(Z (I.from' back) k).2‖ + I.h⁻¹ * ∫ u in I.a..I.b, ‖(Z u k).2‖) ≤ Λ * I.P := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) h.omitted
  have h1' := norm_nonneg (Z I.a k).2
  have h2'' := norm_nonneg (Z I.b k).2
  cases back
  · change 1 + ‖(Z I.a k).2‖ + _ ≤ _
    linarith
  · change 1 + ‖(Z I.b k).2‖ + _ ≤ _
    linarith

theorem pdo_lists {N : ℕ} {I : Step N} {E : Env} {Z : ℝ → Config N} {r Cl Y C₁ : ℝ} {ml e m₂ m₁ : ℕ}
    {S₀ : Finset (Fin N)} (hcontact : I.IsContactList E Z r (Cl * logScale N ^ ml) m₁ S₀)
    (hIh : 0 < I.h) (hab : I.a ≤ I.b) (hlen : I.b - I.a ≤ I.h) (hlog : 1 ≤ logScale N)
    (hP0 : 0 ≤ I.P) (hCl0 : 0 ≤ Cl) (hY : 0 ≤ Y) (hm : ml ≤ m₂) (he : e + 2 ≤ m₂) (hC₁ : 2 * Cl + 5 * Y ≤ C₁)
    (D : Finset (Fin N)) (hDc : (D.card : ℝ) ≤ Y * logScale N ^ e * I.P) :
    (((S₀ \ D)ᶜ).card : ℝ) ≤ C₁ * logScale N ^ m₂ * I.P ∧
      ∀ back, ∑ k ∈ (S₀ \ D)ᶜ, (1 + ‖(Z (I.from' back) k).2‖ + I.h⁻¹ * ∫ u in I.a..I.b, ‖(Z u k).2‖) ≤
        C₁ * logScale N ^ m₂ * I.P := by
  have hlog0 : 0 ≤ logScale N := zero_le_one.trans hlog
  set S := S₀ \ D with hS
  set Pa := I.P with hPa
  set u := logScale N ^ m₂ with hu
  have hu0 : 0 ≤ u := pow_nonneg hlog0 _
  have huP : 0 ≤ u * Pa := mul_nonneg hu0 hP0
  have hScompl : Sᶜ = S₀ᶜ ∪ (S₀ \ S) := by
    ext i
    have hsub : i ∈ S → i ∈ S₀ := fun h => (Finset.mem_sdiff.mp h).1
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdiff : ((S₀ \ S).card : ℝ) ≤ Y * logScale N ^ e * Pa := by
    have h1' : S₀ \ S ⊆ D := by
      intro i hi
      have h := Finset.mem_sdiff.mp hi
      by_contra hc
      exact h.2 (Finset.mem_sdiff.mpr ⟨h.1, hc⟩)
    exact (show ((S₀ \ S).card : ℝ) ≤ D.card by exact_mod_cast Finset.card_le_card h1').trans hDc
  have hS₀c : ((S₀ᶜ).card : ℝ) ≤ Cl * u * Pa :=
    hcontact.list.missing.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hm) hCl0) hP0)
  have hdiff' : ((S₀ \ S).card : ℝ) ≤ Y * u * Pa :=
    hdiff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by omega)) hY) hP0)
  have hC' : (2 * Cl + 5 * Y) * (u * Pa) ≤ C₁ * (u * Pa) := mul_le_mul_of_nonneg_right hC₁ huP
  have hClu : 0 ≤ Cl * (u * Pa) := mul_nonneg hCl0 huP
  have hYu : 0 ≤ Y * (u * Pa) := mul_nonneg hY huP
  refine ⟨?_, fun back => ?_⟩
  · have h1' : (Sᶜ.card : ℝ) ≤ (S₀ᶜ.card : ℝ) + (S₀ \ S).card := by
      rw [hScompl]; exact_mod_cast Finset.card_union_le _ _
    linear_combination h1' + hS₀c + hdiff' + hC' + hClu + 4 * hYu
  have hdisj : Disjoint S₀ᶜ (S₀ \ S) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp hj).1
  rw [hScompl, Finset.sum_union hdisj]
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hlog
  have hfrom : I.from' back ∈ Icc I.a I.b := by
    cases back
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
  have hterm : ∀ k ∈ S₀ \ S, 1 + ‖(Z (I.from' back) k).2‖ + I.h⁻¹ * ∫ v in I.a..I.b, ‖(Z v k).2‖ ≤
      5 * logScale N ^ 2 := by
    intro k hk
    have hk₀ := (Finset.mem_sdiff.mp hk).1
    have hsp := hcontact.list.speed k hk₀
    have h1' := hsp _ hfrom
    have h2'' : ∫ v in I.a..I.b, ‖(Z v k).2‖ ≤ 2 * logScale N ^ 2 * I.h := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * logScale N ^ 2)
        (f := fun v => ‖(Z v k).2‖) (a := I.a) (b := I.b) (fun v hv => by
          rw [norm_norm]
          rw [uIoc_of_le hab] at hv
          exact hsp v (Ioc_subset_Icc_self hv))
      have hl : |I.b - I.a| ≤ I.h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact hlen
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ h.trans
        (mul_le_mul_of_nonneg_left hl (by positivity)))
    have h3' : I.h⁻¹ * ∫ v in I.a..I.b, ‖(Z v k).2‖ ≤ 2 * logScale N ^ 2 := by
      refine (mul_le_mul_of_nonneg_left h2'' (inv_nonneg.mpr hIh.le)).trans_eq ?_
      field_simp
    linarith
  have h5 : ∑ k ∈ S₀ \ S, (1 + ‖(Z (I.from' back) k).2‖ + I.h⁻¹ * ∫ v in I.a..I.b, ‖(Z v k).2‖) ≤
      5 * Y * u * Pa := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hdiff (by positivity)).trans ?_
    have h' : logScale N ^ e * logScale N ^ 2 ≤ u := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hlog he
    have h := mul_le_mul_of_nonneg_left h' (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hY) hP0)
    linear_combination h
  have hsumD := pdo_sumD (back := back) hcontact
  have hsumD' : ∑ k ∈ S₀ᶜ, (1 + ‖(Z (I.from' back) k).2‖ + I.h⁻¹ * ∫ v in I.a..I.b, ‖(Z v k).2‖) ≤ Cl * u * Pa :=
    hsumD.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hm) hCl0) hP0)
  linear_combination hsumD' + h5 + hC' + hClu

end ChaosF.Proofs
