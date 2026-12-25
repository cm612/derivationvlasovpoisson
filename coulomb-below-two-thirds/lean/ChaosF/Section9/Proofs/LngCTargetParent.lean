module

public import ChaosF.Section9.LongDefs

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block Entries sc)
open S9 Set

private theorem lngC_target_vs_lower {x : ℝ} (hx : x ∈ Icc xe xD) :
    -64764 * eta ≤ xVs x := by
  have h₁ := hx.1
  have h₂ := hx.2
  norm_num [xVs, lev, xe, xD, eta] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

lemma lngC_target_vs {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Icc xe xD) :
    sc xr N ≤ sc (xVs x) N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact Real.rpow_le_rpow_of_exponent_le hn
    ((show xr ≤ -64764 * eta by norm_num [xr, eta]).trans (lngC_target_vs_lower hx))

/-- A physical slow encounter with a parent center also places the initial velocity near that center. -/
theorem lngC_target_parent {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N} {H : Entries N}
    (hP : 102 ≤ P.Lv N) {x u : ℝ} (hx : x ∈ Icc xe xD) {i l : Fin N} {Q : Finset Pos}
    (hfree : ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 0 (D.γ 0 i)‖ ≤ sc xr N / 100)
    (hcent : (∃ q ∈ Q, ‖(D.γ u l).2 - q‖ ≤ 100 * sc (-(7 / 100)) N) ∨
      ∃ j ∈ cur D H u, ‖(D.γ u l).2 - (D.γ 0 j).2‖ ≤ 100 * sc (-(7 / 100)) N)
    (hw : D.w u i l ≤ sc (xVs x) N) :
    (∃ v ∈ Q, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨
      ∃ j ∈ cur D H u, ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ P.Lv N * sc (xVs x) N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos : 0 ≤ sc (xVs x) N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hslow : sc (-(7 / 100)) N ≤ sc (xVs x) N := Real.rpow_le_rpow_of_exponent_le hn
    ((show -(7 / 100 : ℝ) ≤ -64764 * eta by norm_num [eta]).trans (lngC_target_vs_lower hx))
  have hi : ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ sc (xVs x) N := by
    have hi₀ := (norm_snd_le
      (Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 0 (D.γ 0 i))).trans hfree
    exact hi₀.trans ((div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)).trans
      (lngC_target_vs hN hx))
  have htarget (v : Pos) (hv : ‖(D.γ u l).2 - v‖ ≤ 100 * sc (-(7 / 100)) N) :
      ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N := by
    have h₁ : ‖(D.γ 0 i).2 - (D.γ u i).2‖ ≤ sc (xVs x) N := by rw [norm_sub_rev]; exact hi
    have h₂ : ‖(D.γ u i).2 - (D.γ u l).2‖ ≤ sc (xVs x) N := hw
    have h₃ := hv.trans (mul_le_mul_of_nonneg_left hslow (by norm_num))
    rw [show (D.γ 0 i).2 - v =
      (((D.γ 0 i).2 - (D.γ u i).2) + ((D.γ u i).2 - (D.γ u l).2)) +
        ((D.γ u l).2 - v) by abel]
    calc
      _ ≤ ‖(D.γ 0 i).2 - (D.γ u i).2‖ + ‖(D.γ u i).2 - (D.γ u l).2‖ + ‖(D.γ u l).2 - v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 102 * sc (xVs x) N := by linarith only [h₁, h₂, h₃]
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hpos
  rcases hcent with ⟨q, hq, hq'⟩ | ⟨j, hj, hj'⟩
  · exact Or.inl ⟨q, hq, htarget q hq'⟩
  · exact Or.inr ⟨j, hj, htarget (D.γ 0 j).2 hj'⟩

end ChaosF.Proofs
