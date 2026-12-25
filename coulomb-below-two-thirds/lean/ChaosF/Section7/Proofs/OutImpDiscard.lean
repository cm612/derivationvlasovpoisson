module

public import ChaosF.Section7.Proofs.OutSmallRow
public import ChaosF.Section7.Proofs.OutSmallDwell

/-! # Price of the discarded impulses at the outer radius -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7

theorem out_imp_scales {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (he : h = sch1 N) :
    0 < scD N ∧ charge N ≤ scD N ∧ scD N ≤ h ∧ h ≤ 1 ∧
    scD N ^ 3 = charge N ∧ charge N * likelihoodScale N ≤ h * scD N ^ 2 := by
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hp := zero_lt_one.trans_le hn1
  unfold scD charge likelihoodScale
  rw [he,sch1,powScale,← Real.rpow_neg_one,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
  exact ⟨by positivity,Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]),
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta]),
    by norm_num,Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])⟩

theorem out_imp_discard {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env) (b : Bool)
    (Z : Config N) (S A : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) (hA : A ⊆ S.erase i)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hh : I.h = sch1 N) (hd : I.d ≤ scD N)
    (htest : SmallTests E I b Λ S Z)
    (hslow : ∀ k ∈ A, let y := max (scD N) (I.pr E b (Z i) (Z k))
                      y * max (y/I.h) ‖(Z i).2-(Z k).2‖ < scD N) :
    (∑ k ∈ A, charge N / (max (scD N) (I.pr E b (Z i) (Z k)) *
        max (max (scD N) (I.pr E b (Z i) (Z k)) / I.h) ‖(Z i).2-(Z k).2‖)) ≤
      144 * logScale N^2 * (Λ * (1025 * (I.h * scD N))) := by
  classical
  let D := scD N
  obtain ⟨hD,hqD,hDh,hh1,hcube,_⟩ := out_imp_scales hN hh
  have hh₀ := hD.trans_le hDh
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hL := mid_logScale_one_le N hN
  have hN4 : 1 ≤ 4*(N:ℝ)^2 := by nlinarith
  obtain ⟨Y,hY,hYm,hYc⟩ := out_small_row_grid hN hqD hDh (hh1.trans hN4)
  obtain ⟨V,hV,hVm,hVc⟩ := out_small_row_grid hN hqD (hDh.trans hh1) hN4
  let G := Y ×ˢ V
  let y := fun k => max D (I.pr E b (Z i) (Z k))
  let u := fun k => max (y k / I.h) ‖(Z i).2 - (Z k).2‖
  let W := fun k => charge N / (y k * u k)
  let P := fun (p : ℝ × ℝ) (k : Fin N) => y k ≤ p.1 ∧ p.1 ≤ 2 * y k ∧ u k ≤ p.2 ∧ p.2 ≤ 2 * u k
  have hum k (hk : k ∈ A) : u k ∈ Icc D 1 := by
    have hdy : D ≤ y k := le_max_left _ _
    refine ⟨((le_div_iff₀ hh₀).mpr ((mul_le_of_le_one_right hD.le hh1).trans hdy)).trans
      (le_max_left _ _),?_⟩
    exact le_of_not_gt fun h => (not_lt_of_ge (hdy.trans (le_mul_of_one_le_right
      (hD.le.trans hdy) h.le))) (hslow k hk)
  have hym k (hk : k ∈ A) : y k ∈ Icc D I.h :=
    ⟨le_max_left _ _,(div_le_one hh₀).mp ((le_max_left _ _).trans (hum k hk).2)⟩
  have hW k (hk : k ∈ A) : 0 ≤ W k :=
    div_nonneg (by unfold charge; positivity) (mul_nonneg (hD.le.trans (hym k hk).1) (hD.le.trans (hum k hk).1))
  have hcover k (hk : k ∈ A) : ∃ p ∈ G, P p k := by
    obtain ⟨Y', hY', hl, hu⟩ := hYc _ (hym k hk)
    obtain ⟨V', hV', hl', hu'⟩ := hVc _ (hum k hk)
    exact ⟨(Y', V'), mem_product.mpr ⟨hY', hV'⟩, hl, hu, hl', hu'⟩
  have hLower k (hk : k ∈ A) : D * (D/I.h) ≤ y k * u k :=
    mul_le_mul (hym k hk).1 ((div_le_div_of_nonneg_right (hym k hk).1 hh₀.le).trans
      (le_max_left _ _)) (div_nonneg hD.le hh₀.le) (hD.le.trans (hym k hk).1)
  have hcard : (G.card : ℝ) ≤ 144 * logScale N ^ 2 := by
    change ((Y ×ˢ V).card : ℝ) ≤ _
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul hY hV (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hbin (p : ℝ × ℝ) (hp : p ∈ G) :
      (∑ k ∈ A.filter (P p), W k) ≤ Λ * (1025 * (I.h * scD N)) := by
    obtain ⟨hpy,hpv⟩ := mem_product.mp hp
    have hy' := hYm p.1 hpy
    have hv' := hVm p.2 hpv
    by_cases ht : (A.filter (P p)).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht,sum_empty]; positivity
    obtain ⟨k,hk⟩ := ht
    obtain ⟨hk',hk₁,hk₂,hk₃,hk₄⟩ := mem_filter.mp hk
    have hYn : p.1 / I.h ≤ 2 * p.2 := by
      have h := div_le_div_of_nonneg_right hk₂ hh₀.le
      rw [mul_div_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _ : y k / I.h ≤ u k).trans hk₃) (by norm_num))
    have hv := hD.trans_le hv'.1
    have hy := hD.trans_le hy'.1
    have hsh := out_small_row_shell hN I E b Z S (A.filter (P p)) i hi
      (fun k hk => hA (mem_filter.mp hk).1) D hd Λ (D/I.h) p.1 p.2 hΛ (div_pos hD hh₀)
      hh₀ hD hy' hv hYn htest y u (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k hk => hLower k (mem_filter.mp hk).1) (fun k hk => (mem_filter.mp hk).2)
    have hQ : charge N/(D*(D/I.h)) = I.h*scD N := by
      unfold D
      rw [← hcube]
      field_simp
    have hmass : p.1 * p.2 ≤ 4*scD N := by
      have hprod := mul_le_mul hk₂ hk₄ hv.le (hy.le.trans hk₂)
      have hs : y k * u k < scD N := hslow k hk'
      linarith only [hprod,hs]
    have hmass' : p.1*p.2^3 ≤ 4*scD N := by
      rw [pow_succ',← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv.le hv'.2)).trans hmass
    refine hsh.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    rw [hQ]
    linarith only [mul_le_mul_of_nonneg_left hmass' hh₀.le,mul_pos hh₀ hD]
  refine (out_small_row_cover_sum A G W hW P hcover).trans ((sum_le_sum hbin).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end ChaosF.Proofs
