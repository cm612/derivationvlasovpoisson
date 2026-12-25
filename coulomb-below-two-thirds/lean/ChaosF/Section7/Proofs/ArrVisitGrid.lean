module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.DyadicRadii
public import ChaosF.Section3.Proofs.SparsePolyAux

/-! # Dyadic visit bins for radii and relative speeds -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

private theorem arr_visit_upper_grid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ R : Finset ℝ, (R.card:ℝ) ≤ Real.logb 2 (b/a) + 2 ∧
      (∀ r ∈ R, r ∈ Icc a b) ∧ ∀ r ∈ Icc a b, ∃ q ∈ R, r ≤ q ∧ q ≤ 2*r := by
  obtain ⟨k,hk,hmin,hcover⟩ := dyadic_radii a b ha hab
  let f (j : ℕ) := min b (a * 2^j)
  let R := (Finset.range (k+1)).image f
  refine ⟨R, ?_, ?_, ?_⟩
  · refine le_trans ?_ hk
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _) : R.card ≤ k+1)
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(hmin j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1,min_le_left _ _⟩
  · intro r hr
    obtain ⟨j,hj,hl,hu⟩ := hcover r (ha.le.trans hr.1) hr.2
    refine ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩,hl,?_⟩
    exact (min_le_right _ _).trans (by simpa only [max_eq_right hr.1] using hu)

private theorem arr_visit_lower_grid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ R : Finset ℝ, (R.card:ℝ) ≤ Real.logb 2 (b/a) + 2 ∧
      (∀ r ∈ R, r ∈ Icc a b) ∧ ∀ r ∈ Icc a b, ∃ q ∈ R, q ≤ r ∧ r ≤ 2*q := by
  have hb := ha.trans_le hab
  obtain ⟨R,hR,hmem,hcover⟩ := arr_visit_upper_grid (inv_pos.mpr hb)
    (inv_le_inv₀ hb ha |>.mpr hab)
  refine ⟨R.image Inv.inv, ?_, ?_, ?_⟩
  · have he : a⁻¹ / b⁻¹ = b/a := by field_simp
    rw [he] at hR
    exact (Nat.cast_le.mpr Finset.card_image_le).trans hR
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have hm := hmem r hr
    have hp := (inv_pos.mpr hb).trans_le hm.1
    exact ⟨by simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr ha) hp).mpr hm.2,
      by simpa only [inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr hb)).mpr hm.1⟩
  · intro r hr
    have hp := ha.trans_le hr.1
    obtain ⟨q,hq,hl,hu⟩ := hcover r⁻¹
      ⟨(inv_le_inv₀ hb hp).mpr hr.2,(inv_le_inv₀ hp ha).mpr hr.1⟩
    have hq₀ := (inv_pos.mpr hp).trans_le hl
    refine ⟨q⁻¹,Finset.mem_image.mpr ⟨q,hq,rfl⟩,?_,?_⟩
    · simpa only [inv_inv] using (inv_le_inv₀ hq₀ (inv_pos.mpr hp)).mpr hl
    · rw [← div_eq_mul_inv, le_div_iff₀ hq₀]
      simpa only [mul_comm r q] using (le_div_iff₀ hp).mp (by simpa only [div_eq_mul_inv] using hu)

private theorem arr_visit_logb_bound {x L c : ℝ} (hx : 0 < x) (hL : 1 ≤ L)
    (hc : 0 ≤ c) (h : Real.log x ≤ c*L) :
    Real.logb 2 x + 2 ≤ (2*c+2)*L := by
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 < Real.log 2 := by linarith
  have hh : Real.logb 2 x ≤ 2*c*L := by
    rw [Real.logb, div_le_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*c*L by positivity)
    linarith
  linarith

theorem arr_visit_grid :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ E : Env, BetaRange E.β →
      ∃ K : Finset (ℝ × ℝ), (K.card:ℝ) ≤ C*logScale N^2 ∧ (K.card:ℝ) ≤ (N:ℝ)^10 ∧
        (∀ p ∈ K, p.1 ∈ Icc (E.ε N) (scRho N) ∧ scBf N/4 ≤ p.2 ∧
          p.2 ≤ 4*logScale N^2) ∧
        ∀ z ∈ Icc (E.ε N) (scRho N), ∀ v ∈ Icc (scBf N/2) (4*logScale N^2),
          ∃ p ∈ K, z ≤ p.1 ∧ p.1 ≤ 2*z ∧ p.2 ≤ v ∧ v ≤ 2*p.2 := by
  refine ⟨64,by norm_num,16,?_⟩
  intro N hN hN₂ E hβ
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : (0:ℝ) < N := by linarith
  have hn₁ : (1:ℝ) ≤ N := by linarith
  let L := logScale N
  have hL : 1 ≤ L := st_logScale_one hN₂
  have hLN : L ≤ N := sp9_logScale_le N hN₂
  have hl : Real.log (N:ℝ) ≤ L :=
    Real.log_le_log hn₀ (by linarith : (N:ℝ) ≤ 2*N)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hn₀ _
  have hερ : E.ε N ≤ scRho N := by
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    have := hβ.1
    norm_num [eta]
    linarith
  have hρ₁ : scRho N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  let a := scBf N/4
  let b := 4*L^2
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hn₀ _) (by norm_num)
  have ha₁ : a ≤ 1/4 := div_le_div_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])) (by norm_num)
  have hab : a ≤ b := by dsimp [b]; nlinarith
  have hB : (N:ℝ)⁻¹ ≤ scBf N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hlogR : Real.log (scRho N / E.ε N) ≤ 1*L := by
    rw [Real.log_div hρ.ne' hε.ne']
    change Real.log (scRho N) - Real.log ((N:ℝ)^(-E.β)) ≤ _
    rw [Real.log_rpow hn₀]
    have hlog₀ := Real.log_nonneg hn₁
    have hlogρ := Real.log_nonpos hρ.le hρ₁
    nlinarith [hβ.2, mul_nonneg hlog₀ (show 0 ≤ 1-E.β by linarith [hβ.2])]
  have hrat : b/a ≤ 16*(N:ℝ)^3 := by
    have hB' := (inv_le_iff_one_le_mul₀ hn₀).mp hB
    rw [div_le_iff₀ ha]
    dsimp [b,a]
    calc
      4*L^2 ≤ 4*(N:ℝ)^2 := by gcongr
      _ = 4*(N:ℝ)^2*1 := by ring
      _ ≤ 4*(N:ℝ)^2*(N*scBf N) := mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hB') (by positivity)
      _ = 16*(N:ℝ)^3*(scBf N/4) := by ring
  have hlogV : Real.log (b/a) ≤ 7*L := by
    refine (Real.log_le_log (div_pos (ha.trans_le hab) ha) hrat).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    push_cast
    linarith only [hl, hL, Real.log_two_lt_d9]
  obtain ⟨R,hR,hRm,hRc⟩ := arr_visit_upper_grid hε hερ
  obtain ⟨V,hV,hVm,hVc⟩ := arr_visit_lower_grid ha hab
  have hR' := hR.trans (arr_visit_logb_bound (div_pos hρ hε) hL (by norm_num) hlogR)
  have hV' := hV.trans (arr_visit_logb_bound (div_pos (ha.trans_le hab) ha) hL (by norm_num) hlogV)
  have hcard : ((R ×ˢ V).card:ℝ) ≤ 64*L^2 := by
    rw [Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ ((2*1+2)*L)*((2*7+2)*L) := mul_le_mul hR' hV' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨R ×ˢ V,hcard,hcard.trans ?_,?_,?_⟩
  · calc
      64*L^2 ≤ 64*(N:ℝ)^2 := by gcongr
      _ ≤ (N:ℝ)^8 * (N:ℝ)^2 := by
        gcongr
        exact (by norm_num : (64:ℝ) ≤ 16^8).trans (by gcongr)
      _ = (N:ℝ)^10 := by ring
  · intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    exact ⟨hRm _ h₁,(hVm _ h₂).1,(hVm _ h₂).2⟩
  · intro z hz v hv
    obtain ⟨r,hr,hzr,hrz⟩ := hRc z hz
    have hhalf : a ≤ scBf N/2 := by dsimp [a]; linarith [show 0 ≤ scBf N from Real.rpow_nonneg (Nat.cast_nonneg _) _]
    obtain ⟨q,hq,hqv,hvq⟩ := hVc v ⟨hhalf.trans hv.1,hv.2⟩
    exact ⟨(r,q),Finset.mem_product.mpr ⟨hr,hq⟩,hzr,hrz,hqv,hvq⟩

end ChaosF.Proofs
