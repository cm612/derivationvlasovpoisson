module

public import ChaosF.Section7.Proofs.ArrExtCost
public import ChaosF.Section7.Proofs.ArrExtMeas
public import ChaosF.Section7.Proofs.ArrExtScales
public import ChaosF.Section7.Proofs.TasmScale

/-! # A deterministic cap on the exterior cost -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

private theorem arr_ext_cap_V {N : ℕ} (hn : 2 ≤ N) (v : Pos) (z : Phase) :
    0 ≤ arr_ext_V N v z ∧ arr_ext_V N v z ≤ (N:ℝ)^3 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hN
  have hτ : (N:ℝ)⁻¹ ≤ scTau N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])
  have hτp := (inv_pos.mpr hp).trans_le hτ
  have hb := (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hτ 3).trans
    (le_add_of_nonneg_right (norm_nonneg (v-z.2)))
  unfold arr_ext_V
  refine ⟨by positivity, ?_⟩
  have hi := (inv_le_inv₀ (by positivity : 0 < scTau N^3 + ‖v-z.2‖)
    (by positivity : 0 < ((N:ℝ)⁻¹)^3)).mpr hb
  simpa only [inv_pow, inv_inv] using hi

theorem arr_ext_cap {N : ℕ} (hn : 100 ≤ N) {F : Pred} (L : Restart N) {pad Cf cf : ℝ}
    (h : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T) (ho : ∃ A, L.Ok F A)
    (b : Bool) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (J S : Finset (Fin N))
    (Z : Config N) (w : Fin 2 → Phase) :
    (∑ k ∈ S, arr_ext_cost F L b (arr_ext_A F.E L.I b χ J Z) (Z k) w) ≤ (N:ℝ)^6 := by
  obtain ⟨A,hA⟩ := ho
  obtain ⟨hqh,_,hh,_,_,_,hsq,hq⟩ := arr_ext_scales L (by omega) ⟨A,hA⟩
  obtain ⟨hhp,_⟩ := arr_rep_time (by omega) hA
  obtain ⟨_,hcap,hnon⟩ := arr_ext_meas_bound (by omega) h ht hhp b χ hχ J
  have hN : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hNp : (0:ℝ) < N := by linarith
  have hN₁ : (1:ℝ) ≤ N := by linarith
  have hdp : 0 < dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hNp hhp) _
  have hq₁ : charge N ≤ 1 := inv_le_one_of_one_le₀ hN₁
  have hq₀ : 0 ≤ charge N := inv_nonneg.mpr hNp.le
  have hs₀ : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hs₁ : L.sq ≤ 1 := by
    exact (Real.sqrt_le_sqrt (mul_le_one₀ hq₁ hhp.le hh)).trans_eq Real.sqrt_one
  have he : charge N = L.I.h * (dPlus L.I.h N)^2 := by rw [hq,← hsq]; ring
  have hA' (x : Phase) : arr_ext_A F.E L.I b χ J Z x ≤ 32*(N:ℝ) := by
    refine (le_abs_self _).trans ((hcap Z x).trans ?_)
    calc
      _ = 32*(N:ℝ)*L.I.h*(L.I.b-L.I.a) := by rw [he]; field_simp [hdp.ne'] <;> ring
      _ ≤ 32*(N:ℝ)*1*1 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hh (by positivity)) (ht.length.trans hh)
          (sub_nonneg.mpr ht.order) (by positivity)
      _ = _ := by ring
  have hc (z : Phase) : arr_ext_cost F L b (arr_ext_A F.E L.I b χ J Z) z w ≤ (N:ℝ)^5 := by
    let V := arr_ext_V N
    have hV₀ (v : Pos) (y : Phase) : 0 ≤ V v y := (arr_ext_cap_V (by omega) v y).1
    have hV₁ (v : Pos) (y : Phase) : V v y ≤ (N:ℝ)^3 := (arr_ext_cap_V (by omega) v y).2
    calc
      _ ≤ 1*((32*(N:ℝ)+32*(N:ℝ)+1*(1+(N:ℝ)^3))+
          1*((N:ℝ)^3+(N:ℝ)^3)) := by
        unfold arr_ext_cost
        change arr_rep_tw F L b z (w 0) * ((_ + _ + L.sq*(1+V z.2 (w 0))) +
          L.sq*(V (w 0).2 (w 1)+V z.2 (w 1))) ≤ _
        have htw : arr_rep_tw F L b z (w 0) ≤ 1 := min_le_left _ _
        have hp₁ := hnon Z (w 0)
        have hp₂ := hnon Z z
        have hv₁ := hV₀ z.2 (w 0)
        have hv₂ := hV₀ (w 0).2 (w 1)
        have hv₃ := hV₀ z.2 (w 1)
        gcongr <;> first | positivity | apply hA' | apply hV₁
      _ = 64*(N:ℝ)+1+3*(N:ℝ)^3 := by ring
      _ ≤ 5*(N:ℝ)^3 := by
        have h₂ := pow_le_pow_right₀ hN₁ (show 2 ≤ 3 by decide)
        have h₃ : 64*(N:ℝ) ≤ (N:ℝ)^2 := by
          have hm := mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ N by linarith) hNp.le
          nlinarith only [hm]
        have h₄ : 1 ≤ (N:ℝ)^3 := one_le_pow₀ hN₁
        linarith only [h₂,h₃,h₄]
      _ ≤ _ := by
        calc
          _ ≤ (N:ℝ)^2*(N:ℝ)^3 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (by norm_num : (5:ℝ) ≤ 100^2).trans (pow_le_pow_left₀ (by norm_num) hN 2)
          _ = _ := by ring
  calc
    _ ≤ ∑ _k ∈ S, (N:ℝ)^5 := Finset.sum_le_sum fun k _ => hc (Z k)
    _ = (S.card:ℝ)*(N:ℝ)^5 := by simp [nsmul_eq_mul]
    _ ≤ (N:ℝ)*(N:ℝ)^5 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show S.card ≤ N by simpa using Finset.card_le_univ S)) (by positivity)
    _ = _ := by ring

theorem arr_ext_cut : ∃ n : ℕ, ∀ {F : Pred} {N : ℕ} (L : Restart N),
    n ≤ N → 7/10 ≤ F.E.β → (∃ A, L.Ok F A) → F.E.ε N ≤ dPlus L.I.h N/16 := by
  obtain ⟨n,hn⟩ := tasm_pow_le 16 (-700000) (-500000) (by norm_num)
  refine ⟨max 2 n,?_⟩
  intro F N L hN hβ ho
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨A,hA⟩ := ho
  obtain ⟨hhp,_⟩ := arr_rep_time (by omega) hA
  have hh := (arr_ext_scales L (by omega) ⟨A,hA⟩).2.2.1
  have he : F.E.ε N ≤ powScale (-700000) N :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta]; linarith)
  have hd : powScale (-500000) N ≤ dPlus L.I.h N := by
    have hle : (N:ℝ)*L.I.h ≤ N := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hp.le
    have hd := Real.rpow_le_rpow_of_nonpos (mul_pos hp hhp) hle (by norm_num : -(1/2:ℝ) ≤ 0)
    have hpow : powScale (-500000) N = (N:ℝ)^(-(1/2:ℝ)) := by
      unfold powScale
      congr 1
      norm_num [eta]
    rwa [hpow]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans ((hn N (by omega)).trans hd)

end ChaosF.Proofs
