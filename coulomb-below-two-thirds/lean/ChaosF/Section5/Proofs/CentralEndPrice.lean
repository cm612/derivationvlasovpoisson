module
public import ChaosF.Section5.Proofs.CentralRowCross

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

noncomputable def centralExceptionalPrice {N : ℕ} (χ : ℝ→ℝ) (a : Fin N→Fin N→Phase) (ell tc : ℝ) (i j : Fin N) : ℝ :=
  1+rowZ a ell tc i+rowZ a ell tc j+(‖coefC (clipPhi χ ell) a i‖+‖coefC (clipPhi χ ell) a j‖)/ell

noncomputable def centralEndPrice {N : ℕ} (χ : ℝ→ℝ) (a : Fin N→Fin N→Phase) (ell tc : ℝ)
    (R : Fin N→ℝ) (A : Finset (Fin N)) (i j : Fin N) : ℝ :=
  if i∈A ∨ j∈A then centralExceptionalPrice χ a ell tc i j
  else centralGoodPrice a ell tc R i j+centralGoodPrice a ell tc R j i

theorem central_coef_theta_le {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (htc : tc≤ell) (i : Fin N) :
    0≤coefC (theta χ ell) a i ∧ coefC (theta χ ell) a i≤rowZ a ell tc i := by
  rw [central_row_theta_split hχ a hell htc i]
  refine ⟨sum_nonneg fun k _=>(hC.θrange _).1,?_⟩
  rw [←(central_row_cap_sum a hell i (tc:=tc)).2.1]
  apply sum_le_sum
  intro k _
  exact (central_clip_theta_bound hC _).trans (by
    rw [pow_two]; exact mul_le_of_le_one_right (central_cap_nonneg _) (central_cap_le_one _))

theorem central_end_price_nonneg {N : ℕ} (χ : ℝ→ℝ) (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell)
    (R : Fin N→ℝ) (A : Finset (Fin N)) (i j : Fin N) (hi : 0≤R i) (hj : 0≤R j) :
    0≤centralEndPrice χ a ell tc R A i j := by
  unfold centralEndPrice
  split
  · unfold centralExceptionalPrice
    have := (central_row_nonneg a hell i (tc:=tc)).2.1
    have := (central_row_nonneg a hell j (tc:=tc)).2.1
    positivity
  · exact add_nonneg (central_good_price_nonneg a hell R i j hi) (central_good_price_nonneg a hell R j i hj)

theorem central_end_price_symm {N : ℕ} (χ : ℝ→ℝ) (a : Fin N→Fin N→Phase) (ell tc : ℝ)
    (R : Fin N→ℝ) (A : Finset (Fin N)) (i j : Fin N) :
    centralEndPrice χ a ell tc R A i j=centralEndPrice χ a ell tc R A j i := by
  unfold centralEndPrice
  by_cases h : i∈A ∨ j∈A
  · rw [if_pos h,if_pos (Or.symm h)]; unfold centralExceptionalPrice; ring
  · rw [if_neg h,if_neg (fun hh=>h (Or.symm hh))]; ring

theorem central_clip_row_error_price {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (a : Fin N→Fin N→Phase) (e : Fin N→Phase) (R : Fin N→ℝ) {ell tc Λ : ℝ}
    (hell : 0<ell) (htc : tc≤ell) (hΛ : 1≤Λ) (i j : Fin N)
    (hJi : ((edges a tc i).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) :
    |theta χ ell (e i)-coefC (theta χ ell) a i|+
      ‖(clipPhi χ ell (e i)).1-(coefC (clipPhi χ ell) a i).1‖/ell≤
      514*C*Λ^2*centralGoodPrice a ell tc R i j := by
  have h := (central_row_actual hχ hC a hell htc i (e i) (R i) Λ hΛ hJi hei).1
  apply h.trans
  obtain ⟨hD,hZ,hB,hu⟩ := central_row_nonneg a hell i (tc:=tc)
  obtain ⟨hDj,hZj,hBj,huj⟩ := central_row_nonneg a hell j (tc:=tc)
  have hg : 0≤min 1 (rowU a ell tc j) := le_min zero_le_one huj
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  unfold centralGoodPrice centralRowH centralRowG
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg hD hg,mul_nonneg hD hZj]

theorem central_clip_row_error_exceptional {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (a : Fin N→Fin N→Phase) (e : Fin N→Phase) {ell tc : ℝ}
    (hell : 0<ell) (htc : tc≤ell) (i : Fin N) :
    |theta χ ell (e i)-coefC (theta χ ell) a i|+
      ‖(clipPhi χ ell (e i)).1-(coefC (clipPhi χ ell) a i).1‖/ell≤
      3+rowZ a ell tc i+‖coefC (clipPhi χ ell) a i‖/ell := by
  obtain ⟨⟨hθ0,hθ1⟩,_,hφ⟩ := central_actual_clip_global hC hell (e i)
  obtain ⟨ht0,ht1⟩ := central_coef_theta_le hχ hC a hell htc i
  have hθ := (abs_sub (theta χ ell (e i)) (coefC (theta χ ell) a i)).trans
    (by rw [abs_of_nonneg hθ0,abs_of_nonneg ht0])
  have hcap := central_cap_le_one (ell⁻¹ • e i)
  have hnorm := div_le_div_of_nonneg_right
    (norm_sub_le ((clipPhi χ ell (e i)).1) ((coefC (clipPhi χ ell) a i).1)) hell.le
  have hproj := div_le_div_of_nonneg_right (norm_fst_le (coefC (clipPhi χ ell) a i)) hell.le
  rw [add_div] at hnorm
  linarith only [hθ,hφ,hcap,hnorm,hproj,hθ1,ht1]

end ChaosF.Proofs
