module
public import ChaosF.Section5.Proofs.CentralPairPrice

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_actual_clip_global {χ : ℝ→ℝ} {C : ℝ}
    (h : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    {ell : ℝ} (hell : 0<ell) (e : Phase) :
    (0≤theta χ ell e ∧ theta χ ell e≤1) ∧
    theta χ ell e≤centralCapNorm (ell⁻¹ • e) ∧
    ‖(clipPhi χ ell e).1‖/ell≤2*centralCapNorm (ell⁻¹ • e) := by
  have hθ : theta χ ell e=theta χ 1 (ell⁻¹ • e) := by simp [theta]
  have hφ : ell⁻¹ • (clipPhi χ ell e).1=(clipPhi χ 1 (ell⁻¹ • e)).1 := by
    simp [clipPhi,smul_comm ell⁻¹]
  rw [hθ]
  refine ⟨h.θrange _,(central_clip_theta_bound h _).trans ?_,?_⟩
  · rw [pow_two]
    exact mul_le_of_le_one_right (central_cap_nonneg _) (central_cap_le_one _)
  · rw [←central_normal_norm hell,hφ]
    exact h.φbound _

theorem central_actual_cap_row {N : ℕ} (a : Fin N→Fin N→Phase) (e : Phase) (R : ℝ)
    {ell tc : ℝ} (hell : 0<ell) (i : Fin N) (herr : ‖e-∑ k∈univ.erase i,a i k‖≤R) :
    centralCapNorm (ell⁻¹ • e)≤centralRowG a ell tc i+rowZ a ell tc i+min 1 (R/ell) := by
  let s := ∑ k∈univ.erase i,a i k
  let b := ell⁻¹ • (coefC (clipPsi tc) a i).1
  let a' := fun k=>ell⁻¹ • a i k
  have hs : ell⁻¹ • s=b+∑ k∈edges a tc i,a' k := by
    unfold b a' s; rw [←smul_sum,←smul_add,central_row_split]
  have hb : centralCapNorm b=centralRowG a ell tc i := by
    unfold centralCapNorm b centralRowG rowU
    rw [central_normal_norm hell,central_row_sum_norm]
  have hZ : (∑ k∈edges a tc i,centralCapNorm (a' k))=rowZ a ell tc i := (central_row_cap_sum a hell i (tc:=tc)).2.1
  have hs' : centralCapNorm (ell⁻¹ • s)≤centralRowG a ell tc i+rowZ a ell tc i := by
    rw [hs]
    exact (central_cap_add _ _).trans (by rw [←hb,←hZ]; exact add_le_add_right (central_cap_sum _ _) _)
  have he : ‖ell⁻¹ • e-ell⁻¹ • s‖≤R/ell := by
    rw [←smul_sub,central_normal_norm hell]; exact div_le_div_of_nonneg_right herr hell.le
  exact (central_cap_sub_le he).trans (by linarith only [hs'])

/-- For a directed cross term, either factor can be very large
before clipping. Only the rare/cubes price of the two rows enters. -/
theorem central_actual_cross {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (a : Fin N→Fin N→Phase) (e : Fin N→Phase) (R : Fin N→ℝ)
    {ell tc Λ : ℝ} (hell : 0<ell) (htc : tc≤ell) (hΛ : 1≤Λ)
    (i j : Fin N) (hJi : ((edges a tc i).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) (hej : ‖e j-∑ k∈univ.erase j,a j k‖≤R j) :
    theta χ ell (e i)*(theta χ ell (e j)+‖(clipPhi χ ell (e j)).1‖/ell)≤
      3090*C*Λ^4*(centralGoodPrice a ell tc R i j+centralGoodPrice a ell tc R j i) := by
  let D := rowD a ell tc i
  let H := centralRowH a ell tc R i
  let g := centralRowG a ell tc j
  let Z := rowZ a ell tc j
  let ρ := min 1 (R j/ell)
  let θ := theta χ ell (e i)
  let θ' := theta χ ell (e j)
  let φ := ‖(clipPhi χ ell (e j)).1‖/ell
  have hD := (central_row_nonneg a hell i (tc:=tc)).1
  have hDΛ := (central_rowD_le_card a hell i (tc:=tc)).trans hJi
  obtain ⟨hDj,hZj,hBj,huj⟩ := central_row_nonneg a hell j (tc:=tc)
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  have hΛ0 : 0≤Λ := zero_le_one.trans hΛ
  have hρ : 0≤ρ := le_min zero_le_one (div_nonneg ((norm_nonneg _).trans hej) hell.le)
  have hHi : 0≤H := by unfold H centralRowH F1; have := (central_row_nonneg a hell i (tc:=tc)).2.2.2; have := (norm_nonneg _).trans hei; positivity
  have hθ := central_actual_clip_global hC hell (e i)
  obtain ⟨⟨hθ'0,hθ'1⟩,hθ'cap,hφcap⟩ := central_actual_clip_global hC hell (e j)
  have hcap := central_actual_cap_row a (e j) (R j) hell (tc:=tc) j hej
  have hcap1 := central_cap_le_one (ell⁻¹ • e j)
  have hb : θ'+φ≤3 := by dsimp [θ',φ]; linarith only [hθ'1,hφcap,hcap1]
  have hb' : θ'+φ≤3*(g+Z+ρ) := by dsimp [θ',φ,g,Z,ρ]; linarith only [hθ'cap,hφcap,hcap]
  have hb0 : 0≤θ'+φ := add_nonneg hθ'0 (by dsimp [φ]; positivity)
  have hrow := (central_row_actual hχ hC a hell htc i (e i) (R i) Λ hΛ hJi hei).2.1
  have hrow' : θ≤1030*C*Λ^3*(D+H) := by
    dsimp [θ,D,H,centralRowH]; convert hrow using 1; ring
  have hθb := mul_le_mul_of_nonneg_right hrow' hb0
  have hDb := mul_le_mul_of_nonneg_left hb' hD
  have hHb := mul_le_mul_of_nonneg_left hb hHi
  have hDb' := mul_le_mul_of_nonneg_right hDΛ hρ
  have hprice : H+D*(g+Z)+Λ*ρ≤Λ*(centralGoodPrice a ell tc R i j+centralGoodPrice a ell tc R j i) := by
    have hi0 := (norm_nonneg _).trans hei
    have hj0 := (norm_nonneg _).trans hej
    obtain ⟨hDi,hZi,hBi,hui⟩ := central_row_nonneg a hell i (tc:=tc)
    have hgi : 0≤centralRowG a ell tc i := le_min zero_le_one hui
    have hgj : 0≤g := le_min zero_le_one huj
    have hfi : 0≤F1 (rowU a ell tc i) := by unfold F1; positivity
    have hfj : 0≤F1 (rowU a ell tc j) := by unfold F1; positivity
    have hp₁ : H+D*(g+Z)≤centralGoodPrice a ell tc R i j := by
      unfold centralGoodPrice
      change _≤H+D*(centralRowG a ell tc i+g+Z)+rowB a ell tc i
      nlinarith only [mul_nonneg hD hgi,hBi]
    have hp₂ : ρ≤centralGoodPrice a ell tc R j i := by
      unfold centralGoodPrice centralRowH
      change ρ≤ρ+F1 (rowU a ell tc j)+rowD a ell tc j*(g+centralRowG a ell tc i+rowZ a ell tc i)+rowB a ell tc j
      nlinarith only [hfj,hBj,show 0≤rowD a ell tc j*(g+centralRowG a ell tc i+rowZ a ell tc i) by positivity]
    have hpg := central_good_price_nonneg a hell R i j hi0 (tc:=tc)
    exact (add_le_add hp₁ (mul_le_mul_of_nonneg_left hp₂ hΛ0)).trans (by
      rw [mul_add]; exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_right hΛ hpg) _)
  have hsmall : (D+H)*(θ'+φ)≤3*(H+D*(g+Z)+Λ*ρ) := by
    nlinarith only [hDb,hHb,hDb']
  have hlarge := mul_le_mul_of_nonneg_left (hsmall.trans (mul_le_mul_of_nonneg_left hprice (by norm_num)))
    (by positivity : 0≤1030*C*Λ^3)
  change θ*(θ'+φ)≤_
  exact hθb.trans (by
    calc _ = (1030*C*Λ^3)*((D+H)*(θ'+φ)) := by ring
         _ ≤ _ := hlarge.trans_eq (by ring))

end ChaosF.Proofs
