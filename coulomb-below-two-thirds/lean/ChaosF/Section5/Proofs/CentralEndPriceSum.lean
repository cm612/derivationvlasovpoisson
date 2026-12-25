module
public import ChaosF.Section5.Proofs.CentralEndPrice
public import ChaosF.Section5.Proofs.CentralOffSum

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_good_price_sum {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc κ : ℝ}
    (hell : 0<ell) (hκ : 0≤κ) (R : Fin N→ℝ) (S A : Finset (Fin N)) (W : Fin N→Fin N→ℝ)
    (hW : ∀ i j,0≤W i j) (hR : ∀ i∈S,0≤R i) (δ : ℝ)
    (herr : centralOffSum S (fun i j=>W i j*(R i/ell))≤δ)
    (hrare : centralOffSum S (fun i j=>W i j*(rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i))≤δ)
    (hcube : centralOffSum (S\A) (fun i j=>W i j*(F1 (rowU a ell tc i)+
      rowD a ell tc i*(centralRowG a ell tc i+centralRowG a ell tc j)))≤δ) :
    centralOffSum S (fun i j=>if i∈A ∨ j∈A then 0 else W i j*centralGoodPrice a ell tc R i j)≤3*δ := by
  let F := fun i j : Fin N=>W i j*(R i/ell)
  let G := fun i j : Fin N=>W i j*(rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i)
  let H := fun i j : Fin N=>W i j*(F1 (rowU a ell tc i)+rowD a ell tc i*(centralRowG a ell tc i+centralRowG a ell tc j))
  have hF : centralOffSum S (fun i j=>if i∈A ∨ j∈A then 0 else F i j)≤δ := by
    apply (central_off_le S _ F ?_).trans herr
    intro i hi j _
    unfold F
    split
    · exact mul_nonneg (hW i j) (div_nonneg (hR i hi) hell.le)
    · exact le_rfl
  have hG : centralOffSum S (fun i j=>if i∈A ∨ j∈A then 0 else G i j)≤δ := by
    apply (central_off_le S _ G ?_).trans hrare
    intro i _ j _
    unfold G
    obtain ⟨hDi,hZi,hBi,_⟩ := central_row_nonneg a hell i (tc:=tc)
    obtain ⟨hDj,hZj,hBj,_⟩ := central_row_nonneg a hell j (tc:=tc)
    split
    · exact mul_nonneg (hW i j) (add_nonneg (mul_nonneg hDi (add_nonneg hκ hZj)) hBi)
    · exact le_rfl
  have hH : centralOffSum S (fun i j=>if i∈A ∨ j∈A then 0 else H i j)≤δ := by
    rw [central_off_good_eq]
    exact hcube
  have h := central_off_le S (fun i j=>if i∈A ∨ j∈A then 0 else W i j*centralGoodPrice a ell tc R i j)
    (fun i j=>(if i∈A ∨ j∈A then 0 else F i j)+(if i∈A ∨ j∈A then 0 else G i j)+(if i∈A ∨ j∈A then 0 else H i j)) ?_
  · rw [central_off_add,central_off_add] at h
    linarith only [h,hF,hG,hH]
  · intro i hi j _
    by_cases hij : i∈A ∨ j∈A
    · simp [hij]
    · simp only [hij,if_false]
      unfold centralGoodPrice centralRowH F G H
      rw [←mul_add,←mul_add]
      apply mul_le_mul_of_nonneg_left _ (hW i j)
      have hD := (central_row_nonneg a hell i (tc:=tc)).1
      nlinarith only [min_le_right 1 (R i/ell),mul_nonneg hD hκ]

theorem central_end_price_sum {N : ℕ} (χ : ℝ→ℝ) (a : Fin N→Fin N→Phase) {ell tc κ : ℝ}
    (hell : 0<ell) (hκ : 0≤κ) (R : Fin N→ℝ) (S A : Finset (Fin N)) (W : Fin N→Fin N→ℝ)
    (hW : ∀ i j,0≤W i j) (hWs : ∀ i j,W i j=W j i) (hR : ∀ i∈S,0≤R i) (δ : ℝ)
    (herr : centralOffSum S (fun i j=>W i j*(R i/ell))≤δ)
    (hrare : centralOffSum S (fun i j=>W i j*(rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i))≤δ)
    (hcube : centralOffSum (S\A) (fun i j=>W i j*(F1 (rowU a ell tc i)+
      rowD a ell tc i*(centralRowG a ell tc i+centralRowG a ell tc j)))≤δ)
    (hex : centralOffSum S (fun i j=>if i∈A ∨ j∈A then W i j*centralExceptionalPrice χ a ell tc i j else 0)≤δ) :
    centralOffSum S (fun i j=>W i j*centralEndPrice χ a ell tc R A i j)≤7*δ := by
  let F := fun i j : Fin N=>if i∈A ∨ j∈A then 0 else W i j*centralGoodPrice a ell tc R i j
  let G := fun i j : Fin N=>if i∈A ∨ j∈A then W i j*centralExceptionalPrice χ a ell tc i j else 0
  have hf := central_good_price_sum a hell hκ R S A W hW hR δ herr hrare hcube
  have he : (fun i j=>W i j*centralEndPrice χ a ell tc R A i j)=(fun i j=>G i j+F i j+F j i) := by
    funext i j
    unfold centralEndPrice F G
    by_cases hh : i∈A ∨ j∈A
    · simp [hh,Or.symm hh]
    · have hh' : ¬(j∈A ∨ i∈A) := fun h=>hh (Or.symm h)
      simp [hh,hh',hWs j i,mul_add]
  rw [he,central_off_add,central_off_add,central_off_swap S F]
  linarith only [hf,hex]

end ChaosF.Proofs
