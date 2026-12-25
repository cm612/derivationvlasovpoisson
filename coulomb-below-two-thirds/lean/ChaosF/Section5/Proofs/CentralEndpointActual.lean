module
public import ChaosF.Section5.Proofs.CentralEndPrice
public import ChaosF.Section5.Proofs.CentralEndpointLocal

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_opnorm_apply {ell W : ℝ} (hell : 0<ell) (G : Phase→L[ℝ]ℝ)
    (hG : ‖G‖≤W/ell) (x : Phase) : |G x|≤W*(‖x‖/ell) :=
  ((G.le_opNorm x).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg x))).trans_eq (by ring)

theorem central_endpoint_actual {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (a : Fin N→Fin N→Phase) (e : Fin N→Phase) (R : Fin N→ℝ) (A : Finset (Fin N))
    {ell tc Λ W : ℝ} (hell : 0<ell) (htc : tc≤ell) (hΛ : 1≤Λ) (hW : 0≤W)
    (i j : Fin N) (hJi : ((edges a tc i).card:ℝ)≤Λ) (hJj : ((edges a tc j).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) (hej : ‖e j-∑ k∈univ.erase j,a j k‖≤R j)
    (σ P : ℝ) (hσ : |σ|≤1) (hP : |P|≤W) (G₁ G₂ : Phase→L[ℝ]ℝ)
    (hG₁ : ‖G₁‖≤W/ell) (hG₂ : ‖G₂‖≤W/ell) :
    |centralEndpointTerm σ P (theta χ ell (e i)) (theta χ ell (e j))
        (G₁ (clipPhi χ ell (e i)).1) (G₂ (clipPhi χ ell (e j)).1)-
      centralEndpointLinear σ P (coefC (theta χ ell) a i) (G₁ (coefC (clipPhi χ ell) a i).1)-
      centralEndpointLinear σ P (coefC (theta χ ell) a j) (G₂ (coefC (clipPhi χ ell) a j).1)|≤
      7000*C*Λ^4*W*centralEndPrice χ a ell tc R A i j := by
  let θ₁ := theta χ ell (e i)
  let θ₂ := theta χ ell (e j)
  let t₁ := coefC (theta χ ell) a i
  let t₂ := coefC (theta χ ell) a j
  let φ₁ := (clipPhi χ ell (e i)).1
  let φ₂ := (clipPhi χ ell (e j)).1
  let p₁ := (coefC (clipPhi χ ell) a i).1
  let p₂ := (coefC (clipPhi χ ell) a j).1
  let r₁ := |θ₁-t₁|
  let r₂ := |θ₂-t₂|
  let d₁ := ‖φ₁-p₁‖/ell
  let d₂ := ‖φ₂-p₂‖/ell
  obtain ⟨⟨hθ₁,hθ₁'⟩,_,hφ₁⟩ := central_actual_clip_global hC hell (e i)
  obtain ⟨⟨hθ₂,hθ₂'⟩,_,hφ₂⟩ := central_actual_clip_global hC hell (e j)
  have hL₁ := central_opnorm_apply hell G₁ hG₁ φ₁
  have hL₂ := central_opnorm_apply hell G₂ hG₂ φ₂
  have hl₁ : |G₁ φ₁-G₁ p₁|≤W*d₁ := by rw [←map_sub]; exact central_opnorm_apply hell G₁ hG₁ _
  have hl₂ : |G₂ φ₂-G₂ p₂|≤W*d₂ := by rw [←map_sub]; exact central_opnorm_apply hell G₂ hG₂ _
  have hlocal := central_endpoint_local_error σ P θ₁ θ₂ (G₁ φ₁) (G₂ φ₂) t₁ t₂ (G₁ p₁) (G₂ p₂)
    W (‖φ₁‖/ell) (‖φ₂‖/ell) r₁ r₂ d₁ d₂ hσ hW hθ₁ hθ₂ hP hL₁ hL₂ le_rfl le_rfl hl₁ hl₂
  change _≤_ at hlocal
  apply hlocal.trans
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  have hΛ0 : 0≤Λ := zero_le_one.trans hΛ
  have hΛ4 : 1≤Λ^4 := one_le_pow₀ hΛ
  have hCΛ : 1≤C*Λ^4 := one_le_mul_of_one_le_of_one_le hC.Cpos hΛ4
  have hbound : r₁+d₁+r₂+d₂+θ₁*(θ₂+‖φ₂‖/ell)+θ₂*(θ₁+‖φ₁‖/ell)≤
      7000*C*Λ^4*centralEndPrice χ a ell tc R A i j := by
    unfold centralEndPrice
    by_cases hex : i∈A ∨ j∈A
    · rw [if_pos hex]
      have hr₁ := central_clip_row_error_exceptional hχ hC a e hell htc i
      have hr₂ := central_clip_row_error_exceptional hχ hC a e hell htc j
      have hcap₁ := central_cap_le_one (ell⁻¹ • e i)
      have hcap₂ := central_cap_le_one (ell⁻¹ • e j)
      have hφ₁' : ‖φ₁‖/ell≤2 := by dsimp [φ₁]; linarith only [hφ₁,hcap₁]
      have hφ₂' : ‖φ₂‖/ell≤2 := by dsimp [φ₂]; linarith only [hφ₂,hcap₂]
      have hc₁ : θ₁*(θ₂+‖φ₂‖/ell)≤3 := (mul_le_mul_of_nonneg_left
        (show θ₂+‖φ₂‖/ell≤3 by dsimp [θ₂]; linarith only [hθ₂',hφ₂']) hθ₁).trans
          (by nlinarith only [hθ₁'])
      have hc₂ : θ₂*(θ₁+‖φ₁‖/ell)≤3 := (mul_le_mul_of_nonneg_left
        (show θ₁+‖φ₁‖/ell≤3 by dsimp [θ₁]; linarith only [hθ₁',hφ₁']) hθ₂).trans
          (by nlinarith only [hθ₂'])
      change r₁+d₁≤_ at hr₁
      change r₂+d₂≤_ at hr₂
      let B := centralExceptionalPrice χ a ell tc i j
      have hZi := (central_row_nonneg a hell i (tc:=tc)).2.1
      have hZj := (central_row_nonneg a hell j (tc:=tc)).2.1
      have hB : 0≤B := by unfold B centralExceptionalPrice; positivity
      have hsmall : r₁+d₁+r₂+d₂+θ₁*(θ₂+‖φ₂‖/ell)+θ₂*(θ₁+‖φ₁‖/ell)≤12*B := by
        unfold B centralExceptionalPrice
        rw [add_div]
        nlinarith only [hr₁,hr₂,hc₁,hc₂,hZi,hZj,
          show 0≤‖coefC (clipPhi χ ell) a i‖/ell by positivity,
          show 0≤‖coefC (clipPhi χ ell) a j‖/ell by positivity]
      exact hsmall.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hCΛ]) hB)
    · rw [if_neg hex]
      let B := centralGoodPrice a ell tc R i j+centralGoodPrice a ell tc R j i
      have hB : 0≤B := add_nonneg (central_good_price_nonneg a hell R i j ((norm_nonneg _).trans hei))
        (central_good_price_nonneg a hell R j i ((norm_nonneg _).trans hej))
      have hr₁ := central_clip_row_error_price hχ hC a e R hell htc hΛ i j hJi hei
      have hr₂ := central_clip_row_error_price hχ hC a e R hell htc hΛ j i hJj hej
      change r₁+d₁≤_ at hr₁
      change r₂+d₂≤_ at hr₂
      have hr : r₁+d₁+r₂+d₂≤514*C*Λ^2*B := by unfold B; nlinarith only [hr₁,hr₂]
      have hc₁ := central_actual_cross hχ hC a e R hell htc hΛ i j hJi hei hej
      have hc₂ := central_actual_cross hχ hC a e R hell htc hΛ j i hJj hej hei
      change θ₁*(θ₂+‖φ₂‖/ell)≤_ at hc₁
      change θ₂*(θ₁+‖φ₁‖/ell)≤_ at hc₂
      have hc : θ₁*(θ₂+‖φ₂‖/ell)+θ₂*(θ₁+‖φ₁‖/ell)≤6180*C*Λ^4*B := by unfold B; nlinarith only [hc₁,hc₂]
      have hpow : Λ^2≤Λ^4 := by
        have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hΛ) (sq_nonneg Λ)
        nlinarith only [hh]
      have hp := mul_le_mul_of_nonneg_right hpow (by positivity : 0≤514*C*B)
      nlinarith only [hr,hc,hp,show 0≤C*Λ^4*B by positivity]
  exact (mul_le_mul_of_nonneg_left hbound hW).trans_eq (by ring)

end ChaosF.Proofs
