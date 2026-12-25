module
public import ChaosF.Section5.Proofs.MidLinearColourRecovery

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

theorem mid_off_const {N : ℕ} (S : Finset (Fin N)) (M : ℝ) (hM : 0≤M) :
    centralOffSum S (fun _ _=>M)≤(N:ℝ)^2*M := by
  have hS : (S.card:ℝ)≤N := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin N)
  unfold centralOffSum
  calc
    _ ≤ ∑ _i∈S,(N:ℝ)*M := sum_le_sum fun i _=>by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((by exact_mod_cast Finset.card_le_card (erase_subset i S):((S.erase i).card:ℝ)≤S.card).trans hS) hM
    _ = (S.card:ℝ)*((N:ℝ)*M) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by ring)

/-- Polynomial crude total over every colour, including colours
outside the conditioned geometry. No velocity or position cap is
used here. -/
theorem mid_linear_crude {N : ℕ} (hN : 2≤N)
    (W : Phase→Phase→ℝ) (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (U ell Cw Cg : ℝ) (hU : 0≤U) (hell : 0<ell) (hCw : 0≤Cw) (hCg : 0≤Cg)
    (hUell : U/ell≤2*(N:ℝ))
    (hW : ∀ x y,0≤W x y ∧ W x y≤Cw)
    (hG : ∀ x y,‖G x y‖≤Cg*(U/ell)*W x y) (hC : ∀ x y,‖C x y‖≤4)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) :
    |midColumnTotal (midLinearColumn G C S c) S c w|≤40*(1+Cg)*(1+Cw)*(N:ℝ)^4 ∧
    midColumnTotal (midPositiveColumn W C U ell S c) S c w≤40*(1+Cg)*(1+Cw)*(N:ℝ)^4 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hcoef : 0≤Cg*(U/ell) := by positivity
  have hG' (x y : Phase) : ‖G x y‖≤2*Cg*Cw*(N:ℝ) := by
    calc _ ≤ _ := hG x y
         _ ≤ Cg*(2*N)*Cw := mul_le_mul (mul_le_mul_of_nonneg_left hUell hCg) (hW x y).2 (hW x y).1 (by positivity)
         _ = _ := by ring
  have hK (x y z : Phase) : |G x y (C x z).1|≤8*Cg*Cw*(N:ℝ) := by
    have hnorm : ‖(C x z).1‖≤4 := (le_max_left _ _).trans (hC x z)
    exact ((G x y).le_opNorm _).trans ((mul_le_mul (hG' x y) hnorm (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hs' : 8*Cg*Cw≤40*(1+Cg)*(1+Cw) := by nlinarith only [mul_nonneg hCg hCw,hCg,hCw]
  constructor
  · rw [mid_linear_colour_eq]
    exact (central_colour_crude _ S c w (8*Cg*Cw*N) (by positivity) hK).trans
      ((by ring : (N:ℝ)^3*(8*Cg*Cw*N)=8*Cg*Cw*(N:ℝ)^4).trans_le (mul_le_mul_of_nonneg_right hs' (by positivity)))
  · have hrow (i : Fin N) : ‖midPartRow C c w i‖≤4*(N:ℝ) := by
      unfold midPartRow midColourSum
      calc
        _ ≤ ∑ k,‖if c k=true then midClipArray C w i k else 0‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin N,(4:ℝ) := sum_le_sum fun k _=>by
          split
          · unfold midClipArray; split; simp; exact hC _ _
          · simp
        _ = _ := by simp; ring
    rw [mid_positive_colour_eq]
    unfold midColourPairTotal
    have hterm (i j : Fin N) : U*W (w i) (w j)*F0 (4*‖midColourSum (midClipArray C w) c i‖/ell)≤32*Cw*(N:ℝ)^2 := by
      have hF : F0 (4*‖midPartRow C c w i‖/ell)≤4*‖midPartRow C c w i‖/ell := by
        unfold F0; exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
      calc
        _ ≤ U*W (w i) (w j)*(4*‖midPartRow C c w i‖/ell) :=
          mul_le_mul_of_nonneg_left hF (mul_nonneg hU (hW _ _).1)
        _ = 4*(U/ell)*W (w i) (w j)*‖midPartRow C c w i‖ := by ring
        _ ≤ 4*(2*N)*Cw*(4*N) := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hUell (by norm_num)) (hW _ _).2 (hW _ _).1 (by positivity)) (hrow i) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h := central_off_le S (fun i j=>if c i=true ∧ c j=false then U*W (w i) (w j)*F0 (4*‖midColourSum (midClipArray C w) c i‖/ell) else 0)
      (fun _ _=>32*Cw*(N:ℝ)^2) (fun i _ j _=>by split; exact hterm i j; positivity)
    refine h.trans ((mid_off_const S (32*Cw*(N:ℝ)^2) (by positivity)).trans ?_)
    have hc : 32*Cw≤40*(1+Cg)*(1+Cw) := by nlinarith only [hCg,hCw,mul_nonneg hCg hCw]
    exact ((by ring : (N:ℝ)^2*(32*Cw*(N:ℝ)^2)=32*Cw*(N:ℝ)^4).trans_le (mul_le_mul_of_nonneg_right hc (by positivity)))

end ChaosF.Proofs
