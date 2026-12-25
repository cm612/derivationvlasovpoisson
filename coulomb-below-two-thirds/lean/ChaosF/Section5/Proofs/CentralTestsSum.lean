module
public import ChaosF.Section5.Proofs.CentralEndPriceSum
public import ChaosF.Section5.Proofs.CentralPiecePair

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_tests_price {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (E : Env) (A t : ℝ)
    (w : Config N) (a : Fin N→Fin N→Phase) (R : Fin N→ℝ) (𝒜 S : Finset (Fin N)) (Λ δ : ℝ)
    (hell : 0<Q.ell) (hκ : 0≤Q.kap N) (hW : ∀ x y,0≤Q.U N*Q.I E N A t x y)
    (hR : ∀ i∈S,0≤R i)
    (herr : ∑ i∈S,∑ j∈S.erase i,Q.U N/Q.ell*Q.I E N A t (w i) (w j)*R i≤δ)
    (htest : CentralTests χ Q E A t w a 𝒜 S Λ δ) :
    centralOffSum S (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*centralEndPrice χ a Q.ell (Q.tc N) R 𝒜 i j)≤7*δ := by
  let W := fun i j : Fin N=>Q.U N*Q.I E N A t (w i) (w j)
  have hW' (i j : Fin N) : 0≤W i j := hW _ _
  have hWs (i j : Fin N) : W i j=W j i := by unfold W; rw [central_piece_I_symm Q E N A t (w i) (w j)]
  have herr' : centralOffSum S (fun i j=>W i j*(R i/Q.ell))≤δ := by
    convert herr using 1
    unfold W centralOffSum
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  exact central_end_price_sum χ a hell hκ R S 𝒜 W hW' hWs hR δ herr' htest.rare htest.cubes htest.exceptional

theorem central_tests_signed {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (E : Env) (A t : ℝ)
    (w : Config N) (a : Fin N→Fin N→Phase) (𝒜 S : Finset (Fin N)) (Λ δ σ : ℝ)
    (hσ : |σ|≤1) (htest : CentralTests χ Q E A t w a 𝒜 S Λ δ) :
    |centralOffSum S (centralDirected χ Q E t σ w a)|≤3*δ/2 := by
  let F := fun i j : Fin N=>Q.G E N t (w i) (w j) (coefC (clipPhi χ Q.ell) a i).1
  let G := fun i j : Fin N=>Q.P E N t (w i) (w j)*coefC (theta χ Q.ell) a i
  have he : centralDirected χ Q E t σ w a=(fun i j=>(1/2:ℝ)*F i j+σ*G i j) := by
    funext i j; unfold centralDirected centralEndpointLinear F G; ring
  rw [he,central_off_add,central_off_mul,central_off_mul]
  have hF : |centralOffSum S F|≤δ := htest.linear
  have hG : |centralOffSum S G|≤δ := htest.theta
  have hδ : 0≤δ := (abs_nonneg _).trans hF
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have h₁ := mul_le_mul_of_nonneg_left hF (by norm_num : 0≤(1/2:ℝ))
  have h₂ := mul_le_mul hσ hG (abs_nonneg _) zero_le_one
  linarith only [h₁,h₂]

end ChaosF.Proofs
