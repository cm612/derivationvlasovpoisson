module
public import ChaosF.Section5.Proofs.CentralPiecePairFinish
public import ChaosF.Section5.Proofs.CentralTestsSum

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical RepulsiveChaos.RestartRest

set_option maxHeartbeats 750000 in
theorem central_shell_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (A : ℝ) (hA : 1 ≤ A) (CD : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → Q.Central N → ∀ t ∈ Icc 0 T,
      (∀ z z' : Phase, ContDiff ℝ 3 (Q.F E N t z z') ∧ ∀ n ≤ 3, ∀ s : Phase × Phase, ‖s‖ ≤ 2 * Q.ell →
        ‖iteratedFDeriv ℝ n (Q.F E N t z z') s‖ ≤ CD * (Q.U N * (Q.ell ^ n)⁻¹ * Q.I E N A t z z')) →
      ∀ (y z : Config N) (e : Fin N → Phase) (ay az : Fin N → Fin N → Phase) (ey ez : Fin N → ℝ) (S 𝒜y 𝒜z : Finset (Fin N)) (Λ δ : ℝ), 1 ≤ Λ →
        (∀ i, z i = y i + bracket (scH N) (e i)) → (∀ i ∈ S, ‖e i - ∑ k ∈ Finset.univ.erase i, ay i k‖ ≤ ey i) → (∀ i ∈ S, ‖e i - ∑ k ∈ Finset.univ.erase i, az i k‖ ≤ ez i) →
        (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (y i) (y j) * ey i ≤ δ) → (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (z i) (z j) * ez i ≤ δ) →
        CentralTests χ Q E A t y ay 𝒜y S Λ δ → CentralTests χ Q E A t z az 𝒜z S Λ δ →
          |pairSum S (Q.P E N t) z - pairSum S (Q.P E N t) y| ≤ C * Λ ^ m * δ := by
  obtain ⟨C,hC⟩ := central_clip_data_concrete hχ
  let B := max 1 CD
  have hB : 0≤B := zero_le_one.trans (le_max_left _ _)
  have hCD : CD≤B := le_max_right _ _
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  refine ⟨5+116200*C*B,by positivity,4,0,?_⟩
  intro E hE hET N _ hN Q hQ hc t ht hF y z e ay az ey ez S 𝒜y 𝒜z Λ δ hΛ hshift hey hez herrY herrZ htestY htestZ
  obtain ⟨hell,hU,hκ,htc,hI⟩ := central_piece_scales hN hQ hc E A t
  have hW (x y : Phase) : 0≤Q.U N*Q.I E N A t x y := mul_nonneg hU (hI _ _)
  have hP := nc_piece_symm hQ (E:=E) t
  let g := fun i j=>centralDirected χ Q E t (-1) y ay i j+centralDirected χ Q E t 1 z az i j+
    centralDefectDirected χ Q E t y ay i j
  let M := fun i j=>Q.U N*Q.I E N A t (y i) (y j)*centralEndPrice χ ay Q.ell (Q.tc N) ey 𝒜y i j
  let R := fun i j=>Q.U N*Q.I E N A t (z i) (z j)*centralEndPrice χ az Q.ell (Q.tc N) ez 𝒜z i j
  let K := 8300*C*B*Λ^4
  have hK : 0≤K := by unfold K; positivity
  have hy0 (i : Fin N) (hi : i∈S) : 0≤ey i := (norm_nonneg _).trans (hey i hi)
  have hz0 (i : Fin N) (hi : i∈S) : 0≤ez i := (norm_nonneg _).trans (hez i hi)
  have hM0 (i j : Fin N) (hi : i∈S) (hj : j∈S) : 0≤M i j :=
    mul_nonneg (hW _ _) (central_end_price_nonneg χ ay hell ey 𝒜y i j (hy0 i hi) (hy0 j hj))
  have hR0 (i j : Fin N) (hi : i∈S) (hj : j∈S) : 0≤R i j :=
    mul_nonneg (hW _ _) (central_end_price_nonneg χ az hell ez 𝒜z i j (hz0 i hi) (hz0 j hj))
  have hpair (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S) (_ : j≠i) :
      |Q.P E N t (z i) (z j)-Q.P E N t (y i) (y j)-g i j-g j i|≤K*(M i j+M j i+R i j+R j i) := by
    have h := central_piece_pair_finish hχ hC hB hCD hell htc hΛ hW hF hP
      y z ay az e ey ez 𝒜y 𝒜z i j (htestY.degree i hi) (htestY.degree j hj)
      (htestZ.degree i hi) (htestZ.degree j hj) (hey i hi) (hey j hj) (hez i hi) (hez j hj) hshift
    change _≤K*(M i j+R i j) at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hM0 j i hj hi,hR0 j i hj hi]) hK)
  have h := pair_endpoint_from_rows S (Q.P E N t) y z hP g M R K hK hpair
  have hM := central_tests_price χ Q E A t y ay ey 𝒜y S Λ δ hell hκ hW hy0 herrY htestY
  have hR := central_tests_price χ Q E A t z az ez 𝒜z S Λ δ hell hκ hW hz0 herrZ htestZ
  have hY := central_tests_signed χ Q E A t y ay 𝒜y S Λ δ (-1) (by norm_num) htestY
  have hZ := central_tests_signed χ Q E A t z az 𝒜z S Λ δ 1 (by norm_num) htestZ
  have hD : |centralOffSum S (centralDefectDirected χ Q E t y ay)|≤δ := htestY.defect
  have hg : |offdiagSum S g|≤4*δ := by
    rw [←central_off_eq]
    unfold g
    rw [central_off_add,central_off_add]
    linarith only [hY,hZ,hD,abs_add_le (centralOffSum S (centralDirected χ Q E t (-1) y ay))
      (centralOffSum S (centralDirected χ Q E t 1 z az)),
      abs_add_le (centralOffSum S (centralDirected χ Q E t (-1) y ay)+centralOffSum S (centralDirected χ Q E t 1 z az))
      (centralOffSum S (centralDefectDirected χ Q E t y ay))]
  rw [←central_off_eq S M,←central_off_eq S R] at h
  change centralOffSum S M≤7*δ at hM
  change centralOffSum S R≤7*δ at hR
  have hδ : 0≤δ := (abs_nonneg _).trans hD
  have hΛ4 : 1≤Λ^4 := one_le_pow₀ hΛ
  have hMR := mul_le_mul_of_nonneg_left (add_le_add hM hR) hK
  unfold K at hMR h
  have hΛδ := mul_le_mul_of_nonneg_right hΛ4 hδ
  nlinarith only [h,hg,hMR,hΛδ,show 0≤Λ^4*δ by positivity]

end ChaosF.Proofs
