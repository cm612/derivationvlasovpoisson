module
public import ChaosF.Section5.Proofs.BallVisitCentralScales
public import ChaosF.Section5.Proofs.CoefLists

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- The central regime necessarily lies below the critical radius. -/
theorem central_radius {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) : Q.r≤rc N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hpow : 0<(N:ℝ)^(-(eta/200)) := Real.rpow_pos_of_pos hn _
  have har : Q.r^2≤Q.ar N^2 := pow_le_pow_left₀ hr.le (le_max_left _ _) 2
  unfold Piece.Central Piece.Qr at hc
  have harpos : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hh := (le_div_iff₀ (show 0<likelihoodScale N*Q.ar N^2 by positivity)).mp hc
  have h := (mul_le_mul_of_nonneg_left har (show 0≤(N:ℝ)^(-(eta/200))*likelihoodScale N by positivity)).trans (by
    convert hh using 1 <;> ring)
  have h' : (N:ℝ)^(-(eta/200))*likelihoodScale N*Q.r≤scTau N^3 := by
    apply (le_of_mul_le_mul_right _ hr)
    nlinarith only [h]
  unfold rc
  rw [Real.rpow_neg hn.le] at h'
  apply (le_div_iff₀ hp).mpr
  have hpp : 0<(N:ℝ)^(eta/200) := Real.rpow_pos_of_pos hn _
  have he := (div_le_iff₀ hpp).mp (show likelihoodScale N*Q.r/(N:ℝ)^(eta/200)≤scTau N^3 by convert h' using 1 <;> ring)
  linarith only [he]

/-- The central row-square budget follows directly from the checked
large-edge square budget, retaining all sources in each receiving row. -/
theorem central_edge_row_budget {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N)
    (a : Fin N→Fin N→Phase) (S : Finset (Fin N)) {K : ℝ} (hK : 0≤K)
    (hdeg : ∀ i∈S,((univ.filter (fun k=>tStar N<‖a i k‖ ∨ tStar N<‖a k i‖)).card:ℝ)≤K)
    (hsum : ∑ i∈S,∑ k∈(univ.erase i).filter (fun k=>tStar N<‖a i k‖),‖a i k‖^2≤K*scH N) :
    (∀ i∈S,((edges a (Q.tc N) i).card:ℝ)≤K) ∧
    (∑ i∈S,rowD a Q.ell (Q.tc N) i)≤K*(scH N/Q.ell^2) := by
  obtain ⟨hell,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc
  have hsub (i : Fin N) : edges a (Q.tc N) i⊆(univ.erase i).filter (fun k=>tStar N<‖a i k‖) := by
    intro k hk
    obtain ⟨hki,hk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hki,htc.trans_lt hk⟩
  refine ⟨?_,?_⟩
  · intro i hi
    apply le_trans _ (hdeg i hi)
    exact_mod_cast Finset.card_le_card (show edges a (Q.tc N) i⊆_ from fun k hk=>
      mem_filter.mpr ⟨mem_univ _,Or.inl (htc.trans_lt (mem_filter.mp hk).2)⟩)
  · calc
      _ ≤ ∑ i∈S,∑ k∈(univ.erase i).filter (fun k=>tStar N<‖a i k‖),‖a i k‖^2/Q.ell^2 :=
        sum_le_sum (fun i _=> (sum_le_sum (fun k _=>show edgeD a Q.ell i k≤_ from min_le_right _ _)).trans
          (sum_le_sum_of_subset_of_nonneg (hsub i) (fun k _ _=>by positivity)))
      _ = (∑ i∈S,∑ k∈(univ.erase i).filter (fun k=>tStar N<‖a i k‖),‖a i k‖^2)/Q.ell^2 := by simp_rw [Finset.sum_div]
      _ ≤ _ := (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
