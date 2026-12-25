module

public import ChaosF.Section3.Proofs.RfFinal
public import ChaosF.Section3.Proofs.RfTent
public import ChaosF.Section3.Proofs.RfShort
public import ChaosF.Section3.Proofs.RfKin
public import ChaosF.Section3.Proofs.RfNu

/-! # Part F, Section 3: the refined row estimate from its pieces; only the pair budget `rf_pairsStmt` is an input here -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

theorem rf_row_final (hpairs : rf_pairsStmt) : rf_rowStmt := by
  have htent := rf_tent_piece
  have hshort := rf_short_piece_T0
  have hkin := rf_kin_piece_T0
  have hnu := rf_nu_piece
  obtain ⟨Cn, hCn, hnu⟩ := hnu
  refine ⟨24000000 * Cn, by positivity, ?_⟩
  intro N ζ P A γ T B J0 k Λ C1 Ea ev Xm Vb ρ K hζ hn hΛ hsys hcard hγ hvel htp hrow hkp hbox
  obtain ⟨H, hH⟩ := htent N ζ P A γ T B J0 k C1 Ea ev Xm K hζ hn hsys hcard hvel
  have hP := hn.par
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hη : 0 < P.eta := hP.eta_pos
  have hk : 0 ≤ k := le_trans zero_le_one hn.one_le_k
  have hT0 : 0 ≤ T := by
    have h1 := hbox.central
    have h2 := hbox.le
    have h3 : 0 ≤ 3 * P.J * P.τ0 := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hP.one_le_J)) hτ0.le
    linarith [h1.1, h1.2]
  have hlk : P.lam * k ≤ 1 := hn.lam_k.trans hP.eta_le
  have hL0 : 0 ≤ logScale N := le_trans (by norm_num) hn.logN
  set Cs : ℝ := 10000 * Λ / P.eta ^ 2 with hCs
  set Ck : ℝ := 2000 * Λ with hCk
  set Bn : ℝ := Cn * logScale N ^ 13 * max 1 B.U with hBn
  have hCs0 : 0 ≤ Cs := div_nonneg (by linarith) (sq_nonneg _)
  have hCk0 : 0 ≤ Ck := by positivity
  have hBn0 : 0 ≤ Bn := mul_nonneg (mul_nonneg hCn.le (pow_nonneg hL0 _))
    (le_trans zero_le_one (le_max_left _ _))
  have hS : ∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ), (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) →
      (S.card : ℝ) ≤ Cs * k * h ^ 3 := by
    intro h h1 hJ S hS
    refine (hshort N ζ P A γ T H B J0 k C1 Ea ev Xm ρ (Λ * k ^ 2) K hζ hn hsys hH htp hrow hT0 h h1 hJ S hS).trans ?_
    have e : 10000 * (Λ * k ^ 2) * P.lam * h ^ 3 / P.eta ^ 2 = Cs * k * h ^ 3 * (P.lam * k) := by
      rw [hCs]; ring
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg (mul_nonneg hCs0 hk) (pow_nonneg (by linarith) _)) hlk
  have hK : ∀ h R : ℝ, 0 < h → h ≤ P.J → 1 ≤ R → ∀ S : Finset (Fin N × Fin N × ℤ),
      (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) → (S.card : ℝ) ≤ Ck * k ^ 2 * R * max 1 h := by
    intro h R h0 hJ hR S hS
    refine (hkin N ζ P A γ T H B J0 k C1 Ea ev Xm (Λ * k ^ 2) K hζ hn hsys hH hkp hT0 h R h0 hJ hR S hS).trans
      (le_of_eq ?_)
    rw [hCk]; ring
  have h3J : 0 ≤ 3 * P.J * P.τ0 := mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hP.one_le_J)) hτ0.le
  have hα0 : 0 ≤ B.α := h3J.trans hbox.central.1
  have hβT : B.β ≤ T := by linarith [hbox.central.2]
  have hf0 : ∀ i ∈ A, ∀ u, 0 ≤ rf_f P B γ i u := fun i _ u =>
    rf_f_nonneg P hP.ε_pos B hbox.U_pos.le hbox.a_pos.le γ i u
  have hfi : ∀ i ∈ A, IntervalIntegrable (rf_f P B γ i) volume B.α B.β := by
    intro i _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbox.le]
    refine (rf_f_int P hP.ε_pos B γ (T := T) i ?_ ?_ (fun m hm e he => (hbox.cont m hm e he).1)).mono_set
      (Icc_subset_Icc hα0 hβT)
    · exact fun u hu => (hsys.position i (Finset.mem_univ _) u hu).continuousWithinAt
    · exact fun u hu => (hsys.velocity i (Finset.mem_univ _) u hu).continuousWithinAt
  have hE : ∀ τ ∈ B.E, τ ∈ Icc B.α B.β := by
    intro τ hτ
    unfold rf_Box.E rf_Box.M at hτ
    rcases Finset.mem_union.1 hτ with h | h
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      refine ⟨?_, hbox.n_le m (Finset.mem_range.1 hm)⟩
      exact le_add_of_nonneg_right (mul_nonneg m.cast_nonneg hbox.a_pos.le)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      refine ⟨le_min hbox.le ?_, min_le_left _ _⟩
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hbox.a_pos.le)
  have hN : ∀ i ∈ A, ∀ h : ℝ, 0 < h → h ≤ P.J → ∀ q : ℤ, (∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t) →
      rf_nu B.α B.β h P.τ0 q (rf_f P B γ i) B.E ≤ Bn * (1 + J0 * min 1 (1 / h)) := fun i hi h h0 hJ q hq =>
    hnu N ζ P A γ T H B J0 k C1 Ea ev Xm Vb K hζ hn hsys hγ hbox hH i hi h h0 hJ q hq
  have key := hpairs N ζ P A γ T H B J0 k C1 Ea ev Xm Cs Ck Bn B.α B.β K (rf_f P B γ) B.E hζ hn hsys hcard hγ hH
    hCs0 hCk0 hBn0 hS hK hbox.le hbox.central.1 hbox.central.2 hE hf0 hfi hN
  refine key.trans (add_le_add le_rfl ?_)
  have hJ0 : 0 ≤ P.J := le_trans zero_le_one hP.one_le_J
  have hsum : Cs + Ck ≤ 12000 * (Λ / P.eta ^ 2) := by
    have h1 : Λ ≤ Λ / P.eta ^ 2 := by
      rw [le_div_iff₀ (pow_pos hη 2)]
      exact mul_le_of_le_one_right hΛ (pow_le_one₀ hη.le hP.eta_le)
    have e : Cs = 10000 * (Λ / P.eta ^ 2) := by rw [hCs]; ring
    rw [e, hCk]; linarith
  have hX : 0 ≤ 2000 * ((K : ℝ) + 1) ^ 2 := by positivity
  calc 2000 * ((K : ℝ) + 1) ^ 2 * (Cs + Ck) * Bn * k * P.J
      ≤ 2000 * ((K : ℝ) + 1) ^ 2 * (12000 * (Λ / P.eta ^ 2)) * Bn * k * P.J := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hX) hBn0) hk) hJ0
    _ = _ := by rw [hBn]; ring

/-! ## The fields of `Work.FixedBounds` and `tent_unif` in the form used by the pieces -/

end ChaosF.Proofs
