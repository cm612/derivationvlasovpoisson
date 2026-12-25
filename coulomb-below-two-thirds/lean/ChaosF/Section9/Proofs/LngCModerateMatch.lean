module

public import ChaosF.Section9.Proofs.LngCPushBinTest
public import ChaosF.Section9.Proofs.LngCModeratePartnerCost
public import ChaosF.Section9.Proofs.LngCModerateCap

/-! Count disjoint slow partners at one level of a moderate-prefix test. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical
open scoped BigOperators

/-- The ordinary and secondary partner counts share the per-level logarithmic budget. -/
theorem lngC_mod_match {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (hm : 2 ≤ P.m)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (hC : 0 < P.C) (hl : logScale N ≤ (N : ℝ) ^ P.κ)
    (hβ : BetaRange D.β) (hp : PartnerVisit P D) (D' : ℝ)
    (hk : likelihoodScale N ≤ D.k * (sc xD N / D')) (x : ℝ) (hx : x ∈ Icc xe xD)
    (L : Finset VisitTest) (hL : FinalList P D D' x L) (M : Finset (Fin N × Fin N)) (hM : Apart D M)
    (he : ∀ e ∈ M, ¬ Sec D e.1 ∧ (∃ τ ∈ L, ∃ u, Hits P D τ u e.1) ∧
      Meets D (P.Lv N * sc (xT + (if Sec D e.2 then xf else xD)) N)
        (P.Lv N * sc (xVp x) N) e.1 e.2) :
    (M.card : ℝ) ≤ 6 * P.C * (D.k * (sc xD N / D') / logScale N) := by
  let K := D.k * (sc xD N / D')
  let D₁ : Block N := { D with k := K }
  have hOk (τ : VisitTest) : LOk P D τ ↔ LOk P D₁ τ := by
    constructor <;> intro h <;> exact ⟨h.path, h.slab, h.mesh, h.poly⟩
  have hp₁ : PartnerVisit P D₁ := by
    intro L y V hvalid hpoly hV hy pairs hpairs hpair
    exact hp L y V (fun τ hτ => (hOk τ).2 (hvalid τ hτ)) hpoly hV hy pairs hpairs hpair
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hK : 0 ≤ K := (Real.rpow_nonneg (Nat.cast_nonneg N) _ : 0 ≤ likelihoodScale N).trans hk
  have hlog : 0 < logScale N := zero_lt_one.trans_le (st_logScale_one hN)
  have hb : -(73 / 1000 : ℝ) ≤ xVp x ∧ xVp x ≤ 0 := by
    obtain ⟨hx₁, hx₂⟩ := hx
    unfold xVp lev xD xe eta at *
    norm_num at *
    constructor <;> linarith
  have hmean (d w : ℝ) (hd : (d = xD ∧ w = 0) ∨ (d = xf ∧ w = xrho)) :
      sc w N * ((N * ∑ τ ∈ L, τ.mean) * (N * sc xT N * sc (xT + d) N ^ 2 * sc (xVp x) N ^ 4)) ≤
        (N : ℝ) ^ (-(2 * P.κ)) * D₁.k :=
    (lngC_mod_partner_cost hN P D hβ D' hK hκ x hx L hL (xVp x) (by linarith) d w hd).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith [hκ.1])) hK)
  have hcard : (L.card : ℝ) ≤ K / logScale N := lngC_mod_final_card hN P hκ.1 hl D D' x L hL hK
  have hcap (q : ℝ) (hq : q ≤ (N : ℝ) ^ (-(2 * P.κ)) * D₁.k) :
      cap (N := N) P L.card q ≤ (3 * P.C / logScale N) * D₁.k := by
    have hq' : (N : ℝ) ^ P.κ * q ≤ K / logScale N := by
      calc
        _ ≤ (N : ℝ) ^ P.κ * ((N : ℝ) ^ (-(2 * P.κ)) * K) :=
          mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hNpos.le _)
        _ = K / (N : ℝ) ^ P.κ := by
          rw [← mul_assoc, ← Real.rpow_add hNpos, show P.κ + -(2 * P.κ) = -P.κ by ring,
            Real.rpow_neg hNpos.le, div_eq_mul_inv, mul_comm]
        _ ≤ _ := div_le_div_of_nonneg_left hK hlog hl
    calc
      _ ≤ P.C * (1 + 2) * (K / logScale N) :=
        lngC_mod_cap hN P hC K L.card q 1 hk (by simpa only [one_mul] using hcard) hq'
      _ = _ := by change P.C * (1 + 2) * (K / logScale N) = (3 * P.C / logScale N) * K; ring
  have hcount := lngC_push_bin_test hN P D₁ hm hp₁ (xVp x) hb L
    (fun τ hτ => (hOk τ).1 (hL.ok τ hτ).1) hmean (3 * P.C / logScale N) hcap M hM he
  refine hcount.trans_eq ?_
  change 2 * ((3 * P.C / logScale N) * K) = 6 * P.C * (K / logScale N)
  ring

end ChaosF.Proofs
