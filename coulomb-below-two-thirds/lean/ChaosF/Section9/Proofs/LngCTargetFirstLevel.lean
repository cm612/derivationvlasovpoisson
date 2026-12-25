module

public import ChaosF.Section9.Proofs.LngCTargetFirstOne
public import ChaosF.Section9.Proofs.LngCTargetFirstWidth
public import ChaosF.Section9.Proofs.LngCTargetUnion

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc)
open S9 Set Classical

/-- Pool the initial catalogue over the speeds eligible at the first level. -/
theorem lngC_target_first_level :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (D : Block N) (H : Entries N)
      (P Q : Pm) (m : ℕ) (t R : ℝ) (S : Finset ℝ),
      BetaRange D.β → likelihoodScale N ≤ D.k →
      0 < P.κ ∧ P.κ ≤ 1 / 1000000000 → m ≤ P.m → 7 ≤ P.m →
      Q.Lv N = sc (P.κ / 1000) N → Q.Lv N + max R 1 ≤ sc (P.κ / 400) N →
      (C + 1) * (logScale N + 1) ≤ sc (P.κ / 1000) N →
      logScale N ^ 4 ≤ sc (1 / 100000) N → (S.card : ℝ) ≤ sc (P.κ / 100) N →
      sc xT N ≤ sc xr N / 4 →
      (∀ U ∈ S, sc xr N / 4 ≤ U ∧ U ≤ (N : ℝ) ^ (5 : ℝ) ∧
        ∀ z ∈ Icc (1 / 100 : ℝ) (261 / 1000 + xD), lngC_Tubes Q m D H t z U) →
      (∀ i, ∀ u ∈ Icc 0 t, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ sc xr N / 4) →
      sc (-(1 / 100000)) N ≤ 1 / 4 →
      ∀ x ∈ Icc xe xD, ∃ L : Finset VisitTest, (L.card : ℝ) ≤ sc (-(3 * P.κ)) N * D.k ∧
        (∀ τ ∈ L, LOk P D τ ∧ τ.B / τ.U ≤ sc (-2 * P.κ) N * sc (xT + x - xD) N ∧
          cost τ ≤ sc (3 * xT + 2 * (xf + 1 / 1000)) N) ∧
        ∀ U ∈ S, sc (xVs x) N / 4 ≤ U → ∀ i,
          lngC_Portion D H (min t (att D H (sc x N) i)) R
            (sc x N / sc (P.κ / 1000) N) U x 0 i →
          ∃ τ ∈ L, ∃ u ∈ Icc 0 (min t (att D H (sc x N) i)), Hits P D τ u i := by
  obtain ⟨C, hC, hone⟩ := lngC_target_first_one
  obtain ⟨N₀, hslab⟩ := lngC_target_first_slab
  refine ⟨C, hC, N₀, ?_⟩
  intro N hn hN D H P Q m t R S hβ hk hκ hm hm' hQ hbig hlog _hl hs hxr ht hv hsmall x hx
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hN₁
  have hD : 0 < sc x N := Real.rpow_pos_of_pos hp _
  have hD' : sc x N ≤ sc xD N := Real.rpow_le_rpow_of_exponent_le hN₁ hx.2
  let A := S.filter (fun U => sc (xVs x) N / 4 ≤ U)
  have hchoose (U : ℝ) (hu : U ∈ A) : ∃ L : Finset VisitTest,
      ((L.card : ℝ) ≤ sc (-5 * P.κ) N * D.k ∧
        ∀ τ ∈ L, LOk P D τ ∧ τ.B / τ.U ≤ sc (-2 * P.κ) N * sc (xT + x - xD) N ∧
          cost τ ≤ sc (3 * xT + 2 * (xf + 1 / 1000)) N) ∧
      ∀ i, lngC_Portion D H (min t (att D H (sc x N) i)) R
        (sc x N / sc (P.κ / 1000) N) U x 0 i →
        ∃ τ ∈ L, ∃ u ∈ Icc 0 (min t (att D H (sc x N) i)), Hits P D τ u i := by
    obtain ⟨huS, huMin⟩ := Finset.mem_filter.mp hu
    obtain ⟨hU, hU', htube⟩ := ht U huS
    obtain ⟨z, hz, hmin, _, hscale, hlen, hw⟩ := hslab N hn hN x hx U huMin
    have hUlow : sc (xVs x - 1 / 100000) N ≤ U := by
      calc
        _ = sc (xVs x) N * sc (-(1 / 100000)) N := Real.rpow_add hp _ _
        _ ≤ sc (xVs x) N * (1 / 4) :=
          mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hp.le _)
        _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using huMin
    obtain ⟨hwidth, hcost⟩ := lngC_target_first_width hN hκ hx hUlow hmin hw hlen
    obtain ⟨L, hcard, htest, hcov⟩ := hone N hN D H P Q m t z U x (sc x N) R (fun _ => 0)
      hβ hk hD hD' hκ hm hm' hQ hbig hlog hx rfl (by linarith [hz.1]) (hxr.trans hU) hU'
      hscale hlen (htube z hz) (fun _ => le_rfl) (fun i u hu he => (hv i u hu he).trans hU)
    refine ⟨L, ⟨hcard, ?_⟩, hcov⟩
    intro τ hτ
    obtain ⟨hok, htlen, htu, htb⟩ := htest τ hτ
    exact ⟨hok, by rw [htb, htu]; exact hwidth, by unfold cost; rw [htlen, htu, htb]; exact hcost⟩
  choose! L hL hcov using hchoose
  refine ⟨A.biUnion L, ?_, ?_, ?_⟩
  · have hcard : ((A.biUnion L).card : ℝ) ≤ ∑ U ∈ A, ((L U).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := A) (t := L))
    have hsA : (A.card : ℝ) ≤ sc (P.κ / 100) N :=
      (by exact_mod_cast Finset.card_filter_le S (fun U => sc (xVs x) N / 4 ≤ U) :
        (A.card : ℝ) ≤ S.card).trans hs
    have hk' : 0 ≤ D.k := (Real.rpow_nonneg hp.le _ : 0 ≤ likelihoodScale N).trans hk
    exact hcard.trans (lngC_target_pool (b := -5 * P.κ) (c := -(3 * P.κ)) hN A hsA
      (by linarith [hκ.1]) hk' _ fun U hu => (hL U hu).1)
  · intro τ hτ
    obtain ⟨U, hu, hτU⟩ := Finset.mem_biUnion.mp hτ
    exact (hL U hu).2 τ hτU
  · intro U hu huMin i hi
    have hUA : U ∈ A := Finset.mem_filter.mpr ⟨hu, huMin⟩
    obtain ⟨τ, hτ, u, hu', hhit⟩ := hcov U hUA i hi
    exact ⟨τ, Finset.mem_biUnion.mpr ⟨U, hUA, hτ⟩, u, hu', hhit⟩

end ChaosF.Proofs
