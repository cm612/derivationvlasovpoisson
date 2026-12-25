module

public import ChaosF.Section9.Proofs.LngCLateBin
public import ChaosF.Section9.Proofs.LngCLateLists
public import ChaosF.Section9.Proofs.LngCPushLevels
public import ChaosF.Section9.Proofs.LngCTargetBins

/-! # One exceptional set for the late-visit tests at all levels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest eH sc live)
open S9 Set Classical

theorem lngA_late_bins (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m)
    (hc : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N →
      ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N), Ready P D T pad Cf cf f →
      ∀ H t W J Q, lngC_LateClass P D H t ξ W J Q →
      ∀ D' ∈ Icc (sc (eH-1/1000) N) (sc xD N), ∀ L : ℝ → Finset VisitTest,
      (∀ x, IsLvl N x → FinalList P D D' x (L x)) →
      ∃ E : Finset (Fin N), (E.card:ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧
        ∀ i, i∉D.O → i∉E → ∀ y, IsLvl N y → ∀ τ ∈ L y, ∀ v, Hits P D τ v i →
          ∃ b ≤ y, ∃ A : Finset VisitTest, lngC_LateFew P D H t b A i ∧ ∃ σ ∈ A, Hits P D σ v i := by
  obtain ⟨B, hB, hcover⟩ := lngC_target_bins P.κ hκ.1
  let θ' := θ / ((B.card:ℝ)+1)
  have hθ' : 0 < θ' := by unfold θ'; positivity
  obtain ⟨ξ, hξ, N₁, h₁⟩ := lngC_late_bin P hκ hm hc θ' hθ'
  obtain ⟨C, _, hlevels⟩ := lngC_push_levels
  obtain ⟨N₂, h₂⟩ := rf_polylog C P.κ 1 hκ.1
  obtain ⟨N₃, h₃⟩ := lp_absorb P.CR eta (by norm_num [eta])
  refine ⟨ξ, hξ, N₁+N₂+N₃, ?_⟩
  intro N hn hN T pad Cf cf f D hR H t W J Q hclass D' hD L hL
  obtain ⟨S, hS, hs⟩ := hlevels N hN
  have hSc : (S.card:ℝ) ≤ sc P.κ N := hs.trans (by
    simpa only [pow_one, sc] using h₂ N (by omega))
  have hk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hR.k_low
  have hk' : D.k ≤ sc (100316*eta) N := hR.k_up.trans
    (lngC_part_absorb hN (h₃ N (by omega)) (show eta+100315*eta ≤ 100316*eta by ring_nf; exact le_rfl))
  have hpos : 0 < D' := (dps_sc_pos hN _).trans_le hD.1
  let R := sc xD N / D'
  have hRatio : R ∈ Icc 1 (sc (12/1000) N) := by
    refine ⟨(one_le_div hpos).mpr hD.2, ?_⟩
    change sc xD N / D' ≤ _
    refine (div_le_div_of_nonneg_left (dps_sc_pos hN _).le (dps_sc_pos hN _) hD.1).trans ?_
    rw [lngC_part_div hN]
    exact dps_sc_mono (by omega) (by norm_num [xD, eH, eta])
  have hK : 0 ≤ D.k * R := mul_nonneg hk (zero_le_one.trans hRatio.1)
  have hbins (b : ℝ) (hb : b ∈ B) :=
    lngC_late_lists hN P hκ hm D hR.physical.beta hk hk' S hSc hS D' hpos L hL b (hB b hb)
  choose! A ha hh hcard hmean using hbins
  let E (b : ℝ) := live D.O fun i => ¬lngC_LateFew P D H t b (A b) i
  have hE (b : ℝ) (hb : b ∈ B) : ((E b).card:ℝ) ≤ θ' * (D.k * R) :=
    h₁ N (by omega) hN D hR R hRatio b (hB b hb) (A b) (ha b hb) (hcard b hb) (hmean b hb)
      H t W J Q hclass
  refine ⟨B.biUnion E, ?_, ?_⟩
  · have hθeq : θ' * ((B.card:ℝ)+1) = θ := by
      unfold θ'
      rw [div_mul_cancel₀ _ (by positivity)]
    calc
      _ ≤ ∑ b ∈ B, ((E b).card:ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := B) (t := E))
      _ ≤ ∑ _b ∈ B, θ' * (D.k * R) := Finset.sum_le_sum hE
      _ = ((B.card:ℝ)*θ') * (D.k * R) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hθeq,hθ'.le]) hK
  · intro i hi hnot y hy τ hτ v hv
    obtain ⟨b, hb, hb₀, hb₁⟩ := hcover y hy.1
    have hfew : lngC_LateFew P D H t b (A b) i := by
      by_contra hbad
      exact hnot (Finset.mem_biUnion.mpr ⟨b,hb,lngC_part_live.mpr ⟨hi,hbad⟩⟩)
    exact ⟨b, hb₀, A b, hfew, hh b hb y hy hb₀ hb₁ τ hτ v i hv⟩

end ChaosF.Proofs
