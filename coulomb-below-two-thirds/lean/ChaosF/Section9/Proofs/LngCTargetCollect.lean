module

public import ChaosF.Section9.Proofs.LngCTargetRare
public import ChaosF.Section9.Proofs.LngCTargetMass
public import ChaosF.Section9.Proofs.LngCTargetMean

/-! # Selecting the useful and exceptional lists of a fixed level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

/-- Set the flag to discard the whole list at either endpoint. -/
def lngC_Keep (N : ℕ) (drop : Prop) (z U x : ℝ) : Prop :=
  ¬ drop ∧ lngC_width N z U ≤ sc (xT+x) N

theorem lngC_target_collect {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {D' x g : ℝ} (hκ : 0 < P.κ ∧ P.κ ≤ 1/1000000000) (hβ : BetaRange D.β)
    (hk : 0 ≤ D.k) (hd : 0 < D') (hl : logScale N ^ 4 ≤ sc (1 / 100000) N)
    {S : Finset ℝ} (hs : (S.card : ℝ) ≤ sc (P.κ/100) N)
    (drop : Prop) (hdp : (g = 1 ∧ (drop → x = xe)) ∨ (g = sc xrho N ∧ x = xf))
    (z : ℝ → ℝ) (L : ℝ → Finset VisitTest)
    (hL : ∀ U ∈ S, sc xT N ≤ U ∧ z U ≤ lngC_M ∧
      min 1 U = sc (z U - lngC_M) N ∧
      lngC_slabLen N (z U) U * U = sc (xT - lngC_M) N ∧
      lngC_Catalogue P D D' (z U) U x (L U)) :
    ∃ A B : Finset VisitTest, FinalList P D D' x A ∧
      (∀ τ ∈ A, τ.B / τ.U ≤ sc (-2*P.κ) N * sc (xT+x-xD) N) ∧
      lngC_Rare P D (D.k * (sc xD N / D')) g B ∧
      ∀ U ∈ S, ∀ τ ∈ L U, τ ∈ B ∨ (¬ drop ∧ τ ∈ A) := by
  let f := fun U => lngC_Keep N drop (z U) U x
  let G := S.filter f
  let E := S.filter (fun u => ¬ f u)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hK := mul_nonneg hk (div_nonneg (Real.rpow_nonneg hn.le xD) hd.le)
  have hcard (p : ℝ → Prop) [DecidablePred p] : ((S.filter p).card : ℝ) ≤ sc (P.κ/100) N :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hs
  have hlist (U : ℝ) (hu : U ∈ S) : lngC_SpeedList P D D' (L U) := by
    obtain ⟨_,_,_,hlen,ht⟩ := hL U hu
    obtain ⟨hc,hm⟩ := lngC_target_mass hN ht hκ hβ hk hd hlen
    exact ⟨fun τ hτ => (ht.tests τ hτ).1, hc, hm⟩
  refine ⟨G.biUnion L, E.biUnion L, lngC_target_union hN hκ.1 hk hd (hcard f) L
    (fun u hu => hlist u (Finset.mem_filter.mp hu).1) ?_, ?_,
    lngC_target_rare_union hN hκ.1 hK (hcard (fun u => ¬ f u)) L
      (fun u hu => (hlist u (Finset.mem_filter.mp hu).1).card) ?_, ?_⟩
  · intro U hu τ hτ
    obtain ⟨hu,_,hw⟩ := Finset.mem_filter.mp hu
    obtain ⟨hU,_,_,_,ht⟩ := hL U hu
    exact (lngC_target_good hN ht hκ hU hw τ hτ).2
  · intro τ hτ
    obtain ⟨U,hu,hτ⟩ := Finset.mem_biUnion.mp hτ
    obtain ⟨hu,_,hw⟩ := Finset.mem_filter.mp hu
    obtain ⟨hU,_,_,_,ht⟩ := hL U hu
    obtain ⟨_,_,hu',hb⟩ := ht.tests τ hτ
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hp : 0 < sc (P.κ/400) N := Real.rpow_pos_of_pos hn _
    rw [hu', hb, max_eq_right hw, mul_div_mul_left _ _ hp.ne']
    apply (div_le_div_of_nonneg_left (Real.rpow_nonneg hn.le _)
      (Real.rpow_pos_of_pos hn _) hU).trans
    unfold sc
    rw [← Real.rpow_sub hn, ← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le h1
    unfold xT xD eta
    linarith [hκ.2]
  · intro U hu τ hτ
    obtain ⟨hu,hf⟩ := Finset.mem_filter.mp hu
    obtain ⟨hU,hz,hs',hlen,ht⟩ := hL U hu
    have hm := lngC_target_mean hN ht hκ ((Real.rpow_pos_of_pos hn _).trans_le hU)
      hz hs' hl hlen τ hτ
    refine ⟨(ht.tests τ hτ).1, ?_⟩
    rcases hdp with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
    · rw [one_mul]
      apply hm.1
      by_cases hd' : drop
      · exact Or.inr (hx hd')
      exact Or.inl (le_of_not_ge fun h => hf ⟨hd',h⟩)
    exact hm.2 hx
  intro U hu τ hτ
  by_cases hf : f U
  · exact Or.inr ⟨hf.1, Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hu,hf⟩, hτ⟩⟩
  exact Or.inl (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hu,hf⟩, hτ⟩)

end ChaosF.Proofs
