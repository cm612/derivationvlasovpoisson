module

public import ChaosF.Section9.Proofs.LngCTargetOne
public import ChaosF.Section9.Proofs.LngCPushUnion

/-! # The final test list pooled over speeds -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

lemma lngC_target_pool {N : ℕ} (hN : 2 ≤ N) (S : Finset ℝ) {a b c A : ℝ}
    (hs : (S.card : ℝ) ≤ sc a N) (hc : a + b ≤ c) (hA : 0 ≤ A)
    (F : ℝ → ℝ) (hF : ∀ u ∈ S, F u ≤ sc b N * A) :
    ∑ u ∈ S, F u ≤ sc c N * A := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ ∑ _u ∈ S, sc b N * A := Finset.sum_le_sum hF
    _ = (S.card : ℝ) * (sc b N * A) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ sc a N * (sc b N * A) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.rpow_nonneg hp.le _) hA)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hA
      unfold sc
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn hc

lemma lngC_target_good {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {D' z U x : ℝ} {L : Finset VisitTest} (hL : lngC_Catalogue P D D' z U x L)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1/1000000000) (hU : sc xT N ≤ U)
    (hg : lngC_width N z U ≤ sc (xT + x) N) (τ : VisitTest) (ht : τ ∈ L) :
    LOk P D τ ∧ τ.B ≤ P.Lv N * sc (xT+x) N ∧
      τ.B / τ.U ≤ (N:ℝ)^(-P.κ) * sc (xT+x-xD) N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  obtain ⟨hok, _, hu, hb⟩ := hL.tests τ ht
  refine ⟨hok, ?_, ?_⟩
  · rw [hb, max_eq_right hg]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith [hκ.1] : P.κ/400 ≤ P.κ/20))
      (Real.rpow_nonneg hp.le _)
  · have hk : 0 < sc (P.κ / 400) N := Real.rpow_pos_of_pos hp _
    rw [hu, hb, max_eq_right hg, mul_div_mul_left _ _ hk.ne']
    apply (div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _)
      (Real.rpow_pos_of_pos hp _) hU).trans
    unfold sc
    rw [← Real.rpow_sub hp, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold xT xD eta
    linarith [hκ.2]

/-- Per-speed bounds, including the mass paid by labels on the limiting branch. -/
structure lngC_SpeedList {N : ℕ} (P : Pm) (D : Block N) (D' : ℝ) (L : Finset VisitTest) : Prop where
  ok : ∀ τ ∈ L, LOk P D τ
  card : (L.card : ℝ) ≤ sc (-5*P.κ) N * (D.k * (sc xD N / D'))
  mass : (∑ τ ∈ L, τ.len * τ.U) ≤ sc (P.κ/50) N *
    (D.k * (sc xD N / D') * (sc xT N * (charge N / D.ε) / sc xD N))

theorem lngC_target_union {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {D' x : ℝ} (hκ : 0 < P.κ) (hk : 0 ≤ D.k) (hd : 0 < D')
    {S : Finset ℝ} (hs : (S.card : ℝ) ≤ sc (P.κ/100) N)
    (L : ℝ → Finset VisitTest) (hL : ∀ u ∈ S, lngC_SpeedList P D D' (L u))
    (hok : ∀ u ∈ S, ∀ τ ∈ L u, τ.B ≤ P.Lv N * sc (xT+x) N ∧
      τ.B / τ.U ≤ (N:ℝ)^(-P.κ) * sc (xT+x-xD) N) :
    FinalList P D D' x (S.biUnion L) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp (y : ℝ) : 0 < sc y N := Real.rpow_pos_of_pos hn _
  have hK := mul_nonneg hk (div_nonneg (hp xD).le hd.le)
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨u, hu, ht⟩ := Finset.mem_biUnion.mp hτ
    exact ⟨(hL u hu).ok τ ht, hok u hu τ ht⟩
  · have hcard : ((S.biUnion L).card : ℝ) ≤ ∑ u ∈ S, ((L u).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := L))
    exact hcard.trans (lngC_target_pool (b := -5*P.κ) (c := -(3*P.κ)) hN S hs
      (by linarith) hK _ fun u hu => (hL u hu).card)
  · have hnon (u : ℝ) (hu : u ∈ S) (τ : VisitTest) (ht : τ ∈ L u) : 0 ≤ τ.len * τ.U := by
      have hok' := (hL u hu).ok τ ht
      have hm := Real.rpow_pos_of_pos hn (-(P.m:ℝ))
      have hB := hm.trans_le (hok'.poly τ.B (by simp)).1
      have hU := hm.trans_le (hok'.poly τ.U (by simp)).1
      exact mul_nonneg ((div_pos hB hU).le.trans hok'.mesh) hU.le
    have hsum := lngC_push_union S L (fun τ => τ.len * τ.U) hnon
    have he : 0 < D.ε := hp (-D.β)
    have hq : 0 ≤ charge N := inv_nonneg.mpr hn.le
    have hn' := mul_nonneg hK (div_nonneg (mul_nonneg (hp xT).le
      (div_nonneg hq he.le)) (hp xD).le)
    exact hsum.trans (lngC_target_pool (b := P.κ/50) (c := P.κ/20) hN S hs (by linarith)
      hn' _ fun u hu => (hL u hu).mass)

end ChaosF.Proofs
