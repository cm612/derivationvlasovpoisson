module

public import ChaosF.Section9.Proofs.LngCLateMatch
public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section3.Proofs.DpHitSet
public import ChaosF.Section3.Proofs.RfQC

/-! # Sampling centres for targets with many late visits -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Set Classical

def lngA_LateMarked {N : ℕ} (P : Pm) (D : Block N) (Q : Finset Phase) (l : Fin N) : Prop :=
  ∃ c ∈ Q, ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N

private lemma lngA_late_mem_live {N : ℕ} {O : Finset (Fin N)} {F : Fin N → Prop} {l : Fin N} :
    l ∈ live O F ↔ l ∉ O ∧ F l := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma lngA_late_centre_bound {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hm : 2 ≤ P.m)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hR : Ready P D T pad Cf cf f)
    (b : ℝ) (A : Finset VisitTest) (i : Fin N) (c : Phase) (hc : ‖c‖ ≤ (N:ℝ)^P.m) :
    ((live D.O fun l => lngC_LateVisit P D b A i l ∧
      ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N).card : ℝ) ≤ P.Lc N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h1 : (1:ℝ) ∈ Icc (sc xVd N) ((N:ℝ)^P.m) :=
    ⟨dps_sc_le_one (by omega) (by norm_num [xVd, eta]), one_le_pow₀ hn⟩
  have hb := hR.sources.centre (D.γ 0 i) c
    ((hR.box i).trans (pow_le_pow_right₀ hn hm)) hc 1 h1
  refine le_trans ?_ hb
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  have hdata : l ∉ D.O ∧ lngC_LateVisit P D b A i l ∧
      ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N :=
    lngA_late_mem_live.mp hl
  obtain ⟨τ, hτ, u', u, _, _, hu, hx, hw⟩ := hdata.2.1
  have hnear : Near D (D.γ 0 i) (P.Lv N * sc (xT+xD) N) (P.Lv N * 1) l :=
    ⟨u, hu, hx, by simpa only [mul_one, Block.bar] using hw⟩
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  exact ⟨hdata.1, hnear, hdata.2.2⟩

theorem lngA_late_sample (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m)
    (hc : 0<P.C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N),
      Ready P D T pad Cf cf f → ∀ (Q : Finset Phase), (Q.card:ℝ)≤2*D.k →
      (∀ c ∈ Q, ‖c‖≤(N:ℝ)^P.m) → ∀ (b : ℝ) (A : Finset VisitTest),
      ∃ Q' ⊆ Q, (Q'.card:ℝ) ≤ sc (-(2*P.κ)) N * D.k ∧
        ∀ i, sc (1/20000) N ≤ ((live D.O fun l => l≠i ∧ lngA_LateMarked P D Q l ∧
          lngC_LateVisit P D b A i l).card:ℝ) →
          ∃ l ∉ D.O, l≠i ∧ lngA_LateMarked P D Q' l ∧ lngC_LateVisit P D b A i l := by
  obtain ⟨N₁, h₁⟩ := rf_polylog P.C (1/40000) P.mc (by norm_num)
  obtain ⟨N₂, h₂⟩ := rf_polylog 4 (1/100000) 1 (by norm_num)
  obtain ⟨N₃, h₃⟩ := lp_absorb 2 (1/20) (by norm_num)
  refine ⟨N₁+N₂+N₃, ?_⟩
  intro N hn hN T pad Cf cf f D hR Q hQ hQbox b A
  have hn₁ : 1 ≤ N := by omega
  have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let μ := sc (1/40000) N
  let K := sc (-(2*P.κ)) N
  have hμ : 0 < μ := dps_sc_pos hN _
  have hK : 0 < K := dps_sc_pos hN _
  have hlog := rf_one_le_log hN
  have hLc : P.Lc N ≤ μ := h₁ N (by omega)
  have hk : 0 < D.k := (Real.rpow_pos_of_pos hn₀ (100315*eta)).trans_le hR.k_low
  let V (i : Fin N) := live D.O fun l => l≠i ∧ lngA_LateMarked P D Q l ∧ lngC_LateVisit P D b A i l
  let W (i : Fin N) (c : Phase) := (V i).filter fun l =>
    ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N
  let F (i : Fin N) := Q.filter fun c => (W i c).Nonempty
  let I := Finset.univ.filter fun i => sc (1/20000) N ≤ ((V i).card:ℝ)
  have hF (i : Fin N) (_ : i ∈ I) : F i ⊆ Q := Finset.filter_subset _ _
  have hcount (i : Fin N) (hi : i ∈ I) : μ ≤ ((F i).card:ℝ) := by
    have hv : V i ⊆ (F i).biUnion (W i) := by
      intro l hl
      obtain ⟨c, hcQ, hclose⟩ := (lngA_late_mem_live.mp hl).2.2.1
      have hW : l ∈ W i c := Finset.mem_filter.mpr ⟨hl,hclose⟩
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcQ, ⟨l,hW⟩⟩, hW⟩
    have hs (c : Phase) (hcF : c ∈ F i) : ((W i c).card : ℝ) ≤ P.Lc N := by
      apply le_trans _ (lngA_late_centre_bound hN P hm D hR b A i c (hQbox c (hF i hi hcF)))
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro l hl
      obtain ⟨hv', hclose⟩ := Finset.mem_filter.mp hl
      have hv'' := lngA_late_mem_live.mp hv'
      exact lngA_late_mem_live.mpr ⟨hv''.1, hv''.2.2.2, hclose⟩
    have hmul : μ * μ ≤ ((F i).card:ℝ) * μ := by
      calc
        _ = sc (1/20000) N := by
          change sc (1/40000) N * sc (1/40000) N = _
          rw [lngC_part_mul hN, show (1/40000 : ℝ) + 1/40000 = 1/20000 by norm_num]
        _ ≤ ((V i).card:ℝ) := (Finset.mem_filter.mp hi).2
        _ ≤ ∑ c ∈ F i, ((W i c).card:ℝ) := by
          exact_mod_cast (Finset.card_le_card hv).trans Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ F i, μ := Finset.sum_le_sum (fun c hcF => (hs c hcF).trans hLc)
        _ = _ := by simp
    exact le_of_mul_le_mul_right hmul hμ
  obtain ⟨Q', hQ', hhits, hcard⟩ := dp_hs1 Q I F μ hμ hF hcount
  have hlogI : Real.log (I.card:ℝ) ≤ logScale N := by
    by_cases hI : I.card = 0
    · simp only [hI, Nat.cast_zero, Real.log_zero]
      linarith
    have hcardPos : (0:ℝ) < I.card := by exact_mod_cast Nat.pos_of_ne_zero hI
    have hcardN : (I.card:ℝ) ≤ N := by
      exact_mod_cast (show I.card ≤ N by simpa using Finset.card_le_univ I)
    exact Real.log_le_log hcardPos (hcardN.trans (by linarith))
  have hterm : 4 * logScale N ≤ μ * K := by
    have hh := h₂ N (by omega)
    rw [pow_one] at hh
    refine hh.trans ?_
    change sc (1/100000) N ≤ sc (1/40000) N * sc (-(2*P.κ)) N
    rw [lngC_part_mul hN]
    exact dps_sc_mono hn₁ (by linarith [hκ.2])
  have hlast : 2 ≤ K * D.k := by
    have hh : 2 ≤ sc (1/20) N := h₃ N (by omega)
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hR.k_low hK.le))
    change sc (1/20) N ≤ sc (-(2*P.κ)) N * sc (100315 * eta) N
    rw [lngC_part_mul hN]
    exact dps_sc_mono hn₁ (by norm_num [eta]; linarith [hκ.2])
  have hlog₀ : 0 ≤ logScale N := zero_le_one.trans hlog
  have hfirst : ((Q.card:ℝ) / μ) * Real.log (I.card:ℝ) ≤ (K * D.k) / 2 := by
    refine (mul_le_mul_of_nonneg_left hlogI (div_nonneg (Nat.cast_nonneg _) hμ.le)).trans ?_
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hμ).mpr
    have hA := mul_le_mul_of_nonneg_right hQ hlog₀
    have hB := mul_le_mul_of_nonneg_left hterm hk.le
    linarith only [hA, hB]
  refine ⟨Q', hQ', hcard.trans (by linarith only [hfirst, hlast]), ?_⟩
  intro i hi
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨c, hc'⟩ := hhits i hiI
  obtain ⟨hf', hq'⟩ := Finset.mem_inter.mp hc'
  obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hf').2
  obtain ⟨hv, hclose⟩ := Finset.mem_filter.mp hl
  have hd := lngA_late_mem_live.mp hv
  exact ⟨l, hd.1, hd.2.1, ⟨c, hq', hclose⟩, hd.2.2.2⟩

end ChaosF.Proofs
