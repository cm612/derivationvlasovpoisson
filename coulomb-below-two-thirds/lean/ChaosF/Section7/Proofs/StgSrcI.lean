module

public import ChaosF.Section7.Proofs.StgSrcI2

/-! # Source clause, part I: the deterministic cover by classes (prefix `sts_`)

`sts_cover` (V2): for one configuration `Z`, one shell `z'` and `S ⊆ S₀`, the weighted sum of the source pairs is at
most `2 (q/z')` times the number of fine pairs with a source; each such pair has a witness pair `(kk, ll)` (a near
pair of `S₀` with the source properties) and a class `ce` (`StsCls N`, `sts_I2.sts_class`) satisfying the
hypotheses of `sts_four_class` and `sts_block`.
Hypotheses added to the first version (needed by `mkt_K_choice`, `mkt_small`): `200 ≤ N` and the smallness
`scTau N ≤ pad/2`, `Cf τ ≤ 1/4`, `Cf τ² ≤ 1/2` (conclusions of `mkt_small` for large `N`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical Finset

/-- **V2, cover** (`sts_cover`): one configuration `Z`, one shell `z'`, `S ⊆ S₀`. The weighted sum of the
source pairs is at most `2 (q/z')` times the number of fine pairs at `z'` with a source; each such pair has a
witness pair `(kk, ll)` and a class `ce` satisfying the hypotheses of `sts_four_class` and `sts_block`. -/
theorem sts_cover {N : ℕ} (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ Λ Λ₀ : ℝ) (S₀ S : Finset (Fin N)) (z z' : ℝ)
    (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ₀)
    (hpr : L.I.Prices F.E back Λ₀ S₀ Z) (hh1 : L.I.h ≤ 1) (hh0 : scH N ≤ L.I.h)
    (hΛ : 0 ≤ Λ) (hsmall : 8 * Λ * logScale N * Real.sqrt (L.I.h / likelihoodScale N) ≤ 1)
    (hN : 200 ≤ N) (hsc : scTau N ≤ pad / 2 ∧ Cf * scTau N ≤ 1 / 4 ∧ Cf * scTau N ^ 2 ≤ 1 / 2)
    (hκ : 0 ≤ κ) (hSS : S ⊆ S₀) (hz : 0 < z) (hzz : z ≤ z') (hz'z : z' ≤ 2 * z) :
    ∃ (Pairs : Finset (Fin N × Fin N)) (kk ll : Fin N × Fin N → Fin N) (ce : Fin N × Fin N → StsCls N),
      (∀ p, p ∈ Pairs ↔ (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
          Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') p.1 p.2 ∧ sts_src F L back Z Λ S₀ S p.1 p.2)) ∧
      ((∑ i ∈ S, ∑ j ∈ (S.erase i).filter (sts_src F L back Z Λ S₀ S i),
          Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) ≤ 2 * (charge N / z') * (Pairs.card : ℝ)) ∧
      (∀ p ∈ Pairs, Ne F L back Z S₀ (kk p) (ll p) ∧ kk p ≠ p.1 ∧ kk p ≠ p.2 ∧ ll p ≠ p.1 ∧ ll p ≠ p.2 ∧
          kk p ≠ ll p ∧ sts_ok F N L.I.h Λ (ce p) ∧
          sts_Y F N L.I.h Λ (ce p) ≤ 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) ∧
          (∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 (kk p) t).1‖ ≤ sts_Y F N L.I.h Λ (ce p)) ∧
          sts_Q4 F N (L.I.from' back) (sts_s F L) (sts_s F L + L.I.h) (sts_r F N (ce p)) (sts_U F N L.I.h (ce p))
            (sts_Y F N L.I.h Λ (ce p)) (fun k => Z (![p.1, p.2, kk p, ll p] k))) := by
  have hz0 : 0 < z' := lt_of_lt_of_le hz hzz
  have hq0 : 0 ≤ charge N := by rw [stg_charge_eq]; positivity
  have hτ0 : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hκ' : 0 ≤ κ := hκ
  have hc0 : 0 ≤ 2 * (charge N / z') := mul_nonneg (by norm_num) (div_nonneg hq0 hz0.le)
  -- monotonicity of `Fine` in the shell and the bound of the weight
  have hmono : ∀ i j, Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j →
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j := by
    intro i j h
    unfold Fine at h ⊢
    obtain ⟨h1, h2, t, ht, h3⟩ := h
    exact ⟨h1, h2, t, ht, h3.trans (mul_le_mul_of_nonneg_left hzz hκ')⟩
  have hUw : ∀ i j, Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j ≤
      (if Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j then 2 * (charge N / z') else 0) := by
    intro i j
    unfold Uw
    by_cases hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
    · rw [if_pos hf, if_pos (hmono i j hf)]
      have h1 : charge N / z ≤ 2 * charge N / z' := by
        rw [div_le_div_iff₀ hz hz0]
        nlinarith [mul_le_mul_of_nonneg_left hz'z hq0]
      calc charge N / z ≤ 2 * charge N / z' := h1
        _ = 2 * (charge N / z') := by ring
    · rw [if_neg hf]
      split_ifs
      · exact hc0
      · exact le_rfl
  -- witnesses of the source predicate
  have hwit : ∀ p : Fin N × Fin N, ∃ kl : Fin N × Fin N, sts_src F L back Z Λ S₀ S p.1 p.2 →
      (kl.1 ∈ S ∧ kl.1 ≠ p.1 ∧ kl.1 ≠ p.2 ∧ kl.2 ≠ p.1 ∧ kl.2 ≠ p.2 ∧ Ne F L back Z S₀ kl.1 kl.2 ∧
        scRf N ≤ Λ * scTau N * L.I.pb F.E back (Z kl.1) (Z kl.2) ∧
        ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 kl.1 t).1‖ ≤
          Λ * scTau N * L.I.pb F.E back (Z kl.1) (Z kl.2)) := by
    intro p
    by_cases hs : sts_src F L back Z Λ S₀ S p.1 p.2
    · obtain ⟨k, hk, hki, hkj, l, hli, hlj, hne, hR, t, ht, hv⟩ := hs
      exact ⟨(k, l), fun _ => ⟨hk, hki, hkj, hli, hlj, hne, hR, t, ht, hv⟩⟩
    · exact ⟨(p.1, p.2), fun h => absurd h hs⟩
  choose kl hkl using hwit
  -- the classes of the near pairs
  have hcls : ∀ q : Fin N × Fin N, ∃ e : StsCls N, Ne F L back Z S₀ q.1 q.2 →
      (Λ * scTau N * L.I.pb F.E back (Z q.1) (Z q.2) ≤ sts_Y F N L.I.h Λ e ∧
      sts_Y F N L.I.h Λ e ≤ 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) ∧
      sts_r F N e ≤ L.I.h * sts_U F N L.I.h e ∧
      ∃ t ∈ Icc (sts_s F L) (sts_s F L + L.I.h),
        ‖(F.E.φ t (L.I.from' back) (Z q.1)).1 - (F.E.φ t (L.I.from' back) (Z q.2)).1‖ ≤ sts_r F N e ∧
        ‖(F.E.φ t (L.I.from' back) (Z q.1)).2 - (F.E.φ t (L.I.from' back) (Z q.2)).2‖ ≤ sts_U F N L.I.h e) := by
    intro q
    by_cases hne : Ne F L back Z S₀ q.1 q.2
    · obtain ⟨e, he⟩ := sts_class P Bs T pad Cf cf F L back Z Λ Λ₀ S₀ q.1 q.2 hS hL hN hpr hh0 hh1 hΛ hsc hne
      exact ⟨e, fun _ => he⟩
    · exact ⟨(0, 0), fun h => absurd h hne⟩
  choose ce hce using hcls
  -- the pairs and the bound of the sum
  have hsum_le : (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (sts_src F L back Z Λ S₀ S i),
      Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) ≤
      ∑ i ∈ S, ∑ j ∈ S, (if (i ≠ j ∧ Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j ∧
          sts_src F L back Z Λ S₀ S i j) then 2 * (charge N / z') else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    refine le_trans (Finset.sum_le_sum (fun j hj => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) (fun j _ _ => ?_))
    · refine le_trans (hUw i j) ?_
      by_cases hf' : Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j
      · have hsrc := (Finset.mem_filter.1 hj).2
        have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.1 hj).1
        rw [if_pos hf', if_pos ⟨hji.symm, hf', hsrc⟩]
      · rw [if_neg hf']
        split_ifs
        · exact hc0
        · exact le_rfl
    · split_ifs
      · exact hc0
      · exact le_rfl
  refine ⟨(S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') p.1 p.2 ∧ sts_src F L back Z Λ S₀ S p.1 p.2),
    fun p => (kl p).1, fun p => (kl p).2, fun p => ce (kl p), ?_, ?_, ?_⟩
  · intro p
    rw [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, h4, h5⟩
  · refine le_trans hsum_le (le_of_eq ?_)
    have hcard : (2 * (charge N / z')) * ((((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') p.1 p.2 ∧
        sts_src F L back Z Λ S₀ S p.1 p.2)).card : ℝ)) =
        ∑ p ∈ S ×ˢ S, (if (p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') p.1 p.2 ∧
          sts_src F L back Z Λ S₀ S p.1 p.2) then 2 * (charge N / z') else 0) := by
      rw [mul_comm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcard, Finset.sum_product]
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hpS1, hpS2⟩, hp12, hfine, hsrc⟩ := hp
    obtain ⟨hk1S, hkp1, hkp2, hlp1, hlp2, hne, hR, hvis⟩ := hkl p hsrc
    obtain ⟨hA, hB, hC, hT⟩ := hce (kl p) hne
    have hSp1 : p.1 ∈ S₀ := hSS hpS1
    have hSp2 : p.2 ∈ S₀ := hSS hpS2
    have hτ' : 0 ≤ scTau N := hτ0
    have hYτ : 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) ≤ scTau N := by
      calc 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N)
          = (8 * Λ * logScale N * Real.sqrt (L.I.h / likelihoodScale N)) * scTau N := by ring
        _ ≤ 1 * scTau N := mul_le_mul_of_nonneg_right hsmall hτ0
        _ = scTau N := one_mul _
    refine ⟨hne, hkp1, hkp2, hlp1, hlp2, hne.2.2.1, ⟨hR.trans hA, hB.trans hYτ, hC⟩, ?_, ?_, ?_⟩
    · exact hB
    · obtain ⟨t, ht, hv⟩ := hvis
      exact ⟨t, ht, hv.trans hA⟩
    · refine ⟨fun k => ?_, hT, ?_⟩
      · fin_cases k
        · exact hpr.speed _ hSp1
        · exact hpr.speed _ hSp2
        · exact hpr.speed _ (hSS hk1S)
        · exact hpr.speed _ hne.2.1
      · obtain ⟨t, ht, hv⟩ := hvis
        exact ⟨t, ht, hv.trans hA⟩


end ChaosF.Proofs
