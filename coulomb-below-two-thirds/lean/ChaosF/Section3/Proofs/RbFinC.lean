module

public import ChaosF.Section3.Proofs.RbFinA
public import ChaosF.Section3.Proofs.RbFinB

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

theorem rch_second {T pad : ℝ} {f : ℝ → Phase → ℝ} (N : ℕ) (hN : 2 ≤ N) (D : Block N)
    (hD : D.Physical T pad f) (H : Entries N) (hH : H.IsHistory D) (t : ℝ) (ht : t ∈ Icc 0 D.tf)
    (C₁ : ℝ) (m₁ : ℕ) (hC₁ : 0 ≤ C₁) (hk : 0 ≤ D.k)
    (hc1 : ∀ g : ℝ, IsLevel N g → ((H.reach D t g).card : ℝ) ≤
      C₁ * logScale N ^ m₁ * D.k * sc (max (2 * cStar - g) 0 * eP) N)
    (Q : ℝ)
    (hmed : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j ≤ Q)
    (hsec : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary), H.A D t j ≤ Q)
    (hsmall : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ H.Amax D t j < sc ed0 N),
      H.A D t j ≤ Q) :
    H.Y D t ≤ 3 * Q + 2 * (EStar * eP / Real.log 2 + 2) * C₁ * logScale N ^ (m₁ + 1) * D.k *
      sc (eD EStar) N := by
  have hP := rch_eP_pos
  have hL1 : 1 ≤ logScale N := rch_logScale_one_le N hN
  have hL0 : 0 ≤ logScale N := by linarith
  have hd0 : 0 < sc ed0 N := rch_sc_pos N hN _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcE : 0 ≤ EStar * eP / Real.log 2 :=
    div_nonneg (mul_nonneg (by unfold EStar; norm_num) hP.le) hlog.le
  have hEq : sc (eD EStar) N = sc ed0 N * sc (EStar * eP) N := by
    unfold eD; rw [rch_sc_mul N hN]
  -- decomposition of `Y`
  have hdecomp : H.Y D t = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j +
      ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary), H.A D t j +
      ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ H.Amax D t j < sc ed0 N), H.A D t j +
      ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ sc ed0 N ≤ H.Amax D t j), H.A D t j := by
    rw [rch_y1 D hD hN H hH t ht]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases le_or_gt (sc ed0 N) (H.Amax D t j) with hA | hA
    · cases hk' : D.kind j <;> simp [hk', hA, not_lt.2 hA]
    · cases hk' : D.kind j <;> simp [hk', hA, not_le.2 hA]
  -- classes of the large primary labels
  have hcls : ∀ j : Fin N, ∃ l : ℕ, (D.kind j = .primary ∧ sc ed0 N ≤ H.Amax D t j) →
      ((2 : ℝ) ^ l * sc ed0 N ≤ H.Amax D t j ∧ H.Amax D t j ≤ (2 : ℝ) ^ (l + 1) * sc ed0 N ∧
        (l : ℝ) ≤ EStar * eP / Real.log 2 * logScale N) := by
    intro j
    by_cases h : D.kind j = .primary ∧ sc ed0 N ≤ H.Amax D t j
    · have hk2 : D.kind j ≠ .secondary := by rw [h.1]; decide
      have hy2 := rch_y2 D hD hN H hH j t ht hk2
      obtain ⟨l, _, _, _, h1, h2, h3⟩ := rch_y3 hN (H.Amax D t j) h.2 hy2
      exact ⟨l, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose lj hlj using hcls
  -- levels indexed by `l`
  have hlev : ∀ l : ℕ, ∃ g : ℝ, (2 : ℝ) ^ l ≤ sc (EStar * eP) N →
      (IsLevel N g ∧ sc (g * eP) N = (2 : ℝ) ^ l ∧ 0 ≤ g ∧ g ≤ EStar) := by
    intro l
    by_cases h : (2 : ℝ) ^ l ≤ sc (EStar * eP) N
    · obtain ⟨g, h1, h2, h3, h4⟩ := rch_lev N hN l h
      exact ⟨g, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hlev
  obtain ⟨P3, hP3⟩ : ∃ S : Finset (Fin N), S =
      Finset.univ.filter (fun j => D.kind j = .primary ∧ sc ed0 N ≤ H.Amax D t j) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈EStar * eP / Real.log 2 * logScale N⌉₊ := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ S : Finset ℕ, S = (Finset.range (M + 1)).filter
      (fun l => (2 : ℝ) ^ l ≤ sc (EStar * eP) N) := ⟨_, rfl⟩
  have hmaps : ∀ j ∈ P3, lj j ∈ T' := by
    intro j hj
    rw [hP3, Finset.mem_filter] at hj
    obtain ⟨h1, h2, h3⟩ := hlj j hj.2
    have hAE := rch_y2 D hD hN H hH j t ht (by rw [hj.2.1]; decide)
    have hle : (2 : ℝ) ^ lj j ≤ sc (EStar * eP) N := by
      have hh := h1.trans (hAE.trans_eq hEq)
      refine le_of_mul_le_mul_right ?_ hd0
      rw [mul_comm (sc (EStar * eP) N)]
      exact hh
    have hlM : lj j ≤ M := by
      have hc := Nat.le_ceil (EStar * eP / Real.log 2 * logScale N)
      rw [hM]
      exact_mod_cast h3.trans hc
    rw [hT', Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hlM, hle⟩
  -- the bound on the fibres
  have hfib : ∀ l ∈ T', ∑ j ∈ P3.filter (fun j => lj j = l), (2 : ℝ) ^ (lj j + 1) * sc ed0 N ≤
      2 * C₁ * logScale N ^ m₁ * D.k * sc (eD EStar) N := by
    intro l hl
    rw [hT', Finset.mem_filter] at hl
    obtain ⟨hgl, hgs, hg0, hgE⟩ := hg l hl.2
    have hsub : P3.filter (fun j => lj j = l) ⊆ H.reach D t (g l) := by
      intro j hj
      obtain ⟨hjP3, hjl⟩ := Finset.mem_filter.1 hj
      rw [hP3, Finset.mem_filter] at hjP3
      have hh := (hlj j hjP3.2).1
      rw [hjl] at hh
      have hEqg : sc (eD (g l)) N = sc ed0 N * (2 : ℝ) ^ l := by
        unfold eD; rw [← hgs, rch_sc_mul N hN]
      simp only [Entries.reach, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [hjP3.2.1]; decide, ?_⟩
      rw [hEqg, mul_comm]
      exact hh
    have hcard : ((P3.filter (fun j => lj j = l)).card : ℝ) ≤
        C₁ * logScale N ^ m₁ * D.k * sc (max (2 * cStar - g l) 0 * eP) N :=
      (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hc1 (g l) hgl)
    have hsum : ∑ j ∈ P3.filter (fun j => lj j = l), (2 : ℝ) ^ (lj j + 1) * sc ed0 N =
        ((P3.filter (fun j => lj j = l)).card : ℝ) * ((2 : ℝ) ^ (l + 1) * sc ed0 N) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const,
        nsmul_eq_mul]
    have hkey : (2 : ℝ) ^ l * sc ed0 N * sc (max (2 * cStar - g l) 0 * eP) N ≤ sc (eD EStar) N := by
      have hk1 : (2 : ℝ) ^ l * sc ed0 N * sc (max (2 * cStar - g l) 0 * eP) N =
          sc (g l * eP + ed0 + max (2 * cStar - g l) 0 * eP) N := by
        rw [← hgs, rch_sc_mul N hN, rch_sc_mul N hN]
      have hc2 : 2 * cStar ≤ EStar := by unfold cStar EStar; norm_num
      have hx : g l + max (2 * cStar - g l) 0 ≤ EStar := by
        rcases le_total (2 * cStar - g l) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have hexp : g l * eP + ed0 + max (2 * cStar - g l) 0 * eP ≤ eD EStar := by
        unfold eD
        have e1 := mul_le_mul_of_nonneg_right hx hP.le
        have e2 : (g l + max (2 * cStar - g l) 0) * eP = g l * eP + max (2 * cStar - g l) 0 * eP := by
          ring
        linarith
      rw [hk1]
      exact rch_sc_mono N (by omega) hexp
    have hF0 : 0 ≤ (2 : ℝ) ^ (l + 1) * sc ed0 N := mul_nonneg (by positivity) hd0.le
    have hW0 : 0 ≤ 2 * C₁ * logScale N ^ m₁ * D.k := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₁)
      (pow_nonneg hL0 _)) hk
    rw [hsum]
    calc ((P3.filter (fun j => lj j = l)).card : ℝ) * ((2 : ℝ) ^ (l + 1) * sc ed0 N)
        ≤ (C₁ * logScale N ^ m₁ * D.k * sc (max (2 * cStar - g l) 0 * eP) N) *
            ((2 : ℝ) ^ (l + 1) * sc ed0 N) := mul_le_mul_of_nonneg_right hcard hF0
      _ = (2 * C₁ * logScale N ^ m₁ * D.k) * ((2 : ℝ) ^ l * sc ed0 N *
            sc (max (2 * cStar - g l) 0 * eP) N) := by ring
      _ ≤ (2 * C₁ * logScale N ^ m₁ * D.k) * sc (eD EStar) N :=
          mul_le_mul_of_nonneg_left hkey hW0
  -- counting the levels
  have hcardT : (T'.card : ℝ) ≤ (EStar * eP / Real.log 2 + 2) * logScale N := by
    have h1 : T'.card ≤ M + 1 := by
      rw [hT']
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (M : ℝ) < EStar * eP / Real.log 2 * logScale N + 1 := by
      rw [hM]
      exact Nat.ceil_lt_add_one (mul_nonneg hcE hL0)
    have h3 : (T'.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
    have h4 : (EStar * eP / Real.log 2 + 2) * logScale N =
        EStar * eP / Real.log 2 * logScale N + 2 * logScale N := by ring
    linarith
  have hT3 : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ sc ed0 N ≤ H.Amax D t j),
      H.A D t j ≤ 2 * (EStar * eP / Real.log 2 + 2) * C₁ * logScale N ^ (m₁ + 1) * D.k *
        sc (eD EStar) N := by
    rw [← hP3]
    have hstep1 : ∑ j ∈ P3, H.A D t j ≤ ∑ j ∈ P3, (2 : ℝ) ^ (lj j + 1) * sc ed0 N := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hP3, Finset.mem_filter] at hj
      exact (rh_A_le_Amax D H t j).trans (hlj j hj.2).2.1
    have hW0 : 0 ≤ 2 * C₁ * logScale N ^ m₁ * D.k * sc (eD EStar) N :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₁) (pow_nonneg hL0 _)) hk)
        (rch_sc_pos N hN _).le
    calc ∑ j ∈ P3, H.A D t j ≤ ∑ j ∈ P3, (2 : ℝ) ^ (lj j + 1) * sc ed0 N := hstep1
      _ = ∑ l ∈ T', ∑ j ∈ P3.filter (fun j => lj j = l), (2 : ℝ) ^ (lj j + 1) * sc ed0 N :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ l ∈ T', 2 * C₁ * logScale N ^ m₁ * D.k * sc (eD EStar) N :=
          Finset.sum_le_sum hfib
      _ = (T'.card : ℝ) * (2 * C₁ * logScale N ^ m₁ * D.k * sc (eD EStar) N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((EStar * eP / Real.log 2 + 2) * logScale N) *
            (2 * C₁ * logScale N ^ m₁ * D.k * sc (eD EStar) N) :=
          mul_le_mul_of_nonneg_right hcardT hW0
      _ = 2 * (EStar * eP / Real.log 2 + 2) * C₁ * logScale N ^ (m₁ + 1) * D.k *
            sc (eD EStar) N := by ring
  rw [hdecomp]
  linarith [hmed, hsec, hsmall, hT3]

end ChaosF.Proofs
