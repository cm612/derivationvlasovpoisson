module

public import ChaosF.Section3.Proofs.RbFinB
public import ChaosF.Section3.Proofs.RbFinC
public import ChaosF.Section3.Proofs.RbFinA
public import ChaosF.Section3.Proofs.RbNum
public import ChaosF.Section3.Proofs.RbFasterA
public import ChaosF.Section3.Proofs.RbInit

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

lemma rch_delta_pos' : (0 : ℝ) < rch_delta := by unfold rch_delta; norm_num

lemma rch_K_ok : ∀ x ∈ ({1 / 10000} : Finset ℝ), 0 < x ∧ x ≤ 1 := by
  intro x hx
  rw [Finset.mem_singleton] at hx
  rw [hx]
  norm_num

lemma rch_thresh (A : ℝ) (hA : 0 ≤ A) : ∃ N5 : ℕ, ∀ N : ℕ, N5 ≤ N → A ≤ (N : ℝ) ^ (rch_delta / 4) := by
  have hη : (0 : ℝ) < rch_delta / 4 := by unfold rch_delta; norm_num
  obtain ⟨N5, hN5⟩ := exists_nat_gt (A ^ (1 / (rch_delta / 4)))
  refine ⟨N5, fun N hN => ?_⟩
  have h1 : A ^ (1 / (rch_delta / 4)) ≤ (N : ℝ) := le_trans hN5.le (Nat.cast_le.2 hN)
  calc A = (A ^ (1 / (rch_delta / 4))) ^ (rch_delta / 4) := by
        rw [← Real.rpow_mul hA, one_div_mul_cancel hη.ne', Real.rpow_one]
    _ ≤ (N : ℝ) ^ (rch_delta / 4) := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h1 hη.le

theorem reach_bound_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (hV : rch_VelStmt ζ hζ T pad Cf cf m₀ m₁)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m' N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 ∅ →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        (∀ g, IsLevel N g → ((H.reach D t g).card : ℝ) ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N) ∧
        H.Y D t ≤ C * logScale N ^ m' * D.k * sc (eD EStar) N ∧ H.Y D t ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N) := by
  by_cases hpadpos : 0 < pad
  · obtain ⟨m, hm⟩ := rch_c1 ζ hζ T pad Cf cf m₀ m₁ hpadpos hM hV hW
    refine ⟨m, fun K CR hK hCR => ?_⟩
    obtain ⟨Ks, Λ₀, hKs, hΛ, hS⟩ := hm K CR hK hCR
    obtain ⟨Ca, hCa, ma, Na, hMC⟩ := rch_mixed_cls ζ hζ T pad Cf cf m₀ m₁ hM K CR hK hCR
    obtain ⟨C4, hC4, m4, N4, hY4⟩ := rch_y4 ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
    refine ⟨Ks, rch_delta, Λ₀, hKs, rch_delta_pos', hΛ, {1 / 10000}, rch_K_ok, ?_⟩
    intro Cs γ hCs _
    obtain ⟨C₁, hC₁, m₁', N₁, hc1⟩ := hS Cs hCs
    obtain ⟨Mq, hMq⟩ : ∃ q : ℕ, q = max ma m4 := ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ : ∃ q : ℕ, q = max Mq (m₁' + 1) := ⟨_, rfl⟩
    have hmq1 : ma ≤ Mq := by rw [hMq]; exact le_max_left _ _
    have hmq2 : m4 ≤ Mq := by rw [hMq]; exact le_max_right _ _
    have hm'1 : Mq ≤ m' := by rw [hm']; exact le_max_left _ _
    have hm'2 : m₁' + 1 ≤ m' := by rw [hm']; exact le_max_right _ _
    obtain ⟨Cl, hCl0, hCl⟩ := rf_log_pow m' (rch_delta / 4) (by unfold rch_delta; norm_num)
      (by unfold rch_delta; norm_num)
    have hcE : 0 ≤ EStar * eP / Real.log 2 :=
      div_nonneg (mul_nonneg (by unfold EStar; norm_num) rch_eP_pos.le) (Real.log_pos one_lt_two).le
    obtain ⟨Cout, hCout⟩ : ∃ c : ℝ, c = 3 * (Ca + C4) + 2 * (EStar * eP / Real.log 2 + 2) * C₁ + C₁ :=
      ⟨_, rfl⟩
    have hT0 : 0 ≤ 2 * (EStar * eP / Real.log 2 + 2) * C₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC₁.le
    have hCout0 : 0 ≤ Cout := by rw [hCout]; linarith
    have hCoutpos : 0 < Cout := by rw [hCout]; linarith
    obtain ⟨N5, hN5⟩ := rch_thresh (Cout * Cl) (mul_nonneg hCout0 hCl0)
    refine ⟨Cout, rch_delta / 2, hCoutpos, by unfold rch_delta; norm_num, m',
      max (max N₁ Na) (max N4 N5), ?_⟩
    intro f N hN0 hN2 D hζD hR hST H hHist n t hP
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
    have hNa : Na ≤ N := le_trans (le_trans (le_max_right N₁ Na) (le_max_left _ _)) hN0
    have hN4 : N4 ≤ N := le_trans (le_trans (le_max_left N4 N5) (le_max_right _ _)) hN0
    have hN5' : N5 ≤ N := le_trans (le_trans (le_max_right N4 N5) (le_max_right _ _)) hN0
    have hNpos : (0 : ℝ) < N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hc := hc1 f N hN1 hN2 D hζD hR H hHist n t hP hST.forest₁
      (hST.lists (1 / 10000) (Finset.mem_singleton_self _))
    obtain ⟨hmedN, hsecN⟩ := hMC f N hNa hN2 D hζD hR H hHist n t hP
    have hsmallN := hY4 f N hN4 hN2 D hζD hR H hHist n t hP
    have hD := hR.physical
    have hk0 : 0 ≤ D.k := by
      have hk := hR.k_low
      have hl : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
      linarith
    have hL1 : 1 ≤ logScale N := rch_logScale_one_le N hN2
    have hL0 : 0 ≤ logScale N := by linarith
    have hX0 : 0 ≤ sc (ed0 + 2 * cStar * eP) N := (rch_sc_pos N hN2 _).le
    have hE0 : 0 ≤ sc (eD EStar) N := (rch_sc_pos N hN2 _).le
    have hc2 : 2 * cStar ≤ EStar := by unfold cStar EStar; norm_num
    have hXE : sc (ed0 + 2 * cStar * eP) N ≤ sc (eD EStar) N := by
      refine rch_sc_mono N (by omega) ?_
      have := mul_le_mul_of_nonneg_right hc2 rch_eP_pos.le
      unfold eD
      linarith
    have ht : t ∈ Icc 0 D.tf := ⟨hP.1.2.1, hP.1.2.2.1⟩
    obtain ⟨Q, hQ⟩ : ∃ q : ℝ, q = (Ca + C4) * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N :=
      ⟨_, rfl⟩
    have hmedQ : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j ≤ Q := by
      rw [hQ]
      refine hmedN.trans ?_
      have h1 := rch_pow_mono (logScale N) D.k (sc (ed0 + 2 * cStar * eP) N) Ca ma Mq hL1 hk0 hX0
        hCa.le hmq1
      have h4 : 0 ≤ C4 * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N :=
        mul_nonneg (mul_nonneg (mul_nonneg hC4.le (pow_nonneg hL0 _)) hk0) hX0
      have h2 : Ca * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N ≤
          (Ca + C4) * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N := by
        rw [add_mul, add_mul, add_mul]; linarith
      exact h1.trans h2
    have hsecQ : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary), H.A D t j ≤ Q := by
      rw [hQ]
      refine hsecN.trans ?_
      have h1 := rch_pow_mono (logScale N) D.k (sc (ed0 + 2 * cStar * eP) N) Ca ma Mq hL1 hk0 hX0
        hCa.le hmq1
      have h4 : 0 ≤ C4 * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N :=
        mul_nonneg (mul_nonneg (mul_nonneg hC4.le (pow_nonneg hL0 _)) hk0) hX0
      have h2 : Ca * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N ≤
          (Ca + C4) * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N := by
        rw [add_mul, add_mul, add_mul]; linarith
      exact h1.trans h2
    have hsmallQ : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ H.Amax D t j < sc ed0 N),
        H.A D t j ≤ Q := by
      rw [hQ]
      refine hsmallN.trans ?_
      have h1 := rch_pow_mono (logScale N) D.k (sc (ed0 + 2 * cStar * eP) N) C4 m4 Mq hL1 hk0 hX0
        hC4.le hmq2
      have h4 : 0 ≤ Ca * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N :=
        mul_nonneg (mul_nonneg (mul_nonneg hCa.le (pow_nonneg hL0 _)) hk0) hX0
      have h2 : C4 * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N ≤
          (Ca + C4) * logScale N ^ Mq * D.k * sc (ed0 + 2 * cStar * eP) N := by
        rw [add_mul, add_mul, add_mul]; linarith
      exact h1.trans h2
    have hY := rch_second N hN2 D hD H hHist t ht C₁ m₁' hC₁.le hk0 hc Q hmedQ hsecQ hsmallQ
    have hQE : Q ≤ (Ca + C4) * logScale N ^ m' * D.k * sc (eD EStar) N := by
      rw [hQ]
      have h1 := rch_pow_mono (logScale N) D.k (sc (ed0 + 2 * cStar * eP) N) (Ca + C4) Mq m' hL1 hk0
        hX0 (by linarith) hm'1
      have h2 : (Ca + C4) * logScale N ^ m' * D.k * sc (ed0 + 2 * cStar * eP) N ≤
          (Ca + C4) * logScale N ^ m' * D.k * sc (eD EStar) N :=
        mul_le_mul_of_nonneg_left hXE (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL0 _)) hk0)
      exact h1.trans h2
    have hTE : 2 * (EStar * eP / Real.log 2 + 2) * C₁ * logScale N ^ (m₁' + 1) * D.k * sc (eD EStar) N ≤
        2 * (EStar * eP / Real.log 2 + 2) * C₁ * logScale N ^ m' * D.k * sc (eD EStar) N :=
      rch_pow_mono (logScale N) D.k (sc (eD EStar) N) _ (m₁' + 1) m' hL1 hk0 hE0 hT0 hm'2
    have hC1nn : 0 ≤ C₁ * logScale N ^ m' * D.k * sc (eD EStar) N :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hL0 _)) hk0) hE0
    have hYCout : H.Y D t ≤ Cout * logScale N ^ m' * D.k * sc (eD EStar) N := by
      have hCpart : Cout * logScale N ^ m' * D.k * sc (eD EStar) N =
          3 * ((Ca + C4) * logScale N ^ m' * D.k * sc (eD EStar) N) +
          2 * (EStar * eP / Real.log 2 + 2) * C₁ * logScale N ^ m' * D.k * sc (eD EStar) N +
          C₁ * logScale N ^ m' * D.k * sc (eD EStar) N := by
        rw [hCout]; ring
      rw [hCpart]
      linarith [hY, hQE, hTE, hC1nn]
    have hreach : ∀ g, IsLevel N g → ((H.reach D t g).card : ℝ) ≤
        Cout * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N := by
      intro g hg
      have hS0 : 0 ≤ sc (max (2 * cStar - g) 0 * eP) N := (rch_sc_pos N hN2 _).le
      have h1 := hc g hg
      have h2 := rch_pow_mono (logScale N) D.k (sc (max (2 * cStar - g) 0 * eP) N) C₁ m₁' m' hL1 hk0
        hS0 hC₁.le (by omega)
      have hCle : C₁ ≤ Cout := by rw [hCout]; linarith
      have h3 : C₁ * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N ≤
          Cout * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCle (pow_nonneg hL0 _)) hk0) hS0
      linarith [h1, h2, h3]
    -- the third bound, with the power of `N` absorbing the constant
    have hp : 0 ≤ (N : ℝ) ^ (-rch_delta) := Real.rpow_nonneg hNpos.le _
    have hA1 : sc (eD EStar) N ≤ sc eH N * (N : ℝ) ^ (-rch_delta) := by
      have e := rch_sc_mul N hN2 eH (-rch_delta)
      have hmono := rch_sc_mono N (by omega)
        (show eD EStar ≤ eH + -rch_delta by linarith [rch_n9a])
      rw [← e] at hmono
      exact hmono
    have hA2 : sc (eD EStar) N ≤ sc eds N * (N : ℝ) ^ (-rch_delta) := by
      have e := rch_sc_mul N hN2 eds (-rch_delta)
      have hmono := rch_sc_mono N (by omega)
        (show eD EStar ≤ eds + -rch_delta by linarith [rch_n9b])
      rw [← e] at hmono
      exact hmono
    have hEmin : sc (eD EStar) N ≤ min (sc eH N) (sc eds N) * (N : ℝ) ^ (-rch_delta) := by
      rw [min_mul_of_nonneg _ _ hp]
      exact le_min hA1 hA2
    have hmp : 0 ≤ min (sc eH N) (sc eds N) * (N : ℝ) ^ (-rch_delta) :=
      mul_nonneg (le_min (rch_sc_pos N hN2 _).le (rch_sc_pos N hN2 _).le) hp
    have hNη : 0 ≤ (N : ℝ) ^ (rch_delta / 4) := Real.rpow_nonneg hNpos.le _
    have hid : (N : ℝ) ^ (rch_delta / 4) * (N : ℝ) ^ (rch_delta / 4) * (N : ℝ) ^ (-rch_delta) =
        (N : ℝ) ^ (-(rch_delta / 2)) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      ring
    have hthm : H.Y D t ≤ (N : ℝ) ^ (-(rch_delta / 2)) * D.k * min (sc eH N) (sc eds N) := by
      have hLc : logScale N ^ m' ≤ Cl * (N : ℝ) ^ (rch_delta / 4) := hCl N hN2
      calc H.Y D t ≤ Cout * logScale N ^ m' * D.k * sc (eD EStar) N := hYCout
        _ ≤ Cout * (Cl * (N : ℝ) ^ (rch_delta / 4)) * D.k * sc (eD EStar) N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLc hCout0) hk0) hE0
        _ ≤ Cout * (Cl * (N : ℝ) ^ (rch_delta / 4)) * D.k *
            (min (sc eH N) (sc eds N) * (N : ℝ) ^ (-rch_delta)) :=
          mul_le_mul_of_nonneg_left hEmin
            (mul_nonneg (mul_nonneg hCout0 (mul_nonneg hCl0 hNη)) hk0)
        _ = (Cout * Cl) * (N : ℝ) ^ (rch_delta / 4) * D.k *
            (min (sc eH N) (sc eds N) * (N : ℝ) ^ (-rch_delta)) := by ring
        _ ≤ (N : ℝ) ^ (rch_delta / 4) * (N : ℝ) ^ (rch_delta / 4) * D.k *
            (min (sc eH N) (sc eds N) * (N : ℝ) ^ (-rch_delta)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hN5 N hN5') hNη) hk0) hmp
        _ = (N : ℝ) ^ (-(rch_delta / 2)) * D.k * min (sc eH N) (sc eds N) := by
          rw [← hid]; ring
    exact ⟨hreach, hYCout, hthm⟩
  · refine ⟨0, fun K CR _ _ => ⟨1, rch_delta, 1, one_pos, rch_delta_pos', one_pos, {1 / 10000},
      rch_K_ok, fun Cs γ _ _ => ⟨1, rch_delta / 2, one_pos, by unfold rch_delta; norm_num, 0, 0,
      fun f N _ _ D _ hR => absurd hR.data.pad_pos hpadpos⟩⟩⟩

end ChaosF.Proofs
