module

public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: the absolute-row scales (L11180–11300) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eb)
open S9 (xb lp_absorb)

private lemma omi_sc_le {N : ℕ} (hN : (1 : ℝ) ≤ N) {e f : ℝ} (hef : e ≤ f) :
    sc e N ≤ sc f N :=
  Real.rpow_le_rpow_of_exponent_le hN hef

private lemma omi_sc_mul {N : ℕ} (hN : (0 : ℝ) < N) (e f : ℝ) :
    sc e N * sc f N = sc (e + f) N :=
  (Real.rpow_add hN e f).symm

private lemma omi_sc_pow {N : ℕ} (hN : (0 : ℝ) ≤ N) (e : ℝ) (n : ℕ) :
    sc e N ^ n = sc (e * n) N :=
  (Real.rpow_mul_natCast hN e n).symm

lemma omi_scale_range {N : ℕ} (hN : (1 : ℝ) ≤ N) (h16 : 16 ≤ sc (1 / 1000) N)
    {d : ℝ} (hd : d = min (scd N) (sc eb N) ∨ d = sc xb N / 4 ∨ d = sc xb N) :
    sc (-2 / 5) N ≤ d ∧ d ≤ sc (-39 / 100) N := by
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hN
  have hxbpos : 0 < sc xb N := Real.rpow_pos_of_pos hn _
  have hxbhi : sc xb N ≤ sc (-39 / 100) N :=
    omi_sc_le hN (by norm_num [xb, eta])
  have hxblo : sc (-2 / 5) N ≤ sc xb N / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    calc
      sc (-2 / 5) N * 4 ≤ sc (-2 / 5) N * sc (1 / 1000) N :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn.le _)
      _ = sc (-2 / 5 + 1 / 1000) N := omi_sc_mul hn _ _
      _ ≤ sc xb N := omi_sc_le hN (by norm_num [xb, eta])
  have hdivle : sc xb N / 4 ≤ sc xb N := by linarith
  rcases hd with rfl | rfl | rfl
  · have hscd : scd N = sc ((-370559 : ℤ) * eta) N := rfl
    refine ⟨le_min ?_ ?_, (min_le_right _ _).trans ?_⟩
    · rw [hscd]
      exact omi_sc_le hN (by norm_num [eta])
    · exact omi_sc_le hN (by norm_num [eb, eta])
    · exact omi_sc_le hN (by norm_num [eb, eta])
  · exact ⟨hxblo, hdivle.trans hxbhi⟩
  · exact ⟨hxblo.trans hdivle, hxbhi⟩

lemma omi_scale_common {N : ℕ} (hN : 2 ≤ N) (h16 : 16 ≤ sc (1 / 1000) N)
    {β d : ℝ} (hβ : BetaRange β) (hlo : sc (-2 / 5) N ≤ d) (hhi : d ≤ sc (-39 / 100) N) :
    0 < d ∧ charge N ≤ d ∧ 4 * charge N ^ 5 ≤ d ∧ coreRadius β N ≤ d / 16 ∧
      d ^ 3 ≤ likelihoodScale N * charge N ∧ likelihoodScale N * charge N / d ^ 2 ≤ 1 := by
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn : (0 : ℝ) < N := by linarith
  have hd : 0 < d := (Real.rpow_pos_of_pos hn _).trans_le hlo
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hqhalf : charge N ≤ 1 / 2 := by
    unfold charge
    simpa only [one_div] using (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hn2)
  have hqsc : charge N = sc (-1) N := by
    unfold sc charge
    rw [Real.rpow_neg hn.le, Real.rpow_one]
  have hqd : charge N ≤ d := by
    rw [hqsc]
    exact (omi_sc_le hn1 (by norm_num : (-1 : ℝ) ≤ -2 / 5)).trans hlo
  refine ⟨hd, hqd, ?_, ?_, ?_, ?_⟩
  · have hpow := pow_le_pow_left₀ hq hqhalf 4
    calc
      4 * charge N ^ 5 = (4 * charge N ^ 4) * charge N := by ring
      _ ≤ 1 * charge N := mul_le_mul_of_nonneg_right (by norm_num at hpow; linarith) hq
      _ ≤ d := by simpa using hqd
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    change sc (-β) N * 16 ≤ d
    calc
      _ ≤ sc (-β) N * sc (1 / 1000) N :=
        mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hn.le _)
      _ = sc (-β + 1 / 1000) N := omi_sc_mul hn _ _
      _ ≤ sc (-2 / 5) N := omi_sc_le hn1 (by linarith [hβ.1])
      _ ≤ d := hlo
  · change d ^ 3 ≤ sc (100315 * eta) N * charge N
    rw [hqsc, omi_sc_mul hn]
    calc
      d ^ 3 ≤ sc (-39 / 100) N ^ 3 := pow_le_pow_left₀ hd.le hhi 3
      _ = sc ((-39 / 100) * 3) N := omi_sc_pow hn.le _ _
      _ ≤ _ := omi_sc_le hn1 (by norm_num [eta])
  · apply (div_le_iff₀ (pow_pos hd 2)).2
    rw [one_mul, hqsc]
    change sc (100315 * eta) N * sc (-1) N ≤ d ^ 2
    rw [omi_sc_mul hn]
    calc
      _ ≤ sc ((-2 / 5) * 2) N := omi_sc_le hn1 (by norm_num [eta])
      _ = sc (-2 / 5) N ^ 2 := (omi_sc_pow hn.le _ _).symm
      _ ≤ d ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hlo 2

/-- All near and long-block absolute-row scales satisfy the same concentration conditions. -/
theorem omi_scales : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β, BetaRange β → ∀ d D : ℝ,
    ((d = min (scd N) (sc eb N) ∧ D = 12 * scTau N) ∨
      (d = sc xb N / 4 ∧ D = 6 * sc xb N) ∨ (d = sc xb N ∧ D = 6 * sc xb N)) →
    0 < d ∧ charge N ≤ d ∧ 4 * charge N ^ 5 ≤ d ∧ coreRadius β N ≤ d / 16 ∧
      2 * d ≤ D ∧ D ≤ 1 ∧ d ^ 3 ≤ likelihoodScale N * charge N ∧
      likelihoodScale N * charge N / d ^ 2 ≤ 1 := by
  obtain ⟨N₀, hN₀⟩ := lp_absorb 16 (1 / 1000) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hlarge hN β hβ d D hcases
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hnpos : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have h16 : 16 ≤ sc (1 / 1000) N := hN₀ N hlarge
  have hrange : d = min (scd N) (sc eb N) ∨ d = sc xb N / 4 ∨ d = sc xb N := by
    rcases hcases with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  obtain ⟨hlo, hhi⟩ := omi_scale_range hn h16 hrange
  obtain ⟨hd, hqd, hq5, hε, hcube, hratio⟩ := omi_scale_common hN h16 hβ hlo hhi
  have hcap {c e : ℝ} (hc : c ≤ 16) (he : e + 1 / 1000 ≤ 0) :
      c * sc e N ≤ 1 := by
    calc
      _ ≤ sc (1 / 1000) N * sc e N :=
        mul_le_mul_of_nonneg_right (hc.trans h16) (Real.rpow_nonneg hnpos.le _)
      _ = sc (e + 1 / 1000) N := by rw [mul_comm, omi_sc_mul hnpos]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn he
  have htau : scTau N = sc ((-100194 : ℤ) * eta) N := rfl
  have hxb : 0 < sc xb N := Real.rpow_pos_of_pos hnpos _
  refine ⟨hd, hqd, hq5, hε, ?_, ?_, hcube, hratio⟩
  · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmin : min (scd N) (sc eb N) ≤ scTau N :=
        (min_le_right _ _).trans (by rw [htau]; exact omi_sc_le hn (by norm_num [eb, eta]))
      have htaupos : 0 < scTau N := by rw [htau]; exact Real.rpow_pos_of_pos hnpos _
      linarith
    · linarith
    · linarith
  · rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [htau]
      exact hcap (by norm_num) (by norm_num [eta])
    · exact hcap (by norm_num) (by norm_num [xb, eta])
    · exact hcap (by norm_num) (by norm_num [xb, eta])

#print axioms omi_scales

end ChaosF.Proofs
