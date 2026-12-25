module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TrjBnd
public import ChaosF.Final.Proofs.TrjLarge
public import ChaosF.Final.Proofs.TrjLgC
public import ChaosF.Section4.Proofs.FarRow
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section4.Proofs.TrpPassN

/-! # Part F, `trj_near` N3 (prefix `trn_`): far rows at all times of `[0, te]` -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

/-- N3: far rows at all times of `[0, te]`, from the grid times (`far_row_proof`) and the speed bounds
of `TrjLgC` (`lgc_pointwise`), with the radius `d = scd N` of the steps. -/
theorem trn_far_all (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ u ∈ Icc (0 : ℝ) te, ∀ l : Fin N,
        ∑ j ∈ univ.erase l, charge N / max (scd N) ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤ C := by
  classical
  obtain ⟨Cf1, hCf1, N1, hfar⟩ := far_row_proof T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Cs, hCs, N2, hsp⟩ := speed_tail_proof T pad Cf cf (a + 1) (by linarith)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.1 (trj_log_pow 2)
  obtain ⟨N4, hN4⟩ := Filter.eventually_atTop.1 (trj_rpow_dom 0 (47 / 5) (4 * (3 + Cs)) (by norm_num))
  refine ⟨4 * Cf1, by linarith, 12, max (max (max N1 N2) (max N3 N4)) (⌈T⌉₊ + 2), ?_⟩
  intro E hE hET N hN0 hN2
  subst hET
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNT : E.T + 2 ≤ (N : ℝ) := by
    have hA : ⌈E.T⌉₊ + 2 ≤ N := by omega
    have h2 : E.T ≤ (⌈E.T⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈E.T⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hA
    push_cast at h3
    linarith
  have hT0 : 0 ≤ E.T := hE.data.T_pos.le
  obtain ⟨hb1, hb2⟩ := hE.beta
  have hb0 : 0 ≤ E.β := by linarith
  have hb1' : E.β ≤ 1 := by linarith
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hx1 (by norm_num [ChaosF.eta])
  have hp0 : 0 ≤ likelihoodScale N := Real.rpow_nonneg hx0.le _
  have hdI : scd N ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [trj_scd_eq]; exact Real.rpow_pos_of_pos hx0 _
    · rw [trj_scd_eq]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by unfold ChaosF.eta; norm_num)
  have hdq : likelihoodScale N * charge N ≤ scd N ^ 2 := by
    have hL : likelihoodScale N * charge N = (N : ℝ) ^ ((100315 : ℝ) * ChaosF.eta - 1) := by
      show (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ)⁻¹ = _
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]
      congr 1
    rw [hL, trj_scd_eq, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    unfold ChaosF.eta
    norm_num
  -- the fixed-time events: far rows and speeds
  have hFar : ∀ t : ℝ, ∃ G : Set (Config N), t ∈ Icc (0 : ℝ) E.T →
      SampleGood (a + 1) 1 (productLaw E.f t N) G ∧
      ∀ Z ∈ G, ∀ i : Fin N, ∑ j ∈ univ.erase i, charge N / max (scd N) ‖(Z i).1 - (Z j).1‖ ^ 2 ≤ Cf1 := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) E.T
    · obtain ⟨G, h1, h2⟩ := hfar E.f hE.data N (by omega) hN2 t ht (scd N) hdI hdq
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨univ, fun h => absurd h ht⟩
  have hSp : ∀ t : ℝ, ∃ G : Set (Config N), t ∈ Icc (0 : ℝ) E.T →
      SampleGood (a + 1) 1 (productLaw E.f t N) G ∧
      ∀ Z ∈ G, ∑ i ∈ univ.filter (fun i => logScale N ^ 2 < ‖(Z i).2‖), (1 + ‖(Z i).2‖) ≤ Cs * likelihoodScale N := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) E.T
    · obtain ⟨G, h1, h2⟩ := hsp E.f hE.data N (by omega) hN2 t ht
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨univ, fun h => absurd h ht⟩
  choose G1 hG1 using hFar
  choose G2 hG2 using hSp
  -- the grid
  have hδpos : 0 < (N : ℝ) ^ (-(10 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hδinv : (N : ℝ) ^ (-(10 : ℝ)) = (((N : ℝ) ^ 10))⁻¹ := lrg_delta hN1
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (N : ℝ) ^ (-(10 : ℝ)) := ⟨_, rfl⟩
  rw [← hδdef] at hδpos hδinv
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈E.T / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Finset ℝ, 𝒯 = (Finset.range (M + 1)).image (fun l : ℕ => min E.T ((l : ℝ) * δ)) :=
    ⟨_, rfl⟩
  have hlM : ∀ l : ℕ, (l : ℝ) * δ ≤ E.T → l ≤ M := by
    intro l hl
    have h1 : (l : ℝ) ≤ E.T / δ := (le_div_iff₀ hδpos).2 hl
    rw [hM]
    exact Nat.cast_le.1 (h1.trans (Nat.le_ceil _))
  refine ⟨𝒯, fun s => G1 s ∩ G2 s, ?_, ?_, ?_⟩
  · have h1 : 𝒯.card ≤ M + 1 := by
      rw [h𝒯]
      have := Finset.card_image_le (s := Finset.range (M + 1)) (f := fun l : ℕ => min E.T ((l : ℝ) * δ))
      simpa using this
    have hMr : (M : ℝ) ≤ E.T / δ + 1 := by
      have := Nat.ceil_lt_add_one (div_nonneg hT0 hδpos.le)
      rw [hM]; linarith
    have hTd : E.T / δ = E.T * (N : ℝ) ^ 10 := by rw [hδinv, div_inv_eq_mul]
    have h2 : (𝒯.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
    have hN10 : (0 : ℝ) ≤ (N : ℝ) ^ 10 := by positivity
    have hsq : E.T + 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN10' : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (𝒯.card : ℝ) ≤ E.T * (N : ℝ) ^ 10 + 2 := by rw [hTd] at hMr; linarith
    have : (N : ℝ) ^ (12 : ℕ) = (N : ℝ) ^ 10 * (N : ℝ) ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg hN10 (sub_nonneg.2 hsq)]
  · intro s hs
    rw [h𝒯] at hs
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
    have hsI : min E.T ((l : ℝ) * δ) ∈ Icc 0 E.T :=
      ⟨le_min hT0 (mul_nonneg (Nat.cast_nonneg _) hδpos.le), min_le_left _ _⟩
    exact ⟨hsI, trp_sample_inter a (hG1 _ hsI).1 (hG2 _ hsI).1 hp1⟩
  · intro te hte Z hsol hpass
    obtain ⟨L, hL⟩ := hte
    rw [← hδdef] at hL
    have hte_le : te ≤ E.T := by rw [hL]; exact min_le_left _ _
    intro u hu l
    have huT : u ∈ Icc (0 : ℝ) E.T := ⟨hu.1, hu.2.trans hte_le⟩
    obtain ⟨l0, hl0a, hl0b, -⟩ := lgc_floor δ hδpos u E.T huT
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (l0 : ℝ) * δ := ⟨_, rfl⟩
    rw [← ht] at hl0a
    have htu : t ≤ u := hl0a
    have hexp : ((l0 : ℝ) + 1) * δ = t + δ := by rw [ht]; ring
    have htT : t ∈ Icc (0 : ℝ) E.T :=
      ⟨by rw [ht]; exact mul_nonneg (Nat.cast_nonneg _) hδpos.le, htu.trans huT.2⟩
    have hmin : min E.T ((l0 : ℝ) * δ) = t := by rw [← ht]; exact min_eq_right htT.2
    have hmem : min E.T ((l0 : ℝ) * δ) ∈ 𝒯 := by
      rw [h𝒯]
      exact Finset.mem_image.2 ⟨l0, Finset.mem_range.2
        (Nat.lt_succ_of_le (hlM l0 (by rw [← ht]; exact htT.2))), rfl⟩
    have hZt := hpass _ hmem (by rw [hmin]; exact htu.trans hu.2)
    rw [hmin] at hZt
    obtain ⟨hZ1, hZ2⟩ := hZt
    have hF := (hG1 t htT).2 (Z t) hZ1
    have hS := (hG2 t htT).2 (Z t) hZ2
    obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = 1 + logScale N ^ 2 + Cs * likelihoodScale N := ⟨_, rfl⟩
    have hB0nn : 0 ≤ Cs * likelihoodScale N := mul_nonneg hCs.le hp0
    have hB0' : 0 ≤ B0 := by rw [hB0]; nlinarith [sq_nonneg (logScale N)]
    have hvel : ∀ i : Fin N, 1 + ‖(Z t i).2‖ ≤ B0 := by
      intro i
      by_cases h : logScale N ^ 2 < ‖(Z t i).2‖
      · have hmem' : i ∈ univ.filter (fun i => logScale N ^ 2 < ‖(Z t i).2‖) :=
          mem_filter.2 ⟨mem_univ _, h⟩
        have h1 : 1 + ‖(Z t i).2‖ ≤ ∑ j ∈ univ.filter (fun i => logScale N ^ 2 < ‖(Z t i).2‖),
            (1 + ‖(Z t j).2‖) :=
          Finset.single_le_sum (f := fun j => 1 + ‖(Z t j).2‖) (fun j _ => by positivity) hmem'
        have h2 : (0 : ℝ) ≤ logScale N ^ 2 := sq_nonneg _
        linarith
      · have h := not_lt.1 h
        have h2 : (0 : ℝ) ≤ logScale N ^ 2 := sq_nonneg _
        linarith
    have hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1 := by
      have hN8 : (2 : ℝ) ≤ (N : ℝ) ^ 8 := by
        calc (2 : ℝ) ≤ N := hNr
          _ ≤ (N : ℝ) ^ 8 := by
            calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h10 : (N : ℝ) ^ 10 = (N : ℝ) ^ 8 * (N : ℝ) ^ 2 := by ring
      have e : 2 * (N : ℝ) ^ 2 * δ = 2 / (N : ℝ) ^ 8 := by
        rw [hδinv, h10]; field_simp
      rw [e, div_le_one (by positivity)]
      exact hN8
    have hvb : ∀ i : Fin N, ∀ v ∈ Icc t u, ‖(Z v i).2‖ ≤ B0 := by
      intro i v hv
      have h1 := lgc_vel_step hE.cut hb0 hb1' hN1 hsol.2 i t v
      have h2 : |v - t| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.2 hv.1)]
        linarith [hv.2, hl0b]
      have h3 : 2 * (N : ℝ) ^ 2 * |v - t| ≤ 1 :=
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hδ2
      have h4 := norm_sub_norm_le (Z v i).2 (Z t i).2
      linarith [hvel i]
    have hdisp : ∀ i : Fin N, ‖(Z u i).1 - (Z t i).1‖ ≤ B0 * δ := by
      intro i
      have h1 := lgc_pos_step hsol.2 i htu (hvb i)
      have h2 : B0 * (u - t) ≤ B0 * δ :=
        mul_le_mul_of_nonneg_left (by linarith [hl0b, hexp]) hB0'
      linarith
    have hsmall : 4 * (B0 * δ) ≤ scd N := by
      have hL2 : logScale N ^ 2 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) := hN3 N (by omega)
      have hpl : likelihoodScale N ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by unfold ChaosF.eta; norm_num)
      have hl2 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h15 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hx1 (by norm_num)
      have hBle : B0 ≤ (3 + Cs) * (N : ℝ) ^ ((1 : ℝ) / 5) := by
        have h5 : Cs * likelihoodScale N ≤ Cs * (N : ℝ) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hpl hCs.le
        rw [hB0]
        linarith
      have hK := hN4 N (by omega)
      rw [Real.rpow_zero, mul_one] at hK
      have hN15 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hx0.le _
      have ea : 4 * (B0 * δ) ≤ (4 * (3 + Cs)) * (N : ℝ) ^ ((1 : ℝ) / 5) * δ := by
        have := mul_le_mul_of_nonneg_right hBle hδpos.le
        linarith
      have eb : (4 * (3 + Cs)) * (N : ℝ) ^ ((1 : ℝ) / 5) * δ ≤
          (N : ℝ) ^ ((47 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hN15) hδpos.le
      have ec : (N : ℝ) ^ ((47 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) * δ = (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
        rw [hδdef, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      have ed : (N : ℝ) ^ (-(2 / 5 : ℝ)) ≤ scd N := by
        rw [trj_scd_eq]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        unfold ChaosF.eta
        norm_num
      linarith
    have hq0 : (0 : ℝ) ≤ charge N := by
      show (0 : ℝ) ≤ (N : ℝ)⁻¹
      positivity
    have hpair : ∀ j : Fin N, charge N / max (scd N) ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤
        4 * (charge N / max (scd N) ‖(Z t l).1 - (Z t j).1‖ ^ 2) := by
      intro j
      have hdl' : ‖(Z t l).1 - (Z u l).1‖ ≤ B0 * δ := by rw [norm_sub_rev]; exact hdisp l
      have hdj' : ‖(Z t j).1 - (Z u j).1‖ ≤ B0 * δ := by rw [norm_sub_rev]; exact hdisp j
      have hrt : ‖(Z t l).1 - (Z t j).1‖ ≤ ‖(Z u l).1 - (Z u j).1‖ + scd N / 2 := by
        have e : (Z t l).1 - (Z t j).1 = ((Z u l).1 - (Z u j).1) + ((Z t l).1 - (Z u l).1) -
            ((Z t j).1 - (Z u j).1) := by abel
        rw [e]
        have h1 := norm_sub_le (((Z u l).1 - (Z u j).1) + ((Z t l).1 - (Z u l).1)) ((Z t j).1 - (Z u j).1)
        have h2 := norm_add_le ((Z u l).1 - (Z u j).1) ((Z t l).1 - (Z u l).1)
        linarith
      have hd0 : 0 < scd N := hdI.1
      have hm0 : scd N ≤ max (scd N) ‖(Z u l).1 - (Z u j).1‖ := le_max_left _ _
      have hru0 : ‖(Z u l).1 - (Z u j).1‖ ≤ max (scd N) ‖(Z u l).1 - (Z u j).1‖ := le_max_right _ _
      have hMm : max (scd N) ‖(Z t l).1 - (Z t j).1‖ ≤ 2 * max (scd N) ‖(Z u l).1 - (Z u j).1‖ := by
        apply max_le
        · linarith
        · linarith
      have hM0 : 0 < max (scd N) ‖(Z t l).1 - (Z t j).1‖ := lt_of_lt_of_le hd0 (le_max_left _ _)
      have hm0' : 0 < max (scd N) ‖(Z u l).1 - (Z u j).1‖ := lt_of_lt_of_le hd0 hm0
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hm0' 2) (pow_pos hM0 2)]
      have hsq : (max (scd N) ‖(Z t l).1 - (Z t j).1‖) ^ 2 ≤ 4 * (max (scd N) ‖(Z u l).1 - (Z u j).1‖) ^ 2 := by
        nlinarith [hMm, hM0.le, hm0']
      nlinarith [mul_le_mul_of_nonneg_left hsq hq0]
    calc ∑ j ∈ univ.erase l, charge N / max (scd N) ‖(Z u l).1 - (Z u j).1‖ ^ 2
        ≤ ∑ j ∈ univ.erase l, 4 * (charge N / max (scd N) ‖(Z t l).1 - (Z t j).1‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hpair j
      _ = 4 * ∑ j ∈ univ.erase l, charge N / max (scd N) ‖(Z t l).1 - (Z t j).1‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 4 * Cf1 := mul_le_mul_of_nonneg_left (hF l) (by norm_num)

end ChaosF.Proofs
