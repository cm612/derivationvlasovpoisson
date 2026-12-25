module

public import ChaosF.Section7.Proofs.OutLongRadius
public import ChaosF.Section7.Proofs.OutLongRatioScale
public import ChaosF.Section7.Proofs.OutLongRelative
public import ChaosF.Section4.Proofs.MissPath

/-! # Comparing physical and reference separations on a longer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The ratio bootstrap controls near pairs. On the remaining pairs, the
individual position bounds already give a sufficiently small ratio. -/
theorem out_long_compare (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ)
    (c₀ A : ℝ) (hc₀ : 0 < c₀) (hA : 0 < A) (mA : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
        ∀ Z : ℝ → Config N, E.Solution Z →
        let δ := (N : ℝ) ^ (-c₀) * I.d
        ∀ S : Finset (Fin N), I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S →
          ∀ back, I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) →
          (∀ i ∈ S, ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤
            A * logScale N ^ mA * (I.h ^ 2 * (I.h + a0 I.d N))) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            S7.Small E I back (Z (I.from' back) i) (Z (I.from' back) j) →
            ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤
              powScale (-40) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)) →
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u ∈ Icc I.a I.b,
            ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
              (N : ℝ) ^ (-(min (c₀ / 2) eta)) *
                max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ := by
  classical
  obtain ⟨N₁, hscale⟩ := out_long_ratio_scale A hA mA
  obtain ⟨N₂, hrelative⟩ := out_long_relative χ hχ T pad Cf cf Cl ml m₁
  obtain ⟨N₃, hδsmall⟩ := cap_small_power c₀ (1 / 8) hc₀ (by norm_num)
  obtain ⟨N₄, hδhalf⟩ := cap_small_power (c₀ / 2) (1 / 2) (half_pos hc₀) (by norm_num)
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro E hE hET N hN hN2 I hI hd1 ht Z hZ δ S hlist back hp hdisp hpair i hi j hj hij u hu
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN₁' : N₁ ≤ N := by omega
  have hN₂' : N₂ ≤ N := by omega
  have hN₃' : N₃ ≤ N := by omega
  have hN₄' : N₄ ≤ N := by omega
  obtain ⟨hh, _, hd, _, _⟩ := miss_step_scales I hN2 hI
  let X := Z (I.from' back)
  let ρ := max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖
  let c := min (c₀ / 2) eta
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (le_max_right _ _)
  by_cases hnear : I.near E back (X i) (X j)
  · have hδ : δ ≤ I.d / 8 := by
      change (N : ℝ) ^ (-c₀) * I.d ≤ I.d / 8
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_right (hδsmall N hN₃') hd.le
    let B := A * logScale N ^ mA * (I.h ^ 2 * (I.h + a0 I.d N))
    have hB : 0 ≤ B := by
      have hL : 0 ≤ logScale N := by
        unfold logScale RepulsiveChaos.logScale
        exact Real.log_nonneg (by linarith only [hn₂])
      unfold B a0 scD charge likelihoodScale
      positivity
    obtain ⟨hbig, hsmall⟩ := hscale N hN₁' hN2 I hI hd1
    obtain ⟨a₁, hAmp, hsmallAmp⟩ := out_long_radius I E Z χ S back B hh hB hbig hsmall hdisp hpair
    have h := hrelative E hE hET N hN₂' hN2 I hI ht Z hZ δ S hδ hlist back hp
      a₁ hAmp hsmallAmp i hi j hj hij hnear u hu
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hρ)
    unfold powScale
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hcη : c ≤ eta := min_le_right _ _
    norm_num only [Int.cast_neg, Int.cast_ofNat]
    linarith only [hcη, show 0 < eta by norm_num [eta]]
  · have hpr := (ratio_price_min I E hE (hET.symm ▸ ht) hN2 back (X i) (X j)).2.2.1 u hu
    have hρd : I.d ≤ ρ := (ratio_d_le_near I hN2 hI).trans
      ((le_of_not_ge hnear).trans hpr)
    have hpow : 2 * (N : ℝ) ^ (-c₀) ≤ (N : ℝ) ^ (-c) := by
      calc
        _ = (2 * (N : ℝ) ^ (-(c₀ / 2))) * (N : ℝ) ^ (-(c₀ / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hn]
          congr 2
          ring
        _ ≤ 1 * (N : ℝ) ^ (-(c₀ / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [hδhalf N hN₄']) (Real.rpow_nonneg hn.le _)
        _ ≤ _ := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
    calc
      _ = ‖((Z u i).1 - (I.ref E Z back u i).1) -
          ((Z u j).1 - (I.ref E Z back u j).1)‖ := by congr 1; abel
      _ ≤ δ + δ := (norm_sub_le _ _).trans
        (add_le_add (hlist.error i hi u hu back) (hlist.error j hj u hu back))
      _ = (2 * (N : ℝ) ^ (-c₀)) * I.d := by dsimp [δ]; ring
      _ ≤ _ := mul_le_mul hpow hρd hd.le (Real.rpow_nonneg hn.le _)

end ChaosF.Proofs
