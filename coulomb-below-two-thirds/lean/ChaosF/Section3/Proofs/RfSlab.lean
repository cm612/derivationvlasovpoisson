module

public import ChaosF.Section3.Proofs.RfSlabA

/-! # Part F, Section 3: `rf_slab_piece` (FILE RfSlab, prefix `rf_sl_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-! ## The numerics -/

lemma rf_sl_aff (y₀ y₁ g lo hi : ℝ) (hg : cStar ≤ g) (hg' : g ≤ EStar) (h0 : lo ≤ y₀) (h0' : y₀ ≤ hi)
    (h1 : lo ≤ y₁) (h1' : y₁ ≤ hi) : lo ≤ affineLevel y₀ y₁ g ∧ affineLevel y₀ y₁ g ≤ hi := by
  have hd : (0:ℝ) < EStar - cStar := by unfold EStar cStar; norm_num
  have s0 : 0 ≤ (g - cStar) / (EStar - cStar) := div_nonneg (by linarith) hd.le
  have s1 : (g - cStar) / (EStar - cStar) ≤ 1 := by rw [div_le_one hd]; linarith
  unfold affineLevel
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 s0, mul_le_mul_of_nonneg_left h1' s0,
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 s1), mul_le_mul_of_nonneg_left h0' (sub_nonneg.2 s1)]

lemma rf_sl_num : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ g : ℝ, cStar ≤ g → g ≤ EStar → ∀ r : Bool,
    16 * sc eW N ≤ Uc N r g ∧ sc eb N + 8 * sc eH N * sc (eD EStar) N ≤ thetaR N r g * sc eW N / Jr N r g ∧
    thetaR N r g ≤ sc eH N ∧ 1 ≤ Jr N r g ∧ 0 < thetaR N r g := by
  obtain ⟨A, hA⟩ := dpo_log_pow 0 2 (eb + 340000 * eta) (by unfold eb eta; norm_num)
  obtain ⟨B, hB⟩ := dpo_log_pow 0 16 (eH + eD EStar + 340000 * eta) (by unfold eH eD ed0 EStar eP eta; norm_num)
  obtain ⟨C, hC⟩ := dpo_log_pow 0 16 (eW + 70000 * eta) (by unfold eW eta; norm_num)
  refine ⟨max A (max B C), fun N hN hN2 g hg hg' r => ?_⟩
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0:ℝ) < N := by linarith
  have hA' := hA N ((le_max_left _ _).trans hN)
  have hB' := hB N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hC' := hC N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  simp only [pow_zero, mul_one] at hA' hB' hC'
  have hsc : ∀ a b : ℝ, sc a N * sc b N = sc (a + b) N := fun a b => by
    unfold sc; rw [Real.rpow_add hx0]
  have hpos : ∀ a : ℝ, 0 < sc a N := fun a => Real.rpow_pos_of_pos hx0 _
  have hmono : ∀ a b : ℝ, a ≤ b → sc a N ≤ sc b N := fun a b h => Real.rpow_le_rpow_of_exponent_le hx h
  have habs : ∀ (c a b : ℝ), c * (N:ℝ) ^ (a - b) ≤ 1 → c * sc a N ≤ sc b N := by
    intro c a b h
    have e : sc a N = sc (a - b) N * sc b N := by rw [hsc]; congr 1; ring
    rw [e, ← mul_assoc]
    exact mul_le_of_le_one_left (hpos b).le h
  have hT1 := rf_sl_aff (30 / 10000) (3425 / 10000) g (30/10000) (3425/10000) hg hg' le_rfl (by norm_num) (by norm_num) le_rfl
  have hT2 := rf_sl_aff (25397 / 10000) (29216 / 10000) g (25397/10000) (29216/10000) hg hg' le_rfl (by norm_num) (by norm_num) le_rfl
  have hv1 := rf_sl_aff (32434 / 10000) (29040 / 10000) g (29040/10000) (32434/10000) hg hg' (by norm_num) le_rfl le_rfl (by norm_num)
  have hv2 := rf_sl_aff (30 / 10000) (7188 / 10000) g (30/10000) (7188/10000) hg hg' le_rfl (by norm_num) (by norm_num) le_rfl
  have hP : eP = 20069 / 1000000 := by unfold eP eta; norm_num
  have hTr : 0 ≤ Tr r g ∧ Tr r g ≤ 29216/10000 := by
    cases r
    · have e : Tr false g = S3.T2 g := rfl
      rw [e]; unfold S3.T2
      exact ⟨le_trans (by norm_num) hT2.1, hT2.2⟩
    · have e : Tr true g = S3.T1 g := rfl
      rw [e]; unfold S3.T1
      exact ⟨le_trans (by norm_num) hT1.1, hT1.2.trans (by norm_num)⟩
  have hv : (if r then v1 g else v2 g) ≤ 32434/10000 := by
    cases r
    · exact hv2.2.trans (by norm_num)
    · exact hv1.2
  have hT2l : (25397 / 10000 : ℝ) ≤ S3.T2 g := by unfold S3.T2; exact hT2.1
  have hJ1 : 1 ≤ Jr N r g := by
    cases r
    · have e : Jr N false g = sc ((S3.T2 g / 3 - 1 / 1000) * eP) N := rfl
      rw [e]
      refine Real.one_le_rpow hx (mul_nonneg ?_ (by rw [hP]; norm_num))
      linarith
    · simp [Jr]
  refine ⟨?_, ?_, ?_, hJ1, hpos _⟩
  · have e : Uc N r g = sc (-(if r then v1 g else v2 g) * eP) N := rfl
    rw [e]
    refine (habs 16 eW (-70000 * eta) (by rw [show eW - -70000 * eta = eW + 70000 * eta by ring]; exact hC')).trans
      (hmono _ _ ?_)
    have := mul_le_mul_of_nonneg_right hv (show 0 ≤ eP by rw [hP]; norm_num)
    rw [neg_mul]
    unfold eta
    rw [hP] at this ⊢
    linarith
  · have h1 : 2 * sc eb N ≤ sc (-340000 * eta) N :=
      habs 2 eb _ (by rw [show eb - -340000 * eta = eb + 340000 * eta by ring]; exact hA')
    have h2 : 16 * sc (eH + eD EStar) N ≤ sc (-340000 * eta) N :=
      habs 16 (eH + eD EStar) _ (by
        rw [show eH + eD EStar - -340000 * eta = eH + eD EStar + 340000 * eta by ring]; exact hB')
    have h3 : sc (-340000 * eta) N ≤ thetaR N r g * sc eW N / Jr N r g := by
      rw [le_div_iff₀ (lt_of_lt_of_le one_pos hJ1)]
      have et : thetaR N r g = sc (eH - Tr r g * eP) N := rfl
      rw [et, hsc]
      cases r
      · have e : Jr N false g = sc ((S3.T2 g / 3 - 1 / 1000) * eP) N := rfl
        have e' : Tr false g = S3.T2 g := rfl
        rw [e, e', hsc]
        refine hmono _ _ ?_
        have h4 : S3.T2 g ≤ 29216/10000 := by unfold S3.T2; exact hT2.2
        unfold eH eW eta
        rw [hP]
        linarith
      · have e : Jr N true g = 1 := rfl
        have e' : Tr true g = S3.T1 g := rfl
        rw [e, e', mul_one]
        refine hmono _ _ ?_
        have h4 : S3.T1 g ≤ 3425/10000 := by unfold S3.T1; exact hT1.2
        unfold eH eW eta
        rw [hP]
        linarith
    rw [mul_assoc, hsc]
    linarith
  · refine hmono _ _ ?_
    have := mul_nonneg hTr.1 (show 0 ≤ eP by rw [hP]; norm_num)
    linarith

/-! ## One slab -/

theorem rf_slab_piece : rf_slabStmt := by
  intro ζ _hζ T pad Cf cf m₀ m₁ hcap
  obtain ⟨m, hcap⟩ := hcap
  refine ⟨max m 6, fun K CR hK hCR => ?_⟩
  obtain ⟨C, hC, N₁, hcap⟩ := hcap K CR hK hCR
  obtain ⟨C₀, c₀, hC₀, hc₀, mR, N₂, hR⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨N₃, hNum⟩ := mk_numeric CR hCR
  obtain ⟨N₄, hsl⟩ := rf_sl_num
  by_cases hp0 : 0 < pad
  swap
  · exact ⟨C, 1, hC, one_pos, 0, fun f N _ _ D _ hR' => absurd hR'.data.pad_pos hp0⟩
  obtain ⟨N₅, hN₅⟩ := cp_cap_scale 0 0 pad hp0
  refine ⟨C, 4, hC, by norm_num, max (max (max N₁ N₂) (max (max N₃ N₄) 3)) N₅, ?_⟩
  intro f N hN' hN2 D hζD hR' H hH n t hP r g hg hcg l U hU5 σ hσ a' ha' haJ
  have hN₅' : N₅ ≤ N := (le_max_right _ _).trans hN'
  have hN : max (max N₁ N₂) (max (max N₃ N₄) 3) ≤ N := (le_max_left _ _).trans hN'
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN₄ : N₄ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN3n : 3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3n
  have hx1 : (1 : ℝ) ≤ N := by linarith
  have hxpos : (0 : ℝ) < N := by linarith
  have hphys := hR'.physical
  have htf : t ≤ D.tf := hP.1.2.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  obtain ⟨hβ1, hβ2⟩ := hphys.beta
  obtain ⟨-, -, -, hN4, hH1, hHW⟩ := hNum N hN₃ hN3n D.β hβ1 hβ2
  have ht2 : t ≤ 2 * sc eH N := htf.trans hphys.range.2
  have ht1 : t ≤ 1 := ht2.trans hH1
  have hpadD : D.tf < pad := lt_of_le_of_lt hphys.range.2 (hN₅ N hN₅').1
  have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
    have hε : D.ε = coreRadius D.β N := rfl
    rw [hε]
    have hnn : 0 ≤ 8 / coreRadius D.β N ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left ht2 hnn).trans hN4
  have hmk := mk_box D hphys hN2 hx3 hR'.box ht0 htf ht1 hM
  have hRB := hR f hR'.data N hN₂ hN2 D hphys hR'.m₀_eq hR'.k_low hR'.k_up hR'.ref hR'.force H hH
  have hg' : g ≤ EStar := hg.1.2
  obtain ⟨hUc, hsep, hθH, hJ1, hθ0⟩ := hsl N hN₄ hN2 g hcg hg' r
  have hJ0 : 0 < Jr N r g := lt_of_lt_of_le one_pos hJ1
  have hsH : 0 < sc eH N := Real.rpow_pos_of_pos hxpos _
  have hsW : 0 < sc eW N := Real.rpow_pos_of_pos hxpos _
  have hsD : 0 < sc (eD EStar) N := Real.rpow_pos_of_pos hxpos _
  have hUc0 : 0 < Uc N r g := Real.rpow_pos_of_pos hxpos _
  have hUlow : Uc N r g / 2 ≤ U := by
    show Uc N r g / 2 ≤ 2 ^ l * (Uc N r g / 2)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hWU : 8 * sc eW N ≤ U := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hWU
  have ha0 : 0 < a' := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) ha'
  have hlen : thetaR N r g / max 1 U ≤ thetaR N r g := div_le_self hθ0.le (le_max_left _ _)
  have halen : a' ≤ thetaR N r g / max 1 U := (le_mul_of_one_le_right ha0.le hJ1).trans haJ
  have haH : a' ≤ sc eH N := halen.trans (hlen.trans hθH)
  have haθW : a' * sc eW N ≤ thetaR N r g * sc eW N / Jr N r g := by
    rw [le_div_iff₀ hJ0]
    have h1 := mul_le_mul_of_nonneg_right (haJ.trans hlen) hsW.le
    linarith
  -- the family
  have hτ2 : σ ≤ min t (σ + a') := le_min hσ.2 (by linarith)
  have hw1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by unfold eW eta; norm_num)
  have hσH : σ + thetaR N r g / max 1 U ≤ 3 * sc eH N := by linarith [hσ.2, hlen.trans hθH]
  have hW' : 2 * a' * sc eW N + sc eb N + 8 * sc eH N * sc (eD EStar) N ≤
      4 * (thetaR N r g * sc eW N / Jr N r g) := by
    have : 0 ≤ thetaR N r g * sc eW N / Jr N r g := div_nonneg (mul_nonneg hθ0.le hsW.le) hJ0.le
    linarith
  have hpos : ∀ u ∈ Icc 0 t, ∀ j, D.kind j = .primary → u ≤ H.entry D j →
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 8 * sc eH N * sc (eD EStar) N := by
    intro u hu j hj hue
    have h := hRB.position u ⟨hu.1, hu.2.trans htf⟩ j hue
    have hg4 : guard N (D.kind j) = 4 * sc (eD EStar) N := by rw [hj]; rfl
    rw [hg4] at h
    linarith
  obtain ⟨𝒞, je, hje, -, hfam⟩ := rf_sl_fam D hphys hN2 hpadD hx3 H htf ht1 hmk (by positivity) hpos
    U (sc eW N) a' σ (min t (σ + a')) 4 (thetaR N r g / max 1 U) (4 * (thetaR N r g * sc eW N / Jr N r g))
    hsW hw1 (by linarith) ha0 (haH.trans (by linarith)) hσ.1 hτ2 (min_le_left _ _)
    (by linarith [min_le_right t (σ + a')]) halen hσH hW' (by norm_num)
  -- the total weight
  have hcap' := hcap f N hN₁ hN2 D hζD hR' H hH n t hP r g U hg hcg hUlow hU5 σ a' (min t (σ + a')) hσ.1
    (by
      have e : -((10 : ℕ) : ℝ) = -(10 : ℝ) := by norm_num
      rw [e]; exact ha') (by linarith) ⟨hτ2, le_rfl⟩ 𝒞 je hje
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hxpos
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hL1 := rf_one_le_log hN2
  have hk : 0 ≤ D.k := le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg hxpos.le _) hR'.k_low
  have hbound : ∑ e ∈ 𝒞, rf_sl_om D H U (sc eW N) a' σ (min t (σ + a')) e (je e) ≤
      C * logScale N ^ (max m 6) * (D.k * (charge N / D.ε) / U) := by
    have hsum : ∑ e ∈ 𝒞, U / (charge N / D.ε) * rf_sl_om D H U (sc eW N) a' σ (min t (σ + a')) e (je e) ≤
        C * logScale N ^ m * D.k := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) hcap'
      unfold rf_sl_om rf_sl_g rf_sl_box
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter]
    rw [← Finset.mul_sum] at hsum
    have hq : 0 < U / (charge N / D.ε) := div_pos hU0 (div_pos hcharge hε)
    have h1 : ∑ e ∈ 𝒞, rf_sl_om D H U (sc eW N) a' σ (min t (σ + a')) e (je e) ≤
        C * logScale N ^ m * D.k / (U / (charge N / D.ε)) := by
      rw [le_div_iff₀' hq]; exact hsum
    refine h1.trans ?_
    have e : C * logScale N ^ m * D.k / (U / (charge N / D.ε)) =
        C * logScale N ^ m * (D.k * (charge N / D.ε) / U) := by
      rw [div_div_eq_mul_div]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left _ _)) hC.le) ?_
    exact div_nonneg (mul_nonneg hk (div_pos hcharge hε).le) hU0.le
  have hXnn : 0 ≤ thetaR N r g * sc eW N / Jr N r g := div_nonneg (mul_nonneg hθ0.le hsW.le) hJ0.le
  exact rf_Fam_mono hfam le_rfl hXnn hU0.le (pow_le_pow_right₀ hx1 (le_max_right _ _)) hbound le_rfl le_rfl

end ChaosF.Proofs
