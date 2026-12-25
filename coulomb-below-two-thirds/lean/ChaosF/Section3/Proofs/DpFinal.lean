module

public import ChaosF.Section3.Proofs.DpFinC
public import ChaosF.Section3.Proofs.DpFar3
public import ChaosF.Section3.Proofs.DpSetup
public import ChaosF.Section3.Proofs.DpCountB4
public import ChaosF.Section3.Proofs.ConcFinal
public import ChaosF.Section3.Proofs.ConcMono
public import ChaosF.Section3.Proofs.DpFinD
public import ChaosF.Section3.Proofs.DpFinE
public import ChaosF.Section3.Proofs.DpFinA
public import ChaosF.Section3.Proofs.DpFinB
public import ChaosF.Section3.Proofs.DpFar2
public import ChaosF.Section3.Proofs.DpShort
public import ChaosF.Section3.Proofs.DpCountA
public import ChaosF.Section3.Proofs.DpCountB
public import ChaosF.Section3.Proofs.DpList
public import ChaosF.Section3.Proofs.DpFam
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpPick
public import ChaosF.Section3.Proofs.DpTwo

/-! # Part F, Section 3: `displaced_recipients` from the open input `ReachStmt` (prefix `dp_`)

Assembly (blueprint 3). Inputs: `hR : ReachStmt`. For fixed `(K, CR, Cs, γ)` the constants are
`m := max mR 7`, `Ks := max Ks_R 3`, `𝒦 := 𝒦_R ∪ {1/10000}`, `𝒵 := dpbZ0`; the hypothesis `SampleTests` with these
constants implies the one of `ReachStmt` by `cc_SampleTests_mono`. For each recipient `j` of the stopping set,
`dpfd_notO` gives `j ∉ D.O`, `dps_pick_setup` with `dp_far` gives the triple `(lg, lf, lU)` and the partners.
The triples are summed by `dpfc_union` and each class is bounded by `dpfe_triple` (DpFinE) with `dp_countA`,
`dp_countB`, `dp_list`, `dpfa_all`, `dpfa_mrB`, `dp_short` and `dpfb_D2`. The case `pad ≤ 0` is void by
`ChaosData.pad_pos`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

/-- **`displaced_recipients`** with the input `ReachStmt` as an explicit hypothesis. -/
theorem displaced_recipients_of (hR : ReachStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧
      ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧
      ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
        Entries.SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
        ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
          ((Finset.univ.filter fun j => D.kind j ≠ .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D j ∧
            D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨mR, hmR⟩ := hR ζ hζ T pad Cf cf m₀ m₁
  refine ⟨max mR 7, ?_⟩
  intro K CR hK hCR
  obtain ⟨Ks_R, c₁_R, Λ₀_R, hKs_R, hc_R, hΛ_R, 𝒦_R, h𝒦_R, hreach⟩ := hmR K CR hK hCR
  refine ⟨max Ks_R 3, c₁_R, Λ₀_R, lt_max_of_lt_left hKs_R, hc_R, hΛ_R, 𝒦_R ∪ {1 / 10000}, ?_, dpbZ0, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact h𝒦_R x h
    · rw [Finset.mem_singleton.1 h]; norm_num
  · intro x hx
    unfold dpbZ0 at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj1 : 0 < j := by have := (Finset.mem_Icc.1 hj).1; omega
    have hj1' : (0 : ℝ) < j := by exact_mod_cast hj1
    exact div_pos hj1' (by norm_num)
  intro Cs γ hCs hγ
  obtain ⟨C, cR, hC, hcR, m', N_R, hRN⟩ := hreach Cs γ hCs hγ
  refine ⟨eP / 40000, div_pos dps_eP_pos (by norm_num), ?_⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0, fun f N _ _ D _ hRd => absurd hRd.data.pad_pos hpad⟩
  have hm7 : 7 ≤ max mR 7 := le_max_right _ _
  have hK3 : (3 : ℝ) ≤ max Ks_R 3 := le_max_right _ _
  have hCR0 : 0 < CR := by linarith
  have hC0 : 0 ≤ C := hC.le
  obtain ⟨C₁, hC₁, c₂, hc₂, N_S, hSi⟩ := dps_pick_setup ζ hζ T pad Cf cf m₀ m₁ hpad K CR hK hCR
  obtain ⟨N_F, hFi⟩ := dp_far (max mR 7) hm7 (max Ks_R 3) Cs hK3 hCs.le T pad Cf cf m₀ m₁ hpad K CR hK hCR0
  obtain ⟨N_B, hBi⟩ := dp_countB T pad Cf cf m₀ m₁ hpad K CR hK hCR0 Cs hCs.le (max mR 7) hm7 (max Ks_R 3) hK3
  obtain ⟨N_L, hLi⟩ := dp_list Cs c₂ hCs.le hc₂ (max mR 7) m₀ hm7 (max Ks_R 3) hK3 T pad Cf cf m₁ hpad K CR hK
    hCR0 c₁_R Cs hCs.le
  obtain ⟨N_T, hTs⟩ := dp_short Cs c₂ hCs.le hc₂ (max mR 7) hm7 (max Ks_R 3) hK3 T pad Cf cf m₀ m₁ hpad K CR hK hCR0
  obtain ⟨N_A, hAi⟩ := dpfa_all c₂ CR C hc₂ hCR0 hC0 m'
  obtain ⟨N_M, hMi⟩ := dpfa_mrB
  obtain ⟨N_H1, hH1⟩ := dpo_log_pow 3 ((C₁ + 2) ^ 3 * Cs) (-(eP / 40000)) (by have := dps_eP_pos; linarith)
  obtain ⟨N_H2, hH2⟩ := dpo_pow_small (4 * Cs) (-(1 / 20000) * eP) (by have := dps_eP_pos; linarith)
  refine ⟨N_R + N_S + N_F + N_B + N_L + N_T + N_A + N_M + N_H1 + N_H2 + 3, ?_⟩
  intro f N hN hN2 D hζD hRd hSamp H hH n t hP
  have hNR : N_R ≤ N := by omega
  have hNS : N_S ≤ N := by omega
  have hNF : N_F ≤ N := by omega
  have hNB : N_B ≤ N := by omega
  have hNL : N_L ≤ N := by omega
  have hNT : N_T ≤ N := by omega
  have hNA : N_A ≤ N := by omega
  have hNM : N_M ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hLg : (1 : ℝ) ≤ logScale N := dpc_logScale_ge hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpN1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by unfold eta; norm_num)
  have hpN0 : 0 ≤ likelihoodScale N := by linarith
  have hk0 : 0 ≤ D.k := le_trans hpN0 hRd.k_low
  have hk1 : 1 ≤ D.k := le_trans hpN1 hRd.k_low
  have hD := hRd.physical
  have hβ := hD.beta
  have hSp : 0 < charge N / D.ε := by rw [dps_s2 D hN1]; exact dps_sc_pos hN2 _
  have hΛ : Λ₀_R * logScale N ^ mR ≤ Λ₀_R * logScale N ^ (max mR 7) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLg (le_max_left _ _)) hΛ_R.le
  have hSW : Entries.SampleTests D mR m₀ Ks_R c₁_R (Λ₀_R * logScale N ^ mR) Cs γ 𝒦_R ∅ :=
    cc_SampleTests_mono D hN1 hk0 (le_max_left mR 7) (le_max_left Ks_R 3) le_rfl hΛ
      (fun x hx => Finset.mem_union_left _ hx) (fun x hx => by simp at hx) hSamp
  have hreachN := (hRN f N hNR hN2 D hζD hRd hSW H hH n t hP).1
  have htD : t ≤ D.tf := hP.1.2.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  have hb1pos : 0 < dpFar_b1 N D.β := dps_sc_pos hN2 _
  have hb1le : dpFar_b1 N D.β ≤ sc eb N := dpfd_b1_le hN1 hβ
  set S := (Finset.univ.filter fun j => D.kind j ≠ Cls.secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D j ∧
    D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j) with hSdef
  have hwit : ∀ j ∈ S, ∃ u, u ∈ Icc 0 t ∧ u ≤ H.entry D j ∧ D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j := by
    intro j hj
    obtain ⟨-, -, u, hu, h1, h2⟩ := Finset.mem_filter.1 hj
    exact ⟨u, hu, h1, h2⟩
  choose! uw huw using hwit
  have hOS : ∀ j ∈ S, j ∉ D.O := by
    intro j hj h
    obtain ⟨hu, hue, hcond⟩ := huw j hj
    have hδ : 0 < D.δ₀ j := lt_of_lt_of_le (dps_sc_pos hN2 _) (dp_delta_ge hN1 D j)
    exact dpfd_notO D H hD hH j h hδ hu.1 hue hcond
  have hlab : ∀ j ∈ S, ∃ lg lf lU : ℕ, ∃ Pn : Finset (Fin N), ∃ τ : Fin N → ℝ,
      (lg : ℝ) ≤ C₁ * logScale N ∧ (lf : ℝ) ≤ C₁ * logScale N ∧ (lU : ℝ) ≤ C₁ * logScale N ∧
      DpPartners D H j (uw j) lg lf lU (dpFar_b1 N D.β)
        (c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * (charge N / D.ε))) Pn τ ∧
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N ∧ 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N := by
    intro j hj
    have hsec : D.kind j ≠ Cls.secondary := (Finset.mem_filter.1 hj).2.1
    obtain ⟨hu, hue, hcond⟩ := huw j hj
    have hjO := hOS j hj
    have hfar := hFi f N hNF hN2 D hRd H hH j (uw j) hsec hjO ⟨hu.1, hu.2.trans htD⟩ hue hSamp.visits
    obtain ⟨lg, lf, lU, h1, h2, h3, Pn, τ, h4, h5, h6⟩ :=
      hSi f N hNS hN2 D hζD hRd H hH n t hP j hsec (uw j) hu hue hcond (dpFar_b1 N D.β) hb1pos hb1le hfar
    exact ⟨lg, lf, lU, Pn, τ, h1, h2, h3, h4, h5, h6⟩
  choose! lg lf lU Pn τ hlab using hlab
  have hTmem : ∀ j ∈ S, (lg j, lf j, lU j) ∈ (Finset.range (⌈C₁ * logScale N⌉₊ + 1)) ×ˢ
      ((Finset.range (⌈C₁ * logScale N⌉₊ + 1)) ×ˢ (Finset.range (⌈C₁ * logScale N⌉₊ + 1))) := by
    intro j hj
    obtain ⟨h1, h2, h3, -⟩ := hlab j hj
    have hc : ∀ x : ℕ, (x : ℝ) ≤ C₁ * logScale N → x < ⌈C₁ * logScale N⌉₊ + 1 := by
      intro x hx
      have h4 : (x : ℝ) ≤ (⌈C₁ * logScale N⌉₊ : ℝ) := hx.trans (Nat.le_ceil _)
      have h5 : x ≤ ⌈C₁ * logScale N⌉₊ := by exact_mod_cast h4
      omega
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hc _ h1),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (hc _ h2), Finset.mem_range.2 (hc _ h3)⟩⟩
  have hsc0 : ∀ e : ℝ, 0 ≤ sc e N := fun e => Real.rpow_nonneg hNpos.le _
  have hq : Cs * sc (-(1 / 20000) * eP) N < 1 / 2 := by
    have h := hH2 N (by omega)
    have e : (4 * Cs) * (N : ℝ) ^ (-(1 / 20000) * eP) = 4 * (Cs * (N : ℝ) ^ (-(1 / 20000) * eP)) := by ring
    rw [e] at h
    show Cs * (N : ℝ) ^ (-(1 / 20000) * eP) < 1 / 2
    linarith
  have hbound : ∀ tt ∈ (Finset.range (⌈C₁ * logScale N⌉₊ + 1)) ×ˢ
      ((Finset.range (⌈C₁ * logScale N⌉₊ + 1)) ×ˢ (Finset.range (⌈C₁ * logScale N⌉₊ + 1))),
      ∀ R : Finset (Fin N), R ⊆ S → (∀ j ∈ R, (lg j, lf j, lU j) = tt) → (R.card : ℝ) ≤ D.k →
      (R.card : ℝ) ≤ D.k * (Cs * sc (-(1 / 20000) * eP) N) := by
    intro tt _ R hRS hRt hRk
    rcases R.eq_empty_or_nonempty with hRe | ⟨j0, hj0⟩
    · rw [hRe, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hk0 (mul_nonneg hCs.le (hsc0 _))
    obtain ⟨lg0, lf0, lU0⟩ := tt
    have hR3 : ∀ j ∈ R, lg j = lg0 ∧ lf j = lf0 ∧ lU j = lU0 := fun j hj => by
      have := hRt j hj
      simp only [Prod.mk.injEq] at this
      exact this
    have hfam : dp_Fam D H t lg0 lf0 lU0 (dpFar_b1 N D.β)
        (c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) / (logScale N ^ 2 * (charge N / D.ε))) R uw Pn τ := by
      refine { hkind := fun j hj => (Finset.mem_filter.1 (hRS hj)).2.1,
               hout := fun j hj => hOS j (hRS hj),
               htime := fun j hj => (huw j (hRS hj)).1,
               hentry := fun j hj => (huw j (hRS hj)).2.1,
               hpart := fun j hj => ?_ }
      obtain ⟨e1, e2, e3⟩ := hR3 j hj
      have h := (hlab j (hRS hj)).2.2.2.1
      rw [e1, e2, e3] at h
      exact h
    obtain ⟨e1, e2, e3⟩ := hR3 j0 hj0
    obtain ⟨-, -, -, hpart0, hlf0', hlg0'⟩ := hlab j0 (hRS hj0)
    rw [e1, e2, e3] at hpart0
    rw [e2] at hlf0'
    rw [e1] at hlg0'
    have hM0pos : 0 < c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) / (logScale N ^ 2 * (charge N / D.ε)) :=
      div_pos (mul_pos (mul_pos hc₂ (mul_pos (by positivity) (dps_sc_pos hN2 _)))
        (mul_pos (by positivity) (dps_sc_pos hN2 _)))
        (mul_pos (pow_pos (by linarith) 2) hSp)
    have hP' : DpPartners D H j0 (uw j0) lg0 lf0 lU0 (sc eb N)
        (c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) / (logScale N ^ 2 * (charge N / D.ε))) (Pn j0) (τ j0) :=
      { hpart0 with close := fun i hi => (hpart0.close i hi).trans hb1le }
    have hjO0 := hOS j0 (hRS hj0)
    have hsec0 : D.kind j0 ≠ Cls.secondary := (Finset.mem_filter.1 (hRS hj0)).2.1
    have hu0 := huw j0 (hRS hj0)
    have hD2raw := hTs f N hNT hN2 D hRd H hH j0 (uw j0) hsec0 hjO0 ⟨hu0.1.1, hu0.1.2.trans htD⟩ hu0.2.1
      lg0 lf0 lU0 _ (Pn j0) (τ j0) hlf0' hlg0' rfl hP' hSamp.visits
    have hD2ex := dp_two_of_window hP' (sc eH N * 2 ^ lg0 / ((2 ^ lf0) ^ 2 * (2 ^ lU0 * sc eU N) ^ 3))
      (div_nonneg (mul_nonneg (hsc0 _) (by positivity))
        (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by positivity) (hsc0 _)) 3)))
      hM0pos.le hD2raw
    have hD2_0 : (2 : ℝ) ^ lg0 ≤ 2 * ((2 : ℝ) ^ lf0) ^ 2 * ((2 : ℝ) ^ lU0 * sc eU N) ^ 3 :=
      dpfb_D2 hN2 hP' hM0pos ⟨hu0.1.1, hu0.1.2.trans htD⟩ hD.range.2 hD2ex
    have hU0 : (2 : ℝ) ^ lU0 * sc eU N ≤ 4 * logScale N ^ 2 := by
      have hcardpos : (0 : ℝ) < (Pn j0).card := lt_of_lt_of_le hM0pos hP'.card
      have hne : (Pn j0).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcardpos)
      obtain ⟨i0, hi0⟩ := hne
      have hdisp : H.Displaced D (τ j0 i0) i0 := (hP'.disp i0 hi0).1
      obtain ⟨-, hcur, -⟩ := hdisp
      have hi0O : i0 ∉ D.O := fun h => hcur (by unfold Entries.cur; exact Finset.mem_union_left _ h)
      have hsp := hP'.speed i0 hi0
      have hri := hRd.ref.speed i0 hi0O
      have hrj := hRd.ref.speed j0 hjO0
      have hnorm := norm_sub_le ((D.γ 0 i0).2) ((D.γ 0 j0).2)
      have hL2 : 0 ≤ logScale N ^ 2 := by positivity
      linarith [hsp.1, hri.1, hrj.1]
    have hS2 : charge N / D.ε = sc (D.β - 1) N := dps_s2 D hN1
    have hAall := hAi N hNA hN2 D.β hβ lf0 lg0 lU0 D.k
      (c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) / (logScale N ^ 2 * (charge N / D.ε)))
      (sc eH N * min 1 (2 ^ lg0 * (min 1 (2 ^ lU0 * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf0))
      (40 * 2 ^ lg0 * (max 1 (2 ^ lU0 * sc eU N)⁻¹) * sc (xiStar * eP) N * sc eb N)
      (sc eH N * 2 ^ lg0 / ((2 ^ lf0) ^ 2 * (2 ^ lU0 * sc eU N) ^ 3)) (charge N / D.ε)
      (dpfbXA C m' N D.k (2 ^ lf0))
      (dpfbXB N D.k (2 ^ lg0) (2 ^ lU0 * sc eU N) (charge N / D.ε))
      (dpfbXA C m' N D.k (2 ^ lf0) * (4 / (c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) /
        (logScale N ^ 2 * (charge N / D.ε)))) * Real.log (2 * N) + 2)
      (dpfbXB N D.k (2 ^ lg0) (2 ^ lU0 * sc eU N) (charge N / D.ε) *
        (4 / (c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) /
        (logScale N ^ 2 * (charge N / D.ε)))) * Real.log (2 * N) + 2)
      hRd.k_low hRd.k_up hU0 hlf0' hlg0' hS2 rfl rfl rfl rfl
    have hRk' := hRd.k_low
    have hRc := dpfe_triple hN2 N_M hNM hMi D.β hβ Cs D.k C m' hCs.le hRd.k_low hC0 lf0 lg0 lU0 R Pn
      (c₂ * (2 ^ lg0 * sc ed0 N) * (2 ^ lU0 * sc eU N) / (logScale N ^ 2 * (charge N / D.ε)))
      (sc eH N * min 1 (2 ^ lg0 * (min 1 (2 ^ lU0 * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf0))
      (40 * 2 ^ lg0 * (max 1 (2 ^ lU0 * sc eU N)⁻¹) * sc (xiStar * eP) N * sc eb N)
      (sc eH N * 2 ^ lg0 / ((2 ^ lf0) ^ 2 * (2 ^ lU0 * sc eU N) ^ 3)) (charge N / D.ε)
      hM0pos hS2 (fun _ => hlf0') (fun _ => hlg0') (fun _ => hD2_0)
      (fun _ hA' => dp_countA hN2 D hD H hH t ⟨ht0, htD⟩ C hC0 m' hreachN hk0 lg0 lf0 lU0
        (dpFar_b1 N D.β) _ R uw Pn τ hfam hlf0')
      (fun _ hB' h19 h6 => hBi f N hNB hN2 D hRd H hH hSamp.restart t ⟨ht0, htD⟩ lg0 lf0 lU0 R uw Pn τ _
        hlf0' hlg0' hfam hRk hB' hD2_0 _ rfl h19 h6)
      (fun _ n hn1 hn2 h1 h2 => hLi f N hNL hN2 D hRd H hH
        (hSamp.lists (1 / 10000) (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hSamp.visits
        lg0 lf0 lU0 (dpFar_b1 N D.β) _ n R uw Pn τ _ _ _ hb1le hn1 (dpfd_fam_t hfam htD) hlf0' hlg0' rfl hn2
        rfl rfl rfl h1 h2)
      (fun _ hA' => hAall.1 hA' rfl rfl)
      (fun _ hB' => hAall.2 hB' hD2_0 rfl rfl)
    have e : Cs * D.k * sc (-(1 / 20000) * eP) N = D.k * (Cs * sc (-(1 / 20000) * eP) N) := by ring
    rw [e] at hRc
    exact hRc
  have hcardS := dpfc_union S ((Finset.range (⌈C₁ * logScale N⌉₊ + 1)) ×ˢ
      ((Finset.range (⌈C₁ * logScale N⌉₊ + 1)) ×ˢ (Finset.range (⌈C₁ * logScale N⌉₊ + 1))))
    (fun j => (lg j, lf j, lU j)) hTmem D.k (Cs * sc (-(1 / 20000) * eP) N) hk1 hq hbound
  have hTc := dpfc_card_triples C₁ hC₁ (logScale N) hLg
  have hsplit : sc (-(1 / 20000) * eP) N = (N : ℝ) ^ (-(eP / 40000)) * (N : ℝ) ^ (-(eP / 40000)) := by
    unfold sc
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hY := hH1 N (by omega)
  have hX0 : 0 ≤ (N : ℝ) ^ (-(eP / 40000)) := Real.rpow_nonneg hNpos.le _
  have hnn : 0 ≤ D.k * (Cs * sc (-(1 / 20000) * eP) N) := mul_nonneg hk0 (mul_nonneg hCs.le (hsc0 _))
  have hstep := hcardS.trans (mul_le_mul_of_nonneg_right hTc hnn)
  rw [hsplit] at hstep
  calc (S.card : ℝ) ≤ _ := hstep
    _ = ((C₁ + 2) ^ 3 * Cs * logScale N ^ 3 * (N : ℝ) ^ (-(eP / 40000))) *
          (D.k * (N : ℝ) ^ (-(eP / 40000))) := by ring
    _ ≤ 1 * (D.k * (N : ℝ) ^ (-(eP / 40000))) := mul_le_mul_of_nonneg_right hY (mul_nonneg hk0 hX0)
    _ = (N : ℝ) ^ (-(eP / 40000)) * D.k := by ring

end ChaosF.Proofs

end
