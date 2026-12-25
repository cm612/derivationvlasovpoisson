module

public import ChaosF.Section3.Proofs.DpFam
public import ChaosF.Section3.Proofs.DpShort
public import ChaosF.Section3.Proofs.DpListA
public import ChaosF.Section3.Proofs.DpListB
public import ChaosF.Section3.Proofs.DpHyp
public import ChaosF.Section3.Proofs.RegRestart
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.DpListN2

/-! # Part F, Section 3: one short list of partners, `dp_list` (prefix `dp_`)

`dp_list`: for a family `dp_Fam` of recipients of one triple, with `n` at least the number of the greedy hitting set
(`dp_hs1`, the reached partners `(R.biUnion Pn)` counted by `dp_countA`), the recipients number at most
`Cs p P^{-κ}`, `κ = 1/10000`.

Assembly (proved here): `dp_two` gives the partner families `A₁ j, A₂ j`; the list is the cell tests `tst i l` of
the partners `i` (restart mark `dpla_mark`, start `l a`, width `y`, speed `4U`, cells of length `a`); `dpla_hit`
gives the hits of every recipient by a test of each of its partners; `dpl_core` (DpListB) concludes.
The numerical side conditions of `dpl_core` (`hBud`, `hKbud`, `hok`, `hbound`) are proved from the real-number
lemmas `dpn_*` (DpListN.lean, DpListN2.lean), with the eventual exponent inequalities `dpn_eventual`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

set_option maxHeartbeats 800000 in
theorem dp_list (Cs c₂ : ℝ) (hCs : 0 ≤ Cs) (hc₂ : 0 < c₂) (m m₀ : ℕ) (hm : 7 ≤ m) (K : ℝ) (hK3 : 3 ≤ K)
    (T pad Cf cf : ℝ) (m₁ : ℕ) (hpadpos : 0 < pad) (Kr CR : ℝ) (hKr : RegK T pad Cf cf Kr) (hCR : 0 < CR)
    (c₁ C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ Kr CR f → ∀ H : Entries N, H.IsHistory D →
      ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ K (1 / 10000) c₁ Cs →
      VisitOK D.φ D.t₀ (D.γ 0) D.O m K C →
      ∀ (lg lf lU : ℕ) (b' M n : ℝ) (R : Finset (Fin N)) (uj : Fin N → ℝ) (Pn : Fin N → Finset (Fin N))
        (τ : Fin N → Fin N → ℝ) (a y D2 : ℝ),
      b' ≤ sc eb N → 1 ≤ n → dp_Fam D H D.tf lg lf lU b' M R uj Pn τ →
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * (charge N / D.ε)) →
      ((R.biUnion Pn).card : ℝ) * (4 / M) * Real.log (2 * N) + 2 ≤ n →
      a = sc eH N * min 1 (2 ^ lg * (min 1 (2 ^ lU * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf) →
      y = 40 * 2 ^ lg * (max 1 (2 ^ lU * sc eU N)⁻¹) * sc (xiStar * eP) N * sc eb N →
      D2 = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) →
      n * (2 * sc eH N / a + 1) ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N →
      N * n ^ 2 * (4 * (2 ^ lU * sc eU N)) ^ 2 * y ^ 4 * (3 * sc eH N) * 4 / D2 ^ 2
        ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N →
      (R.card : ℝ) ≤ Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N := by
  obtain ⟨N₂, h2⟩ := dp_two C c₂ hC hc₂ m hm K hK3 T pad Cf cf m₀ m₁ hpadpos Kr CR hKr hCR
  obtain ⟨Nh, hh⟩ := dp_hyp_setup T pad Cf cf m₀ m₁ Kr CR hKr hCR
  obtain ⟨Nr, hr⟩ := rr_restart T pad Cf cf
  obtain ⟨Np, hpadN⟩ := mk_pad pad hpadpos
  obtain ⟨Ne, hev⟩ := dpn_eventual Cf
  refine ⟨N₂ + Nh + Nr + Np + Ne + 2, fun f N hN hN2 D hR H hH hLO hVO lg lf lU b' M n R uj Pn τ a y D2
    hb' hn1 hfam hU1 hU2 hM hn ha hy hD2 hQ1 hQ2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hC' := hR.data
  have hPh := hR.physical
  have hpad : D.tf < pad := lt_of_le_of_lt hPh.range.2 (hpadN N (by omega) hN2)
  have hrbD := hh f N (by omega) hN2 D hR H hH
  have hHr : 0 < sc eH N := dps_sc_pos hN2 _
  have hUr : 0 < sc eU N := dps_sc_pos hN2 _
  have hw1 : (1 : ℝ) ≤ 2 ^ lU := one_le_pow₀ (by norm_num)
  have hUpos : 0 < 2 ^ lU * sc eU N := mul_pos (by positivity) hUr
  -- the restart marks (horizon `s`), with the bound `N^7` of the mark
  have hmark : ∀ (i : Fin N) (s : ℝ), ∃ z : Phase,
      ((i ∉ D.O ∧ s ∈ Icc 0 D.tf ∧ s ≤ H.entry D i) → ref D.φ D.t₀ s z = D.γ s i) ∧ ‖z‖ ≤ (N : ℝ) ^ 7 := by
    intro i s
    by_cases hc : i ∉ D.O ∧ s ∈ Icc 0 D.tf ∧ s ≤ H.entry D i
    · obtain ⟨z, hz1, hz2, -⟩ := hr f hC' N (by omega) D hPh hpad H hH s
        (rb_Hyp_mono hrbD hc.2.1.2) hc.2.1.2 i hc.1 (hR.ref.speed i hc.1).2 hc.2.2 s ⟨hc.2.1.1, le_rfl⟩
      refine ⟨z, fun _ => hz1, ?_⟩
      linarith [dps_norm_sum z, hz2]
    · exact ⟨D.γ 0 i, fun h => absurd h hc, by
        have h7 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 7 := pow_le_pow_right₀ hNr (by norm_num)
        linarith [hR.box i]⟩
  choose zf hzfA hzfB using hmark
  -- the cell tests of the partners: restarted at `l a` from the mark `zf i (l a)`
  have hLpos : 0 < logScale N := by linarith [ro_logScale_ge hN2]
  have hinner : 0 < 2 ^ lg * (min 1 (2 ^ lU * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf :=
    div_pos (mul_pos (mul_pos (by positivity) (inv_pos.2 (lt_min one_pos hUpos))) (dps_sc_pos hN2 _))
      (by positivity)
  have ha_pos : 0 < a := by
    rw [ha]; exact mul_pos hHr (lt_min one_pos hinner)
  have haH : a ≤ sc eH N := by
    rw [ha]; exact mul_le_of_le_one_right hHr.le (min_le_left _ _)
  have hD2pos : 0 < D2 := by
    rw [hD2]
    exact div_pos (mul_pos hHr (by positivity)) (mul_pos (pow_pos (by positivity) _) (pow_pos hUpos _))
  have hpartner : ∀ j ∈ R, ∀ i ∈ Pn j, i ∉ D.O := fun j hj i hi hO =>
    ((dp_Fam.mono_b hfam hb').hpart j hj).disp i hi |>.1.2.1 (by unfold Entries.cur; exact Finset.mem_union_left _ hO)
  -- the two separated partner families of each recipient (`dp_two`)
  have hsplit : ∀ j : Fin N, ∃ A₁ A₂ : Finset (Fin N), (j ∈ R → A₁ ⊆ Pn j ∧ A₂ ⊆ Pn j ∧ M / 4 ≤ (A₁.card : ℝ) ∧
      M / 4 ≤ (A₂.card : ℝ) ∧ ∀ i₁ ∈ A₁, ∀ i₂ ∈ A₂, τ j i₁ + D2 ≤ τ j i₂) := by
    intro j
    by_cases hj : j ∈ R
    · obtain ⟨A₁, A₂, h1, h2, h3, h4, h5⟩ := h2 f N (by omega) hN2 D hR H hH j (uj j) (hfam.hkind j hj)
        (hfam.hout j hj) (hfam.htime j hj) (hfam.hentry j hj) lg lf lU M (Pn j) (τ j) hU1 hU2 hM
        ((dp_Fam.mono_b hfam hb').hpart j hj) hVO
      refine ⟨A₁, A₂, fun _ => ⟨h1, h2, h3, h4, ?_⟩⟩
      intro i₁ hi₁ i₂ hi₂
      rw [hD2]
      exact h5 i₁ hi₁ i₂ hi₂
    · exact ⟨∅, ∅, fun h => absurd h hj⟩
  choose A₁ A₂ hA using hsplit
  -- the list: cells of length `a` from `l a` (`l < Kn`), the tests restarted at the marks `zf i (l a)`
  have hKn_fl : ((⌊D.tf / a⌋₊ : ℕ) : ℝ) ≤ (max D.tf 0) / a + 0 := by
    have h1 : ⌊D.tf / a⌋₊ ≤ ⌊max D.tf 0 / a⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (le_max_left _ _) ha_pos.le)
    have h2 : ((⌊max D.tf 0 / a⌋₊ : ℕ) : ℝ) ≤ max D.tf 0 / a := Nat.floor_le (div_nonneg (le_max_right _ _) ha_pos.le)
    have h3 : ((⌊D.tf / a⌋₊ : ℕ) : ℝ) ≤ ((⌊max D.tf 0 / a⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hKa : ((⌊D.tf / a⌋₊ + 1 : ℕ) : ℝ) * a ≤ 3 * sc eH N := by
    have hmx : max D.tf 0 ≤ 2 * sc eH N := max_le hPh.range.2 (by linarith [hHr])
    push_cast
    have h1 : ((⌊D.tf / a⌋₊ : ℕ) : ℝ) * a ≤ max D.tf 0 := by
      have := mul_le_mul_of_nonneg_right hKn_fl ha_pos.le
      have e : (max D.tf 0 / a + 0) * a = max D.tf 0 := by rw [add_zero, div_mul_cancel₀ _ ha_pos.ne']
      linarith
    nlinarith [h1, haH, hmx]
  have hKn : ((⌊D.tf / a⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * sc eH N / a + 1 := by
    have hmx : max D.tf 0 ≤ 2 * sc eH N := max_le hPh.range.2 (by linarith [hHr])
    push_cast
    have h1 : ((⌊D.tf / a⌋₊ : ℕ) : ℝ) ≤ 2 * sc eH N / a := by
      have := hKn_fl
      have h2 : max D.tf 0 / a ≤ 2 * sc eH N / a := div_le_div_of_nonneg_right hmx ha_pos.le
      linarith
    linarith
  -- the eventual inequalities and the scale facts (`dpn_*`)
  obtain ⟨F1, F2, F3, F4, F5, F6, F7a, F7b, F8, F9⟩ := hev N (by omega)
  have hPf1 : (1 : ℝ) ≤ 2 ^ lf := one_le_pow₀ (by norm_num)
  have hPg1 : (1 : ℝ) ≤ 2 ^ lg := one_le_pow₀ (by norm_num)
  have hPξ1 : (1 : ℝ) ≤ sc (xiStar * eP) N :=
    dpn_ge_one (by omega) (by unfold xiStar; have := dp_eP_pos; nlinarith)
  have hPfle : (2 : ℝ) ^ lf ≤ sc (EStar * eP) N := dpn_lvl hN2 hU1
  have hPgle : (2 : ℝ) ^ lg ≤ sc (EStar * eP) N := dpn_lvl hN2 hU2
  have hb0 : 0 < sc eb N := dps_sc_pos hN2 _
  have hd0 : 0 < sc ed0 N := dps_sc_pos hN2 _
  have hPξ0 : 0 ≤ sc (xiStar * eP) N := by linarith
  have hUge : sc eU N ≤ 2 ^ lU * sc eU N := le_mul_of_one_le_left hUr.le hw1
  have hdH : sc ed0 N * sc eH N ≤ sc eb N / 100 := by
    rw [dpn_prod (by omega : 1 ≤ N) ed0 eH]
    linarith [F1]
  have hUle : 2 ^ lU * sc eU N ≤ sc (1 / 10) N :=
    dpn_Ubd hN2 hPf1 hPg1 hPξ1 hb0 rfl hHr rfl hUpos hn1 hy hD2 hQ2
  -- the partner levels (`dp_Fam`, `DpPartners`) of the tests of `j` and `i`
  have hbase : ∀ j ∈ R, ∀ i ∈ Pn j,
      H.eHat D (τ j i) i ≤ 12 * 2 ^ lf * sc ed0 N ∧
      D.δ₀ i + H.Amax D (τ j i) i ≤ 4 * 2 ^ lf * sc ed0 N ∧
      D.δ₀ j + H.Amax D (τ j i) j ≤ 4 * 2 ^ lg * sc ed0 N ∧
      0 ≤ τ j i ∧ τ j i ≤ 2 * sc eH N := by
    intro j hj i hi
    have hP := (dp_Fam.mono_b hfam hb').hpart j hj
    have hdisp := (hP.disp i hi).1
    have hk : D.kind i ≠ Cls.secondary := hdisp.1
    have hlev := hP.level i hi
    have hown := hP.own
    have hτ := hP.time i hi
    have hτtf : τ j i ≤ D.tf := hτ.2.trans (hfam.htime j hj).2
    have hAm : H.Amax D (τ j i) j ≤ H.Amax D (uj j) j :=
      rh_Amax_mono D hPh hN2 H hH hτ.1 hτ.2 (hfam.htime j hj).2 j
    have hl2 := hlev.2
    rw [pow_succ] at hl2
    have hg2 := hown.2
    rw [pow_succ] at hg2
    have hmj1 : D.δ₀ j ≤ max (D.δ₀ j) (H.Amax D (uj j) j) := le_max_left _ _
    have hmj2 : H.Amax D (uj j) j ≤ max (D.δ₀ j) (H.Amax D (uj j) j) := le_max_right _ _
    refine ⟨?_, ?_, ?_, hτ.1, hτtf.trans hPh.range.2⟩
    · unfold Entries.eHat; rw [if_neg hk]
      linarith [hdisp.2.2, hlev.1, hl2]
    · linarith [hdisp.2.2, hl2]
    · linarith [hAm, hmj1, hmj2, hg2]
  have hBud : ∀ j ∈ R, ∀ i ∈ Pn j, 3 * H.eHat D (τ j i) i * a + sc eb N
      + 6 * sc eH N * (D.δ₀ j + H.Amax D (τ j i) j) ≤ y := by
    intro j hj i hi
    obtain ⟨hE, -, hX, -, -⟩ := hbase j hj i hi
    exact dpn_bud hN2 hPf1 hPg1 hPξ1 hHr.le hUpos ha_pos.le hE hX (by positivity) hb0.le ha hy hdH
  have hKbud : ∀ j ∈ R, ∀ i ∈ Pn j, 3 * H.eHat D (τ j i) i + (2 * (2 ^ lU * sc eU N) + 2 * (Cf * τ j i)
      + 3 * (D.δ₀ i + H.Amax D (τ j i) i) + 3 * (D.δ₀ j + H.Amax D (τ j i) j)) + 3 * (D.δ₀ j + H.Amax D (τ j i) j)
      ≤ K * (4 * (2 ^ lU * sc eU N)) := by
    intro j hj i hi
    obtain ⟨hE, hXi, hXj, hτ0, hτ2⟩ := hbase j hj i hi
    have hW : 72 * sc (eD EStar) N ≤ 2 ^ lU * sc eU N := by
      unfold eD; linarith [F2, hUge]
    have hCf : 4 * |Cf| * sc eH N ≤ 2 ^ lU * sc eU N := by linarith [F3, hUge]
    exact dpn_kbud hN2 (by positivity) (by positivity) (dps_sc_pos hN2 _).le hUpos hK3 hτ0 hτ2 hE hXi hXj
      hU1 hU2 hW hCf
  -- the partner tests
  have hzmod : ∀ i s, ‖zf i s‖ ≤ (N : ℝ) ^ m := fun i s => (hzfB i s).trans (pow_le_pow_right₀ hNr hm)
  have hpart : ∀ j ∈ R, ∀ i ∈ Pn j, ∃ l ∈ range (⌊D.tf / a⌋₊ + 1), ((dphTest D.φ D.t₀ (zf i ((l:ℝ) * a))
      ((l:ℝ) * a) a y (4 * (2 ^ lU * sc eU N))).Hit D.φ D.t₀ K (τ j i) (D.γ 0 j)) := by
    intro j hj i hi
    have hP := (dp_Fam.mono_b hfam hb').hpart j hj
    have hτ := hP.time i hi
    have hτtf : τ j i ≤ D.tf := hτ.2.trans (hfam.htime j hj).2
    have hτ0 : 0 ≤ τ j i := hτ.1
    have hie : τ j i ≤ H.entry D i := dps_le_entry D H (τ j i) hτtf i (hP.disp i hi).1.2.1
    have hiO := hpartner j hj i hi
    have hk : D.kind i ≠ Cls.secondary := (hP.disp i hi).1.1
    have hla0 : 0 ≤ ((⌊τ j i / a⌋₊ : ℕ) : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha_pos.le
    have hlτ : ((⌊τ j i / a⌋₊ : ℕ) : ℝ) * a ≤ τ j i :=
      (le_div_iff₀ ha_pos).1 (Nat.floor_le (div_nonneg hτ0 ha_pos.le))
    have hτl : τ j i ≤ ((⌊τ j i / a⌋₊ : ℕ) : ℝ) * a + a := by
      have h := (div_lt_iff₀ ha_pos).1 (Nat.lt_floor_add_one (τ j i / a))
      linarith
    refine ⟨⌊τ j i / a⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right hτtf ha_pos.le)
    · set la : ℝ := ((⌊τ j i / a⌋₊ : ℕ) : ℝ) * a with hla_def
      have hla_mem : la ∈ Icc 0 D.tf := ⟨hla0, hlτ.trans hτtf⟩
      have hzfl := hzfA i la ⟨hiO, hla_mem, hlτ.trans hie⟩
      obtain ⟨zτ, hzτ1, -, hzτb⟩ := hr f hC' N (by omega) D hPh hpad H hH (τ j i)
        (rb_Hyp_mono hrbD hτtf) hτtf i hiO (hR.ref.speed i hiO).2 hie la ⟨hla0, hlτ⟩
      have hzeq : zf i la = zτ := dpla_ref_inj D hPh hpad hla_mem (hzfl.trans hzτ1.symm)
      have hb := hzτb (τ j i) ⟨hlτ, le_rfl⟩
      have heH0 : 0 ≤ H.eHat D (τ j i) i := by
        unfold Entries.eHat; rw [if_neg hk]
        linarith [dps_delta_nonneg hN2 D i, rh_Amax_nonneg D hPh H hH hτ0 i]
      have hzf1 : ‖(D.γ (τ j i) i).1 - (ref D.φ D.t₀ (τ j i) (zf i la)).1‖ ≤ 3 * H.eHat D (τ j i) i * a := by
        rw [hzeq]
        have h1 := hb.2
        have h2 : 3 * H.eHat D (τ j i) i * (τ j i - la) ≤ 3 * H.eHat D (τ j i) i * a :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have hzf2 : ‖(D.γ (τ j i) i).2 - (ref D.φ D.t₀ (τ j i) (zf i la)).2‖ ≤ 3 * H.eHat D (τ j i) i := by
        rw [hzeq]; exact hb.1
      have hvel : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * (2 ^ lU * sc eU N) := by
        have h := (hP.speed i hi).2
        rw [pow_succ] at h
        linarith
      exact dpla_hit hC' D hPh hpad hN2 H hH hrbD i j (τ j i) la a y (4 * (2 ^ lU * sc eU N)) K
        (2 * (2 ^ lU * sc eU N)) (zf i la) hτ0 hτtf hlτ hτl (hP.disp i hi).1 (hτ.2.trans (hfam.hentry j hj))
        (hfam.hkind j hj) (hP.close i hi) hvel hzf1 hzf2 (hBud j hj i hi) (hKbud j hj i hi)
  -- the common bounds of the tests (`dpn_mesh`, `dpn_yle`, `dpn_ratio`, `dpn_hbound`)
  have hG7h := dpn_three hN2 hPgle (le_refl (sc (xiStar * eP) N)) (le_refl (sc eb N)) (by positivity)
    hPξ0 hb0.le
  have hG7b : 10 * (2 ^ lg * sc (xiStar * eP) N * sc eb N) ≤ sc eH N := by
    linarith [mul_le_mul_of_nonneg_left hG7h (by norm_num : (0 : ℝ) ≤ 10), F7b]
  have hG7a : 10 * (2 ^ lg * sc (xiStar * eP) N * sc eb N) ≤ sc eH N * (2 ^ lU * sc eU N) ^ 2 := by
    have hsplit : sc (eH + 2 * eU) N = sc eH N * sc (2 * eU) N := (dpn_prod (by omega) eH (2 * eU)).symm
    have hs2 : sc (2 * eU) N = sc eU N * sc eU N := by
      rw [dpn_prod (by omega : 1 ≤ N)]; congr 1; ring
    have hsq : sc (2 * eU) N ≤ (2 ^ lU * sc eU N) ^ 2 := by
      rw [hs2, sq]; exact mul_le_mul hUge hUge (dps_sc_pos hN2 _).le hUpos.le
    have hm2 : sc eH N * sc (2 * eU) N ≤ sc eH N * (2 ^ lU * sc eU N) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (dps_sc_pos hN2 _).le
    linarith [mul_le_mul_of_nonneg_left hG7h (by norm_num : (0 : ℝ) ≤ 10), F7a, hsplit, hm2]
  have hG8 : 10 * (2 ^ lf * sc eb N) ≤ sc eH N * (2 ^ lU * sc eU N) := by
    have h := dpn_two hN2 hPfle (le_refl (sc eb N)) (by positivity) hb0.le
    have hsplit : sc (eH + eU) N = sc eH N * sc eU N := (dpn_prod (by omega) eH eU).symm
    have hm : sc eH N * sc eU N ≤ sc eH N * (2 ^ lU * sc eU N) :=
      mul_le_mul_of_nonneg_left hUge (dps_sc_pos hN2 _).le
    linarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 10), F8, hsplit, hm]
  have hmesh : y / (4 * (2 ^ lU * sc eU N)) ≤ a :=
    dpn_mesh hPf1 hPg1 hPξ1 hb0.le hHr.le hUpos ha hy hG7b hG7a hG8
  have hyle : y ≤ 1 := dpn_yle hN2 hPg1 hPgle hPξ1 rfl rfl hUpos hUge hy F6
  have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hyb : sc eb N ≤ y := by
    have h1 : (1 : ℝ) ≤ 2 ^ lg * max 1 (2 ^ lU * sc eU N)⁻¹ :=
      one_le_mul_of_one_le_of_one_le hPg1 (le_max_left _ _)
    have hQ : (1 : ℝ) ≤ 2 ^ lg * max 1 (2 ^ lU * sc eU N)⁻¹ * sc (xiStar * eP) N :=
      one_le_mul_of_one_le_of_one_le h1 hPξ1
    have hb1 : sc eb N ≤ 2 ^ lg * max 1 (2 ^ lU * sc eU N)⁻¹ * sc (xiStar * eP) N * sc eb N :=
      le_mul_of_one_le_left hb0.le hQ
    have e : y = 40 * (2 ^ lg * max 1 (2 ^ lU * sc eU N)⁻¹ * sc (xiStar * eP) N * sc eb N) := by
      rw [hy]; ring
    rw [e]; linarith only [hb1, hb0]
  have hsm_b : sc (-(m : ℝ)) N ≤ sc eb N :=
    dps_sc_mono hN1 (by linarith [dpo_exp_8.2.2.2.1])
  have hsm_U : sc (-(m : ℝ)) N ≤ sc eU N :=
    dps_sc_mono hN1 (by linarith [dpo_exp_8.2.2.2.2])
  have hUm : 4 * (2 ^ lU * sc eU N) ≤ (N : ℝ) ^ m := by
    have h4 : 4 * (2 ^ lU * sc eU N) ≤ sc 1 N := by linarith [F9, hUle]
    have hs1 : sc (1 : ℝ) N = N := by unfold sc; exact Real.rpow_one _
    calc 4 * (2 ^ lU * sc eU N) ≤ sc 1 N := h4
      _ = N := hs1
      _ ≤ (N : ℝ) ^ m := le_self_pow₀ hNr (by omega)
  have hAq : 1 ≤ 2 ^ lU * sc eU N → 80 * (2 ^ lf * ((2 ^ lU * sc eU N) ^ 2 * 2 ^ lf
      * sc (xiStar * eP) N * sc eb N)) ≤ sc eH N := by
    intro h1
    have hZ := dpn_N0 hN2 hPf1 hPg1 hPξ1 hb0 hHr rfl h1 hn1 hy hD2 hQ2
    have hZnn : 0 ≤ (2 ^ lU * sc eU N) ^ 2 * 2 ^ lf * sc (xiStar * eP) N * sc eb N :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hPξ0) hb0.le
    have h2 := dpn_two hN2 hPfle hZ (by positivity) hZnn
    linarith [F4, h2]
  have hB' : 80 * (2 ^ lf * 2 ^ lf * sc (xiStar * eP) N * sc eb N) ≤ sc eH N := by
    have h := dpn_four hN2 hPfle hPfle (le_refl (sc (xiStar * eP) N)) (le_refl (sc eb N))
      (by positivity) (by positivity) hPξ0 hb0.le
    linarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 80), F5]
  have hratio : y / (4 * (2 ^ lU * sc eU N)) ≤ D2 / 8 :=
    dpn_ratio hPf1 hPg1 hPξ1 hb0 hHr hUpos hy hD2 hAq hB'
  have hbound : (N : ℝ) ^ (-(m : ℝ)) ≤ D2 :=
    dpn_hbound hN2 m hm hPf1 hPfle hPg1 rfl hUpos hUle hD2

  -- the tests are `Ok`, with the width and mesh bounds
  have hok : ∀ i ∈ R.biUnion Pn, ∀ l ∈ range (⌊D.tf / a⌋₊ + 1),
      (dphTest D.φ D.t₀ (zf i ((l:ℝ) * a)) ((l:ℝ) * a) a y (4 * (2 ^ lU * sc eU N))).Ok D.φ D.t₀ N m ∧
      y / (4 * (2 ^ lU * sc eU N)) ≤ D2 / 8 := by
    intro i _ l hl
    have hl1 : l ≤ ⌊D.tf / a⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hl' : ((l : ℕ) : ℝ) + 1 ≤ ((⌊D.tf / a⌋₊ + 1 : ℕ) : ℝ) := by
      have : l + 1 ≤ ⌊D.tf / a⌋₊ + 1 := Nat.succ_le_succ hl1
      exact_mod_cast this
    have hslab : 0 ≤ (l:ℝ) * a ∧ (l:ℝ) * a + a ≤ 3 * sc eH N := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) ha_pos.le, ?_⟩
      have h1 := mul_le_mul_of_nonneg_right hl' ha_pos.le
      have e : ((l:ℝ) + 1) * a = (l:ℝ) * a + a := by ring
      linarith
    exact ⟨dph_ok D.φ D.t₀ N m _ _ _ _ _ (hzmod _ _) hslab hmesh
      ⟨le_trans hsm_b hyb, le_trans hyle (one_le_pow₀ hNr)⟩
      ⟨le_trans hsm_U (le_trans hUge (by linarith [hUpos])), hUm⟩, hratio⟩
  have hMpos : 0 < M := by
    have hs2 : 0 < charge N / D.ε := by rw [dps_s2 D hN1]; exact dps_sc_pos hN2 _
    rw [hM]
    exact div_pos (mul_pos (mul_pos hc₂ (mul_pos (by positivity) (dps_sc_pos hN2 _))) hUpos)
      (mul_pos (pow_pos hLpos 2) hs2)
  have hQdef : likelihoodScale N * sc (-(2 / 10000) * eP) N
      = likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N := by
    rw [show -(2 * (1 / 10000 : ℝ)) * eP = -(2 / 10000) * eP by ring]
  exact dpl_core D.φ D.t₀ K Cs (1 / 10000) c₁ m m₀ (D.γ 0) D.O hLO hN2 R (fun j hj => hfam.hout j hj) Pn A₁ A₂ τ
    M n a y (4 * (2 ^ lU * sc eU N)) D2 (sc eH N) (likelihoodScale N * sc (-(2 / 10000) * eP) N)
    (⌊D.tf / a⌋₊ + 1) (fun i l => dphTest D.φ D.t₀ (zf i ((l:ℝ) * a)) ((l:ℝ) * a) a y (4 * (2 ^ lU * sc eU N)))
    hMpos ha_pos (by linarith) hD2pos (fun j hj => (hA j hj).1) (fun j hj => (hA j hj).2.1)
    (fun j hj => (hA j hj).2.2.1) (fun j hj => (hA j hj).2.2.2.1)
    (fun j hj i₁ hi₁ i₂ hi₂ => (hA j hj).2.2.2.2 i₁ hi₁ i₂ hi₂) hn (fun i _ l _ => ⟨rfl, rfl, rfl, rfl⟩)
    hok hbound hpart hKn hKa hQ1 hQ2 hQdef
end ChaosF.Proofs

end
