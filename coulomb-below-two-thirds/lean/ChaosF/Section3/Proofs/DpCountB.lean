module

public import ChaosF.Section3.Proofs.DpFam
public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpNum
public import ChaosF.Section3.Proofs.DpSetup
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.DpCountB1
public import ChaosF.Section3.Proofs.DpCountB2
public import ChaosF.Section3.Proofs.DpCountB3
public import ChaosF.Section3.Proofs.DpCountB4
public import ChaosF.Section3.Proofs.DpHyp
public import ChaosF.Section3.Proofs.RegRestart
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.DpFarCount

/-! # Part F, Section 3: the recipients of a triple with restarted tests, `dp_countB` (prefix `dpb_`)

`dp_countB` (case B: `P^f P^g min(1,U) ≤ P^ξ`): the partners `Pn j` (`j ∈ R`) of a family `dp_Fam` with
distance bound `b₁ = sc(eb - rr)` number at most `k · mr · sc(-(ζ₀/2) eP)`, where `mr = P^g d₀ min(1,U)/s₂`.
Choose a grid exponent `x ∈ 𝒵₀` with `sc(x eP) ≤ mr · sc(-ζ₀ eP) ≤ sc((x+ζ₀/2) eP)` (`dpb_grid`); the
cells of length `h' = sc(eH - x eP)` restart the recipients at the grid times `l h'`; each partner is hit by the
test of its recipient in the cell containing its time (`dpb_hit`); the one-list bound `OneListOK` counts the labels
hit in each cell (`dpb_cell`); the cells cover `[0, 2 Hs]` (`dpb_cover`). The restart hypothesis is the field
`SampleTests.restart` of `MixedDefs.lean`, written out here so that this file does not import `MixedDefs`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

lemma dpb_sc_le_one {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he : e ≤ 0) : sc e N ≤ 1 := by
  have := dps_sc_mono hN he
  rwa [show sc 0 N = 1 by unfold sc; simp] at this

set_option maxHeartbeats 800000 in
/-- `dp_countB`, case B. The hypotheses `hm1 hm2` (`P^{19/10} ≤ mr ≤ P^6`) are supplied by the caller. -/
theorem dp_countB (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad) (Kr CR : ℝ)
    (hKr : RegK T pad Cf cf Kr) (hCR : 0 < CR) (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : 7 ≤ m)
    (K : ℝ) (hK3 : 3 ≤ K) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ Kr CR f → ∀ H : Entries N, H.IsHistory D →
      (∀ x ∈ dpbZ0, ∀ l : ℕ, l * sc (eH - x * eP) N ≤ D.tf →
        OneListOK D.φ (D.t₀ + l * sc (eH - x * eP) N) D.k (D.γ (l * sc (eH - x * eP) N)) m K C) →
      ∀ (t : ℝ) (ht : t ∈ Icc 0 D.tf) (lg lf lU : ℕ) (R : Finset (Fin N)) (uj : Fin N → ℝ)
        (Pn : Fin N → Finset (Fin N)) (τ : Fin N → Fin N → ℝ) (M : ℝ),
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      dp_Fam D H t lg lf lU (sc (eb - (ed0 - 2 * es D.β)) N) M R uj Pn τ →
      (R.card : ℝ) ≤ D.k →
      (2 : ℝ) ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      (2 : ℝ) ^ lg ≤ 2 * (2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3 →
      ∀ mr : ℝ, mr = 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / (charge N / D.ε) →
      sc (19 / 10 * eP) N ≤ mr → mr ≤ sc (6 * eP) N →
      ((R.biUnion Pn).card : ℝ) ≤ D.k * mr * max 1 (2 ^ lU * sc eU N) * sc (-(1 / 2000) * eP) N := by
  obtain ⟨N1, h1⟩ := dpo_log_pow 4 (6 * C) (-(1 / 2000) * eP) (by linarith [dps_eP_pos])
  obtain ⟨Nh, hh⟩ := dp_hyp_setup T pad Cf cf m₀ m₁ Kr CR hKr hCR
  obtain ⟨Nr, hr⟩ := rr_restart T pad Cf cf
  obtain ⟨Np, hpadN⟩ := mk_pad pad hpadpos
  obtain ⟨N3, hcore⟩ := dpb3_final
  obtain ⟨N96, h96⟩ := dpo_pow_small 96 (eD EStar - eU) (by unfold eD ed0 eP eU eta EStar; norm_num)
  obtain ⟨N4, h4⟩ := dpo_pow_small (4 * max Cf 0) (eH - eU) (by unfold eH eU eta; norm_num)
  obtain ⟨N16, h16⟩ := dpo_pow_small 16 eH (by unfold eH eta; norm_num)
  refine ⟨N1 + Nh + Nr + Np + N3 + N96 + N4 + N16 + 3, fun f N hN hN2 D hR H hH hS t ht lg lf lU R uj Pn τ M
    hU1 hU2 hF hRk hcase hD2 mr hmr hm1 hm2 => ?_⟩
  have hN1' : N1 ≤ N := by omega
  have hNh' : Nh ≤ N := by omega
  have hNr' : Nr ≤ N := by omega
  have hNp' : Np ≤ N := by omega
  have hN3' : N3 ≤ N := by omega
  have hN96 : N96 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hN16 : N16 ≤ N := by omega
  have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hNr1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1s : 1 ≤ N := by omega
  have hL4 : 6 * C * logScale N ^ 4 * sc (-(1 / 2000) * eP) N ≤ 1 := h1 N hN1'
  have hPh := hR.physical
  have hC' := hR.data
  have hpadD : D.tf < pad := lt_of_le_of_lt hPh.range.2 (hpadN N hNp' hN2)
  have hyp : rb_Hyp D H D.tf := hh f N hNh' hN2 D hR H hH
  have hβ := (show 7 / 10 ≤ D.β ∧ D.β ≤ 739 / 1000 from hPh.beta)
  have hk0 : 0 ≤ (D.k : ℝ) := le_trans (Nat.cast_nonneg _) hRk
  have hHs : 0 < sc eH N := dps_sc_pos hN2 _
  have hd0 : 0 < sc ed0 N := dps_sc_pos hN2 _
  have hb1pos : 0 < sc (eb - (ed0 - 2 * es D.β)) N := dps_sc_pos hN2 _
  have hUs : 0 < sc eU N := dps_sc_pos hN2 _
  have hsc0 : sc 0 N = 1 := by unfold sc; simp
  have hDtf : D.tf ≤ 2 * sc eH N := hPh.range.2
  have hN3n : 3 ≤ N := by omega
  have hLpos : 0 ≤ C * logScale N ^ 4 := mul_nonneg hC (pow_nonneg (by linarith [dps_logScale_ge hN3n]) 4)
  have hHs8 : 16 * sc eH N ≤ 1 := h16 N hN16
  -- the grid, the cell length and the number of cells
  obtain ⟨x, hxZ, hx1, hx2⟩ := dpb_grid hN2 mr hm1 hm2
  have hx0 : 0 ≤ x := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxZ
    positivity
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = sc (eH - x * eP) N := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = sc (x * eP) N := ⟨_, rfl⟩
  have hxe0 : 0 ≤ x * eP := mul_nonneg hx0 dps_eP_pos.le
  have hp1 : 1 ≤ p := by
    have := dps_sc_mono hN1s hxe0
    rw [hsc0] at this
    rw [hp]; exact this
  have hhp : h' * p = sc eH N := by
    rw [hh', hp, ← dps_sc_add' hN1s]; congr 1; ring
  have hh'le : h' ≤ sc eH N := by
    rw [hh']; apply dps_sc_mono hN1s; linarith
  have hh'pos : 0 < h' := by rw [hh']; exact dps_sc_pos hN2 _
  have hh'le1 : h' ≤ 1 := hh'le.trans (by linarith)
  -- the widths and speeds
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 ^ lU * sc eU N := ⟨_, rfl⟩
  have hUlb : sc eU N ≤ U := by
    rw [hU]; exact le_mul_of_one_le_left hUs.le (one_le_pow₀ (by norm_num))
  have hUpos : 0 < U := lt_of_lt_of_le hUs hUlb
  obtain ⟨F, hF'⟩ : ∃ F : ℝ, F = max (2 ^ lf : ℝ) (2 ^ lg) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF']; exact le_max_of_le_left (by positivity)
  have hFd : F * sc ed0 N ≤ sc (eD EStar) N := by
    rw [hF']
    rcases le_total ((2 : ℝ) ^ lf) (2 ^ lg) with h | h
    · rw [max_eq_right h]; exact hU2
    · rw [max_eq_left h]; exact hU1
  have hFd1 : F * sc ed0 N ≤ 1 := hFd.trans (dpb_sc_le_one hN1s (by unfold eD EStar ed0 eP eta; norm_num))
  have hq1 : 96 * (F * sc ed0 N) ≤ sc eU N := by
    have hsplit : sc (eD EStar) N = sc (eD EStar - eU) N * sc eU N := by
      rw [← dps_sc_add' hN1s]; congr 1; ring
    have h96' : 96 * sc (eD EStar - eU) N ≤ 1 := h96 N hN96
    have := mul_le_mul_of_nonneg_right h96' hUs.le
    have hFd' : 96 * (F * sc ed0 N) ≤ 96 * sc (eD EStar) N := by linarith
    linarith [this, hFd', hsplit]
  have hq2 : 4 * max Cf 0 * sc eH N ≤ sc eU N := by
    have hsplit : sc eH N = sc (eH - eU) N * sc eU N := by
      rw [← dps_sc_add' hN1s]; congr 1; ring
    have h4' : 4 * max Cf 0 * sc (eH - eU) N ≤ 1 := h4 N hN4
    have := mul_le_mul_of_nonneg_right h4' hUs.le
    rw [hsplit]; linarith [this]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 80 * F * h' * sc ed0 N + 2 * sc (eb - (ed0 - 2 * es D.β)) N := ⟨_, rfl⟩
  obtain ⟨U4, hU4⟩ : ∃ U4 : ℝ, U4 = 4 * U := ⟨_, rfl⟩
  have hU4pos : 0 < U4 := by rw [hU4]; linarith
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = h' * B ^ 2 * U4 * min 1 (U4 ^ 3) := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q : ℝ, Q = 12 * F * sc ed0 N := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G : ℝ, G = 4 * max Cf 0 * sc eH N := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ']; exact mul_nonneg (mul_nonneg (by norm_num) hF0) hd0.le
  have hG0 : 0 ≤ G := by rw [hG']; exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hHs.le
  -- the numerical inputs of the cells (`dpb3_final`)
  obtain ⟨hb1le, hYU⟩ := hcore N hN3' hN2 D.β lf lg lU x mr h' F (sc ed0 N) (sc (eb - (ed0 - 2 * es D.β)) N)
    B (sc eH N) hβ.1 hβ.2 hx0 hU1 hU2 hcase hmr hm1 hm2 hx1 hx2 hh' hF' rfl rfl rfl hB
  rw [← hU, ← hU4] at hYU
  have hBmesh : B ≤ U4 * h' := by
    have e1 := mul_le_mul_of_nonneg_right (show 40 * (F * sc ed0 N) ≤ U by linarith [hq1, hUlb, mul_nonneg hF0 hd0.le]) hh'pos.le
    have e2 := mul_le_mul_of_nonneg_right hUlb hh'pos.le
    rw [hB, hU4]; linarith [hb1le, e1, e2]
  have hmesh : B / U4 ≤ h' := by rw [div_le_iff₀ hU4pos]; linarith [hBmesh]
  -- the bounds of `B` and `U4` for `dpb_ok_cell`
  have hBlo : (N : ℝ) ^ (-(m : ℝ)) ≤ B := by
    have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
    have he : sc (-(m : ℝ)) N ≤ sc (eb - (ed0 - 2 * es D.β)) N := by
      apply dps_sc_mono hN1s; unfold es eb ed0 eta; linarith [hβ.1, hβ.2]
    have hF2 : 0 ≤ 80 * F * h' * sc ed0 N := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF0) hh'pos.le) hd0.le
    show sc (-(m : ℝ)) N ≤ B
    linarith
  have hBhi : B ≤ (N : ℝ) ^ m := by
    have hFdh : F * sc ed0 N * h' ≤ 1 * 1 := mul_le_mul hFd1 hh'le1 hh'pos.le zero_le_one
    have hb1one : sc (eb - (ed0 - 2 * es D.β)) N ≤ 1 := by
      have := dpb_sc_le_one hN1s (show eb - (ed0 - 2 * es D.β) ≤ 0 by unfold es eb ed0 eta; linarith [hβ.1, hβ.2])
      exact this
    have hm7 : (7 : ℕ) ≤ m := hm
    have hNm : (3 : ℝ) ^ 7 ≤ (N : ℝ) ^ m := by
      calc (3 : ℝ) ^ 7 ≤ (N : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hN3R 7
        _ ≤ (N : ℝ) ^ m := pow_le_pow_right₀ hNr1 hm7
    rw [hB]; linarith [hFdh, hb1one, hNm]
  have hNm8 : 8 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ m := by
    have h5 : (3 : ℝ) ^ 5 ≤ (N : ℝ) ^ (m - 2) :=
      calc (3 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hN3R 5
        _ ≤ (N : ℝ) ^ (m - 2) := pow_le_pow_right₀ hNr1 (by omega)
    have h8 : (8 : ℝ) ≤ (N : ℝ) ^ (m - 2) := by norm_num at h5; linarith
    have h6 : (N : ℝ) ^ m = (N : ℝ) ^ 2 * (N : ℝ) ^ (m - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [h6]; linarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg (N : ℝ))]
  -- the speed of a partner pair is at most `2 N²`, so `U4 ≤ N^m` whenever a recipient has a partner
  have hUup : ∀ j ∈ R, ∀ i ∈ Pn j, U4 ≤ (N : ℝ) ^ m := by
    intro j hj i hi
    have hP := hF.hpart j hj
    have hw := (hP.speed i hi).1
    have hw2 : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
      have h1 := norm_sub_le (D.γ 0 i).2 (D.γ 0 j).2
      have h2 := norm_snd_le (D.γ 0 i)
      have h3 := norm_snd_le (D.γ 0 j)
      linarith [hR.box i, hR.box j]
    linarith [hw, hw2, hNm8, hU4, hU]
  -- the restart bounds (`rr_restart`) for the partners and the recipients
  have hrrF : ∀ k : Fin N, k ∉ D.O → ‖D.γ 0 k‖ ≤ N → ∀ t' : ℝ, rb_Hyp D H t' → t' ≤ D.tf → t' ≤ H.entry D k →
      ∀ s ∈ Icc 0 t', ∃ z : Phase, ref D.φ D.t₀ s z = D.γ s k ∧ ∀ u ∈ Icc s t',
        ‖(D.γ u k).2 - (ref D.φ D.t₀ u z).2‖ ≤ 3 * H.eHat D t' k ∧
          ‖(D.γ u k).1 - (ref D.φ D.t₀ u z).1‖ ≤ 3 * H.eHat D t' k * (u - s) := by
    intro k hk hk0 t' ht' htf hte s hs
    obtain ⟨z, h1, -, h2⟩ := hr f hC' N hNr' D hPh hpadD H hH t' ht' htf k hk hk0 hte s hs
    exact ⟨z, h1, h2⟩
  -- the lists of restarted tests, one for each cell
  obtain ⟨Lst, hLst⟩ : ∃ Lst : ℕ → Finset VisitTest, ∀ l : ℕ, Lst l =
      (R.filter fun j => (l : ℝ) * h' ≤ uj j ∧ (Pn j).Nonempty).image
        (fun j => dphTest D.φ (D.t₀ + l * h') (D.γ (l * h') j) 0 h' B U4) := ⟨_, fun l => rfl⟩
  obtain ⟨live, hlive⟩ : ∃ live : ℕ → Finset (Fin N), ∀ l : ℕ, live l = univ.filter fun i =>
      ∃ τ' ∈ Lst l, ∃ u, τ'.Hit D.φ (D.t₀ + l * h') K u (D.γ (l * h') i) := ⟨_, fun l => rfl⟩
  have hcardL : ∀ l, ((Lst l).card : ℝ) ≤ D.k := by
    intro l
    rw [hLst]
    exact le_trans (by exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _))) hRk
  have hM0nn : 0 ≤ M0 := by
    rw [hM0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hh'pos.le (sq_nonneg B)) hU4pos.le)
      (le_min zero_le_one (pow_nonneg hU4pos.le 3))
  have hmeanL : ∀ l, ∑ τ' ∈ Lst l, τ'.mean ≤ D.k * M0 := by
    intro l
    have hc : ∀ τ' ∈ Lst l, τ'.mean = M0 := by
      intro τ' hτ'
      rw [hLst, Finset.mem_image] at hτ'
      obtain ⟨j, -, rfl⟩ := hτ'
      rw [hM0]
      rfl
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcardL l) hM0nn
  -- the restarted tests are admissible (`dpb_ok_cell`, with the box of `mk_box`)
  have hok : ∀ l : ℕ, ∀ τ' ∈ Lst l, τ'.Ok D.φ (D.t₀ + l * h') N m := by
    intro l τ' hτ'
    rw [hLst, Finset.mem_image] at hτ'
    obtain ⟨j, hjm, rfl⟩ := hτ'
    obtain ⟨hjR, hl, ⟨i0, hi0⟩⟩ := Finset.mem_filter.1 hjm
    have hl0 : 0 ≤ (l : ℝ) * h' := mul_nonneg (Nat.cast_nonneg l) hh'pos.le
    have htf : (l : ℝ) * h' ≤ D.tf := hl.trans ((hF.htime j hjR).2.trans ht.2)
    have ht8 : (l : ℝ) * h' ≤ 1 / 8 := by linarith [hDtf, hHs8]
    have hεge : (N : ℝ)⁻¹ ≤ D.ε := by
      show (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-D.β)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hNr1 (by linarith [hβ.2])
    have hεpos : 0 < D.ε := lt_of_lt_of_le (inv_pos.2 hNpos) hεge
    have hNε : 1 ≤ (N : ℝ) * D.ε := by
      have := mul_le_mul_of_nonneg_left hεge hNpos.le
      rwa [mul_inv_cancel₀ hNpos.ne'] at this
    have hM : 8 / D.ε ^ 2 * ((l : ℝ) * h') ≤ (N : ℝ) ^ 2 := by
      have hε2 : 8 / D.ε ^ 2 ≤ 8 * (N : ℝ) ^ 2 := by
        rw [div_le_iff₀ (pow_pos hεpos 2)]
        linarith [one_le_pow₀ hNε (n := 2)]
      calc 8 / D.ε ^ 2 * ((l : ℝ) * h') ≤ 8 * (N : ℝ) ^ 2 * ((l : ℝ) * h') :=
            mul_le_mul_of_nonneg_right hε2 hl0
        _ ≤ (N : ℝ) ^ 2 := by linarith [mul_le_mul_of_nonneg_left ht8 (sq_nonneg (N : ℝ))]
    have hmk := mk_box D hPh hN2 hN3R hR.box (t := (l : ℝ) * h') hl0 htf (by linarith [ht8]) hM
    have hz : ‖D.γ ((l : ℝ) * h') j‖ ≤ (N : ℝ) ^ m :=
      le_trans (hmk j _ ⟨hl0, le_rfl⟩) (pow_le_pow_right₀ hNr1 (by omega))
    have hslab : (0 : ℝ) ≤ 0 ∧ 0 + h' ≤ 3 * sc eH N := ⟨le_rfl, by linarith [hh'le, hHs]⟩
    have hU_lo : (N : ℝ) ^ (-(m : ℝ)) ≤ U4 := by
      show sc (-(m : ℝ)) N ≤ U4
      have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
      have : sc (-(m : ℝ)) N ≤ sc eU N := dps_sc_mono hN1s (by unfold eU eta; linarith)
      linarith [hUlb, hU4, hUpos]
    exact dpb_ok_cell D.φ (D.t₀ + (l : ℝ) * h') N m (D.γ ((l : ℝ) * h') j) 0 h' B U4 hz hslab hmesh
      ⟨hBlo, hBhi⟩ ⟨hU_lo, hUup j hjR i0 hi0⟩
  -- the cell counts
  have hLC : 0 ≤ C * logScale N ^ 4 := hLpos
  have hcell : ∀ l : ℕ, ((live l).card : ℝ) ≤ C * logScale N ^ 4 * (D.k + N * (D.k * M0)) := by
    intro l
    by_cases hl : (l : ℝ) * h' ≤ D.tf
    · have hL := hS x hxZ l (by rw [← hh']; exact hl)
      rw [← hh'] at hL
      have hc := dpb_cell_count D m K C h' B U4 l (Lst l) hL (hcardL l) (hok l)
      rw [hlive l]
      refine hc.trans (mul_le_mul_of_nonneg_left ?_ hLC)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have := mul_le_mul_of_nonneg_left (hmeanL l) hN0
      linarith
    · have hempty : Lst l = ∅ := by
        rw [hLst, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro j hj h
        exact absurd (le_trans h.1 ((hF.htime j hj).2.trans ht.2)) hl
      have hemp : live l = ∅ := by
        rw [hlive l, hempty]; ext i; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hLC (add_nonneg hk0 (mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hk0 hM0nn)))
  -- the cells: every partner lies in a cell with index below `Ln`
  obtain ⟨Ln, hLn⟩ : ∃ Ln : ℕ, Ln = ⌊2 * p⌋₊ + 1 := ⟨_, rfl⟩
  have hcover : ∀ j ∈ R, ∀ i ∈ Pn j, ∃ l, l < Ln ∧ i ∈ live l := by
    intro j hj i hi
    have hP := hF.hpart j hj
    have hτ := hP.time i hi
    have hτ0 : 0 ≤ τ j i / h' := div_nonneg hτ.1 hh'pos.le
    have hτtf : τ j i ≤ 2 * sc eH N := hτ.2.trans ((hF.htime j hj).2.trans (ht.2.trans hDtf))
    have hτp : τ j i / h' ≤ 2 * p := by
      rw [div_le_iff₀ hh'pos]; linarith [hhp, hτtf]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌊τ j i / h'⌋₊ := ⟨_, rfl⟩
    have hl1 : (l : ℝ) ≤ τ j i / h' := by rw [hl]; exact Nat.floor_le hτ0
    have hu2 : τ j i / h' < (l : ℝ) + 1 := by rw [hl]; exact Nat.lt_floor_add_one _
    have hl2 : l ≤ ⌊2 * p⌋₊ := Nat.le_floor (le_trans hl1 hτp)
    have hlh : (l : ℝ) * h' ≤ τ j i := by rwa [le_div_iff₀ hh'pos] at hl1
    have hup : τ j i < ((l : ℝ) + 1) * h' := by rwa [div_lt_iff₀ hh'pos] at hu2
    have hle : (l : ℝ) * h' ≤ uj j := hlh.trans hτ.2
    have hjL : dphTest D.φ (D.t₀ + l * h') (D.γ (l * h') j) 0 h' B U4 ∈ Lst l := by
      rw [hLst]; exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hle, ⟨i, hi⟩⟩, rfl⟩
    -- the partner `i` is hit by the restarted test of `j` in the cell (`dpb1_hit`)
    have hhit : ∃ u, (dphTest D.φ (D.t₀ + l * h') (D.γ (l * h') j) 0 h' B U4).Hit
        D.φ (D.t₀ + l * h') K u (D.γ (l * h') i) := by
      have hl0 : 0 ≤ (l : ℝ) * h' := mul_nonneg (Nat.cast_nonneg l) hh'pos.le
      have hD1 := hP.disp i hi
      have hkI : D.kind i ≠ Cls.secondary := hD1.1.1
      have hiO : i ∉ D.O := fun hO => hD1.1.2.1 (by unfold Entries.cur; exact Finset.mem_union_left _ hO)
      have hjO : j ∉ D.O := hF.hout j hj
      have hjk : D.kind j ≠ Cls.secondary := hF.hkind j hj
      have hw0 : 0 ≤ τ j i := hτ.1
      have hwuj : τ j i ≤ uj j := hτ.2
      have hwtf : τ j i ≤ D.tf := hwuj.trans ((hF.htime j hj).2.trans ht.2)
      have hie : τ j i ≤ H.entry D i := dpb3_entry D H (τ j i) hwtf i hD1.1.2.1
      have hje : τ j i ≤ H.entry D j := hwuj.trans (hF.hentry j hj)
      have hi0 : ‖D.γ 0 i‖ ≤ N := (hR.ref.speed i hiO).2
      have hj0 : ‖D.γ 0 j‖ ≤ N := (hR.ref.speed j hjO).2
      have hclose : D.r (τ j i) i j ≤ sc (eb - (ed0 - 2 * es D.β)) N := hP.close i hi
      have hvel : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U := by
        have h := (hP.speed i hi).2
        rw [hU]
        linarith [h, show (2 : ℝ) ^ (lU + 1) * sc eU N = 2 * (2 ^ lU * sc eU N) by ring]
      have hf_le : (2 : ℝ) ^ lf ≤ F := by rw [hF']; exact le_max_left _ _
      have hg_le : (2 : ℝ) ^ lg ≤ F := by rw [hF']; exact le_max_right _ _
      have hA2f : (2 : ℝ) ^ (lf + 1) * sc ed0 N ≤ 2 * F * sc ed0 N := by
        rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right hf_le hd0.le]
      have hA2g : (2 : ℝ) ^ (lg + 1) * sc ed0 N ≤ 2 * F * sc ed0 N := by
        rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right hg_le hd0.le]
      have hAi : H.Amax D (τ j i) i ≤ 2 * F * sc ed0 N := le_trans (hP.level i hi).2 hA2f
      have hdi : D.δ₀ i ≤ H.Amax D (τ j i) i := hD1.1.2.2
      have hEi : H.eHat D (τ j i) i ≤ Q := by
        unfold Entries.eHat; rw [if_neg hkI, hQ']; linarith
      have hDi : 3 * (D.δ₀ i + H.Amax D (τ j i) i) ≤ Q := by rw [hQ']; linarith
      have hAj : H.Amax D (τ j i) j ≤ 2 * F * sc ed0 N :=
        le_trans (rh_Amax_mono D hPh hN2 H hH hw0 hwuj ((hF.htime j hj).2.trans ht.2) j)
          (((le_max_right _ _).trans (hP.own).2).trans hA2g)
      have hδj : D.δ₀ j ≤ 2 * F * sc ed0 N := ((le_max_left _ _).trans (hP.own).2).trans hA2g
      have hEj : H.eHat D (τ j i) j ≤ Q := by
        unfold Entries.eHat; rw [if_neg hjk, hQ']; linarith
      have hDj : 3 * (D.δ₀ j + H.Amax D (τ j i) j) ≤ Q := by rw [hQ']; linarith
      have hGw : 2 * (Cf * τ j i) ≤ G := by
        have hτHs : τ j i ≤ 2 * sc eH N := hwtf.trans hDtf
        have h1 : Cf * τ j i ≤ max Cf 0 * τ j i := mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
        have h2 : max Cf 0 * τ j i ≤ max Cf 0 * (2 * sc eH N) :=
          mul_le_mul_of_nonneg_left hτHs (le_max_right _ _)
        rw [hG']; linarith
      have hB' : 3 * Q * h' + sc (eb - (ed0 - 2 * es D.β)) N + 3 * Q * h' ≤ B := by
        rw [hB, hQ']; linarith [mul_nonneg (mul_nonneg hF0 hd0.le) hh'pos.le, hb1pos.le]
      have hK' : 3 * Q + (2 * U + G + 2 * Q) + 3 * Q ≤ K * U4 := by
        have hKU : 3 * U4 ≤ K * U4 := mul_le_mul_of_nonneg_right hK3 hU4pos.le
        linarith [hq1, hq2, hUlb, hKU, hU4, hQ', hG']
      obtain ⟨u, hu⟩ := dpb1_hit hC' D hPh hpadD H hyp hrrF i j ((l : ℝ) * h') (τ j i) h' B K U4 (2 * U) G Q
        (sc (eb - (ed0 - 2 * es D.β)) N) D.tf hiO hjO hi0 hj0 hkI hjk hie hje hwtf hwtf hl0 hlh
        (by linarith [hup]) hclose hvel hEi hEj hDi hDj hQ0 hGw hB' hK'
      exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := hhit
    refine ⟨l, by omega, ?_⟩
    rw [hlive l]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, hjL, u, hu⟩
  have hcov := dpb_cover live Ln hcover
  have hsum : ∑ l ∈ range Ln, ((live l).card : ℝ) ≤ ∑ l ∈ range Ln, C * logScale N ^ 4 * (D.k + N * (D.k * M0)) :=
    Finset.sum_le_sum (fun l _ => hcell l)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hLnr : (Ln : ℝ) ≤ 2 * p + 1 := by
    rw [hLn]; push_cast
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have hs1 : sc (-(1 / 1000) * eP) N = sc (-(1 / 2000) * eP) N * sc (-(1 / 2000) * eP) N := by
    rw [← dps_sc_add' hN1s]; congr 1; ring
  set s2 := sc (-(1 / 2000) * eP) N with hs2def
  have hs2pos : 0 ≤ s2 := (dps_sc_pos hN2 _).le
  have hmr0 : 0 ≤ mr := le_trans (dps_sc_pos hN2 _).le hm1
  have hMx1 : (1 : ℝ) ≤ max 1 U := le_max_left _ _
  have hX2 : 3 * (C * logScale N ^ 4) * sc (-(1 / 1000) * eP) N ≤ 1 / 2 * s2 := by
    rw [hs1]
    have h3 : 3 * (C * logScale N ^ 4) * s2 ≤ 1 / 2 := by linarith [hL4, hLpos, hs2pos]
    have := mul_le_mul_of_nonneg_right h3 hs2pos
    linarith [this]
  have hK0 : 0 ≤ (D.k : ℝ) * mr := mul_nonneg hk0 hmr0
  have hLD : 0 ≤ C * logScale N ^ 4 * D.k := mul_nonneg hLpos hk0
  have hfirst : (2 * p + 1) * (C * logScale N ^ 4 * D.k) ≤ 1 / 2 * (D.k * mr * max 1 U * s2) := by
    have e1 : 2 * p + 1 ≤ 3 * (mr * sc (-(1 / 1000) * eP) N) := by
      have hx1' : p ≤ mr * sc (-(1 / 1000) * eP) N := by rw [hp]; exact hx1
      linarith
    have hLD' := mul_le_mul_of_nonneg_right e1 hLD
    have e3 := mul_le_mul_of_nonneg_left hX2 hK0
    have e4 : (D.k * mr) * (1 / 2 * s2) ≤ 1 / 2 * (D.k * mr * max 1 U * s2) := by
      have := mul_nonneg (mul_nonneg hK0 hs2pos) (sub_nonneg.2 hMx1)
      linarith [this]
    linarith [hLD', e3, e4]
  have hsec : (2 * p + 1) * (C * logScale N ^ 4 * (N * (D.k * M0))) ≤ 1 / 2 * (D.k * mr * max 1 U * s2) := by
    have hY3 : (2 * p + 1) * h' ≤ 3 * sc eH N := by linarith [hhp, hh'le]
    have hZ : 0 ≤ C * logScale N ^ 4 * D.k * N * B ^ 2 * U4 * min 1 (U4 ^ 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLpos hk0) (Nat.cast_nonneg N)) (sq_nonneg B))
        hU4pos.le) (le_min zero_le_one (pow_nonneg hU4pos.le 3))
    have hstep1 : (2 * p + 1) * (C * logScale N ^ 4 * (N * (D.k * M0))) =
        (C * logScale N ^ 4 * D.k * N * B ^ 2 * U4 * min 1 (U4 ^ 3)) * ((2 * p + 1) * h') := by
      rw [hM0]; ring
    have hstep2 : (C * logScale N ^ 4 * D.k * N * B ^ 2 * U4 * min 1 (U4 ^ 3)) * ((2 * p + 1) * h')
        ≤ (C * logScale N ^ 4 * D.k * N * B ^ 2 * U4 * min 1 (U4 ^ 3)) * (3 * sc eH N) :=
      mul_le_mul_of_nonneg_left hY3 hZ
    have hstep3 : 3 * (C * logScale N ^ 4 * D.k) * (N * sc eH N * B ^ 2 * U4 * min 1 (U4 ^ 3))
        ≤ 3 * (C * logScale N ^ 4 * D.k) * (max 1 U * (1 / 2 * (mr * sc (-(1 / 1000) * eP) N))) :=
      mul_le_mul_of_nonneg_left hYU (by linarith [hLD])
    have hstep5 : 1 / 2 * (D.k * mr * max 1 U) * (3 * (C * logScale N ^ 4) * sc (-(1 / 1000) * eP) N)
        ≤ 1 / 2 * (D.k * mr * max 1 U) * (1 / 2 * s2) :=
      mul_le_mul_of_nonneg_left hX2 (mul_nonneg (by norm_num) (mul_nonneg hK0 (le_trans zero_le_one hMx1)))
    have hstep6 : 1 / 2 * (D.k * mr * max 1 U) * (1 / 2 * s2) ≤ 1 / 2 * (D.k * mr * max 1 U * s2) := by
      have := mul_nonneg (mul_nonneg hK0 (le_trans zero_le_one hMx1)) hs2pos
      linarith [this]
    linarith [hstep1, hstep2, hstep3, hstep5, hstep6]
  rw [← hU]
  calc ((R.biUnion Pn).card : ℝ) ≤ ∑ l ∈ range Ln, ((live l).card : ℝ) := hcov
    _ ≤ (Ln : ℝ) * (C * logScale N ^ 4 * (D.k + N * (D.k * M0))) := hsum
    _ ≤ (2 * p + 1) * (C * logScale N ^ 4 * (D.k + N * (D.k * M0))) :=
        mul_le_mul_of_nonneg_right hLnr (mul_nonneg hLpos (add_nonneg hk0 (mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hk0 hM0nn))))
    _ = (2 * p + 1) * (C * logScale N ^ 4 * D.k) + (2 * p + 1) * (C * logScale N ^ 4 * (N * (D.k * M0))) := by ring
    _ ≤ 1 / 2 * (D.k * mr * max 1 U * s2) + 1 / 2 * (D.k * mr * max 1 U * s2) := add_le_add hfirst hsec
    _ = D.k * mr * max 1 U * s2 := by ring


end ChaosF.Proofs

end
