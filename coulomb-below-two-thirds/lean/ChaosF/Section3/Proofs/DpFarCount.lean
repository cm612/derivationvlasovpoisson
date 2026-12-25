module

public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.RegSeparation
public import ChaosF.Section3.Proofs.MkFree

/-! # Part F, Section 3: the counting lemma `dp_far_count` (prefix `dpc_`, `dp_far_count`)

`dp_far_count`: the labels of one dyadic class of relative speeds, displaced from the recipient `j` with the
distance `D.r u i j ≤ sc eb N` at a time `u ≤ uj`, are counted by the visit test `VisitOK`. Two restarted tests
of the reference path of `j` (starts `0` and `sc eH N`, length `sc eH N`, width `B = sc (eB EStar) N`, speed `2U`)
cover `[0, 2 sc eH N] ⊇ [0, uj]`; each displaced partner is hit by one of them, by `dph_hit`, with the
regular bounds `RegularBounds.position` and `RegularBounds.velocity`, and the reference drift `rs_relvel_close`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

lemma dpc_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := by
  unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg N) _

lemma dpc_split (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) : sc a N = sc (a - b) N * sc b N := by
  rw [← dps_sc_add hN]; congr 1; ring

/-- The velocity guards of the non-secondary labels are at most `4 sc(eD E_*)`. -/
lemma dpc_guard_le (N : ℕ) (hN : 1 ≤ N) (k : Cls) (hk : k ≠ Cls.secondary) :
    0 ≤ S3.guard N k ∧ S3.guard N k ≤ 4 * sc (eD EStar) N := by
  cases k with
  | primary =>
    refine ⟨?_, le_refl _⟩
    unfold S3.guard; linarith [dpc_sc_nonneg (eD EStar) N]
  | medium =>
    have hle : sc (eD aStar) N ≤ sc (eD EStar) N :=
      dps_sc_mono hN (by unfold eD ed0 eP aStar EStar eta; norm_num)
    refine ⟨?_, ?_⟩
    · unfold S3.guard; linarith [dpc_sc_nonneg (eD aStar) N]
    · unfold S3.guard; linarith
  | secondary => exact absurd rfl hk

/-- A label whose group has not entered by the time `u` has entry time at least `u`. -/
lemma dpc_entry_ge (D : Block N) (H : Entries N) (u : ℝ) (hu : u ≤ D.tf) (i : Fin N)
    (hi : i ∉ H.cur D u) : u ≤ H.entry D i := by
  have hiO : i ∉ D.O := fun h => hi (Finset.mem_union_left _ h)
  unfold Entries.entry
  rw [if_neg hiO]
  refine le_csInf ⟨D.tf + 1, Or.inl rfl⟩ ?_
  rintro t (ht | ⟨i', hi', hgrp, rfl⟩)
  · rw [Set.mem_singleton_iff] at ht
    rw [ht]; linarith
  · by_contra hlt
    replace hlt := not_le.1 hlt
    apply hi
    unfold Entries.cur
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i', ?_, hgrp⟩)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi', hlt.le⟩

/-- The exponent numerics of `dp_far_count`, uniformly in the constant `Cf` of the field. -/
lemma dpc_num (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    16 * sc (eH + eD EStar) N + sc eb N ≤ sc (eB EStar) N ∧
    sc (eB EStar) N ≤ 20 * (sc eU N * sc eH N) ∧
    4 * |Cf| * sc eH N + 16 * sc (eD EStar) N ≤ 40 * sc eU N := by
  have e1 : eH + eD EStar - eB EStar < 0 := by
    unfold eH eD eB eP ed0 eb EStar eta; norm_num
  have e2 : eb - eB EStar < 0 := by
    unfold eB; linarith [dpo_exp_7.1]
  have e3 : eB EStar - (eU + eH) < 0 := by
    unfold eB eU eH eb eP EStar eta; norm_num
  have e4 : eH - eU < 0 := dpo_exp_4
  have e5 : eD EStar - eU < 0 := by
    unfold eD eU ed0 eP EStar eta; norm_num
  obtain ⟨A1, h1⟩ := dpo_pow_small 32 _ e1
  obtain ⟨A2, h2⟩ := dpo_pow_small 2 _ e2
  obtain ⟨A3, h3⟩ := dpo_pow_small 1 _ e3
  obtain ⟨A4, h4⟩ := dpo_pow_small (4 * |Cf| + 1) _ e4
  obtain ⟨A5, h5⟩ := dpo_pow_small 1 _ e5
  refine ⟨A1 + A2 + A3 + A4 + A5 + 2, fun N hN hN2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have g1 : 32 * sc (eH + eD EStar - eB EStar) N ≤ 1 := h1 N (by omega)
  have g2 : 2 * sc (eb - eB EStar) N ≤ 1 := h2 N (by omega)
  have g3 : 1 * sc (eB EStar - (eU + eH)) N ≤ 1 := h3 N (by omega)
  have g4 : (4 * |Cf| + 1) * sc (eH - eU) N ≤ 1 := h4 N (by omega)
  have g5 : 1 * sc (eD EStar - eU) N ≤ 1 := h5 N (by omega)
  have hsE : 0 < sc (eB EStar) N := dps_sc_pos hN2 _
  have hsU : 0 ≤ sc eU N := dpc_sc_nonneg _ _
  have hsH : 0 ≤ sc eH N := dpc_sc_nonneg _ _
  have s_a := dpc_split (eH + eD EStar) (eB EStar) N hN1
  have s_b := dpc_split eb (eB EStar) N hN1
  have s_c := dpc_split (eB EStar) (eU + eH) N hN1
  have s_d := dpc_split eH eU N hN1
  have s_e := dpc_split (eD EStar) eU N hN1
  have s_f : sc (eU + eH) N = sc eU N * sc eH N := dps_sc_add hN1 _ _
  have k1 := mul_le_mul_of_nonneg_right g1 hsE.le
  have k2 := mul_le_mul_of_nonneg_right g2 hsE.le
  have k3 := mul_le_mul_of_nonneg_right g3 (mul_nonneg hsU hsH)
  have k4 : 4 * |Cf| * sc (eH - eU) N ≤ 1 := by
    nlinarith [dpc_sc_nonneg (eH - eU) N, abs_nonneg Cf]
  have k5 := mul_le_mul_of_nonneg_right k4 hsU
  have k6 := mul_le_mul_of_nonneg_right g5 hsU
  refine ⟨?_, ?_, ?_⟩
  · rw [s_a, s_b]; nlinarith
  · rw [s_c, s_f]; nlinarith [mul_nonneg hsU hsH]
  · rw [s_d, s_e]; nlinarith

/-- The number of labels of one dyadic class (counting lemma of the test `VisitOK`). -/
theorem dp_far_count (m : ℕ) (hm : 7 ≤ m) (K C : ℝ) (hK3 : 3 ≤ K) (hC : 0 ≤ C) (T pad Cf cf : ℝ)
    (m₀ m₁ : ℕ) (hpadpos : 0 < pad) (Kr CR : ℝ) (hKr : RegK T pad Cf cf Kr) (hCR : 0 < CR) :
    ∃ c cB : ℝ, 0 ≤ c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ Kr CR f → ∀ H : Entries N, H.IsHistory D →
      ∀ (j : Fin N) (uj : ℝ), D.kind j ≠ Cls.secondary → j ∉ D.O → uj ∈ Icc 0 D.tf → uj ≤ H.entry D j →
      ∀ (b₁ U : ℝ), 10 * sc eU N ≤ U → VisitOK D.φ D.t₀ (D.γ 0) D.O m K C →
      ((univ.filter fun i => i ∉ D.grp j ∧ (∃ u ∈ Icc 0 uj, H.Displaced D u i ∧ b₁ < D.r u i j ∧
        D.r u i j ≤ sc eb N) ∧ U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U).card : ℝ)
        ≤ c * logScale N ^ 4 * (1 + N * sc eH N * (cB * sc (eB EStar) N) ^ 2 * U * min 1 (U ^ 3)) := by
  obtain ⟨Nn, hn⟩ := dpc_num Cf
  obtain ⟨C₁, c₁, hC₁, hc₁, mR, NR, hreg⟩ := hKr m₀ m₁ CR hCR
  obtain ⟨Np, hpadN⟩ := mk_pad pad hpadpos
  refine ⟨32 * C, 1, by linarith, max (max (max Nn NR) Np) 3,
    fun f N hN hN2 D hR H hH j uj hk hjO huj hje b₁ U hU hV => ?_⟩
  have hNn : Nn ≤ N := (le_max_left Nn NR).trans ((le_max_left _ Np).trans ((le_max_left _ 3).trans hN))
  have hNR' : NR ≤ N := (le_max_right Nn NR).trans ((le_max_left _ Np).trans ((le_max_left _ 3).trans hN))
  have hNp : Np ≤ N := (le_max_right _ Np).trans ((le_max_left _ 3).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ 3).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNR1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hPh := hR.physical
  have hC' := hR.data
  have hpadD : D.tf < pad := lt_of_le_of_lt hPh.range.2 (hpadN N hNp hN2)
  have hRB := hreg f hC' N hNR' hN2 D hPh hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  have hU0 : 0 < sc eU N := dps_sc_pos hN2 _
  have hUpos : 0 < U := by linarith
  have hHr : 0 < sc eH N := dps_sc_pos hN2 _
  have hL0 : 0 ≤ logScale N := by linarith [dps_logScale_ge hN3]
  have hL4 : 0 ≤ C * logScale N ^ 4 := mul_nonneg hC (pow_nonneg hL0 4)
  set B : ℝ := (1 : ℝ) * sc (eB EStar) N with hBdef
  have hBeq : B = sc (eB EStar) N := by rw [hBdef, one_mul]
  have hw2 : ∀ i, ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro i
    have h1 := norm_sub_le (D.γ 0 i).2 (D.γ 0 j).2
    have h2 := norm_snd_le (D.γ 0 i)
    have h3 := norm_snd_le (D.γ 0 j)
    have h4 := hR.box i
    have h5 := hR.box j
    linarith
  have hmin0 : 0 ≤ min 1 (U ^ 3) := le_min zero_le_one (pow_nonneg hUpos.le 3)
  have hX0 : 0 ≤ N * sc eH N * B ^ 2 * U * min 1 (U ^ 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hNpos.le hHr.le) (sq_nonneg _)) hUpos.le) hmin0
  have hRHS0 : 0 ≤ 32 * C * logScale N ^ 4 * (1 + N * sc eH N * B ^ 2 * U * min 1 (U ^ 3)) :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL0 4)) (by linarith)
  set S : Finset (Fin N) := univ.filter (fun i => i ∉ D.grp j ∧ (∃ u ∈ Icc 0 uj, H.Displaced D u i ∧
    b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N) ∧ U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧
    ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U) with hSdef
  by_cases hUN : U ≤ (N : ℝ) ^ 3
  swap
  · -- for `U > N³` no label is counted: `‖γ0 i .2 - γ0 j .2‖ ≤ 2N² ≤ N³ < U`
    replace hUN := not_le.1 hUN
    have h3 : (2 : ℝ) * N ^ 2 ≤ N ^ 3 := by
      have := mul_le_mul_of_nonneg_left hNR (sq_nonneg (N : ℝ))
      nlinarith
    have hcard : S.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨_, _, hU1, _⟩ := Finset.mem_filter.1 hi
      linarith [hw2 i]
    rw [hcard, Nat.cast_zero]
    exact hRHS0
  -- main case `U ≤ N³`
  have hnum := hn N (by omega) hN2
  obtain ⟨hnum1, hnum2, hnum3⟩ := hnum
  have hBle2 : B ≤ 20 * (sc eU N * sc eH N) := by rw [hBeq]; exact hnum2
  have hBE7 : -7 < eB EStar := by unfold eB eb EStar eP eta; norm_num
  have hBE0 : eB EStar < 0 := by unfold eB eb EStar eP eta; norm_num
  have hUE7 : -7 < eU := dpo_exp_8.2.2.2.2
  have hujtf : uj ≤ 2 * sc eH N := huj.2.trans hPh.range.2
  have hu0tf : ∀ u ∈ Icc 0 uj, u ∈ Icc 0 D.tf ∧ u ≤ 2 * sc eH N := fun u hu =>
    ⟨⟨hu.1, hu.2.trans huj.2⟩, hu.2.trans hujtf⟩
  -- the hit of a displaced partner by the restarted test of `j` (`dph_hit`)
  have hitgen : ∀ i : Fin N, ∀ u ∈ Icc 0 uj, H.Displaced D u i → D.r u i j ≤ sc eb N →
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U → ∀ st : ℝ, u ∈ Icc st (st + sc eH N) →
      (dphTest D.φ D.t₀ (D.γ 0 j) st (sc eH N) B (2 * U)).Hit D.φ D.t₀ K u (D.γ 0 i) := by
    intro i u hu hdisp hclose hw st hst
    have huD : u ∈ Icc 0 D.tf := (hu0tf u hu).1
    have hu2 : u ≤ 2 * sc eH N := (hu0tf u hu).2
    have hki : D.kind i ≠ Cls.secondary := hdisp.1
    have hentI : u ≤ H.entry D i := dpc_entry_ge D H u huD.2 i hdisp.2.1
    have hentJ : u ≤ H.entry D j := hu.2.trans hje
    have hPi := hRB.position u huD i hentI
    have hVi := hRB.velocity u huD i hentI
    have hPj := hRB.position u huD j hentJ
    have hVj := hRB.velocity u huD j hentJ
    obtain ⟨gi0, gi1⟩ := dpc_guard_le N hN1 (D.kind i) hki
    obtain ⟨gj0, gj1⟩ := dpc_guard_le N hN1 (D.kind j) hk
    have hrel := rs_relvel_close D hPh hpadD hC' huD i j
    have hdrift : 2 * (Cf * u) ≤ 4 * |Cf| * sc eH N := by
      have h1 : Cf * u ≤ |Cf| * u := mul_le_mul_of_nonneg_right (le_abs_self Cf) huD.1
      have h2 : |Cf| * u ≤ |Cf| * (2 * sc eH N) := mul_le_mul_of_nonneg_left hu2 (abs_nonneg Cf)
      nlinarith
    have hv1 := dph_norm_chain (a := (D.γ u i).2) (b := (D.bar u i).2) (c := (D.γ u j).2)
      (d := (D.bar u j).2)
    have hn1 := norm_sub_norm_le ((D.bar u i).2 - (D.bar u j).2) ((D.γ 0 i).2 - (D.γ 0 j).2)
    have hv : ‖(D.γ u i).2 - (D.γ u j).2‖ ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 4 * |Cf| * sc eH N +
        S3.guard N (D.kind i) + S3.guard N (D.kind j) := by
      rw [norm_sub_rev (D.bar u j).2] at hv1
      linarith
    have hsplit : sc (eH + eD EStar) N = sc eH N * sc (eD EStar) N := dps_sc_add hN1 _ _
    have m1 : sc eH N * S3.guard N (D.kind j) ≤ sc eH N * (4 * sc (eD EStar) N) :=
      mul_le_mul_of_nonneg_left gj1 hHr.le
    have m2 : sc eH N * S3.guard N (D.kind i) ≤ sc eH N * (4 * sc (eD EStar) N) :=
      mul_le_mul_of_nonneg_left gi1 hHr.le
    have hBle : 2 * sc eH N * S3.guard N (D.kind j) + sc eb N + 2 * sc eH N * S3.guard N (D.kind i) ≤ B := by
      rw [hBeq]; linarith
    have hK6 : 3 * (2 * U) ≤ K * (2 * U) := mul_le_mul_of_nonneg_right hK3 (by linarith)
    have hKle : S3.guard N (D.kind j) + (‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 4 * |Cf| * sc eH N +
        S3.guard N (D.kind i) + S3.guard N (D.kind j)) + S3.guard N (D.kind i) ≤ K * (2 * U) := by
      linarith
    exact dph_hit D.φ D.t₀ K (D.γ 0 j) (D.γ 0 i) (D.γ u j) (D.γ u i) u st (sc eH N) B (2 * U)
      (2 * sc eH N * S3.guard N (D.kind j)) (S3.guard N (D.kind j))
      (2 * sc eH N * S3.guard N (D.kind i)) (S3.guard N (D.kind i))
      (sc eb N) (‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 4 * |Cf| * sc eH N + S3.guard N (D.kind i) + S3.guard N (D.kind j))
      hst hPj hVj hPi hVi hclose hv hBle hKle
  -- the two restarted tests are admissible (`dph_ok`)
  have hok : ∀ st : ℝ, 0 ≤ st → st + sc eH N ≤ 2 * sc eH N →
      (dphTest D.φ D.t₀ (D.γ 0 j) st (sc eH N) B (2 * U)).Ok D.φ D.t₀ N m := by
    intro st hst0 hst1
    have hz : ‖D.γ 0 j‖ ≤ (N : ℝ) ^ m := le_trans (hR.box j) (pow_le_pow_right₀ hNR1 (by omega))
    have hslab : 0 ≤ st ∧ st + sc eH N ≤ 3 * sc eH N := ⟨hst0, by linarith⟩
    have hmesh : B / (2 * U) ≤ sc eH N := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * U)]
      nlinarith [mul_le_mul_of_nonneg_left (show 20 * sc eU N ≤ 2 * U by linarith) hHr.le]
    have hBexp : -(m : ℝ) ≤ eB EStar := by
      have : (7 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hBm : (N : ℝ) ^ (-(m : ℝ)) ≤ B ∧ B ≤ (N : ℝ) ^ m := by
      constructor
      · rw [hBeq]; exact Real.rpow_le_rpow_of_exponent_le hNR1 hBexp
      · have h1 := Real.rpow_le_rpow_of_exponent_le hNR1 hBE0.le
        rw [Real.rpow_zero] at h1
        rw [hBeq]
        exact h1.trans (one_le_pow₀ hNR1)
    have hUm : (N : ℝ) ^ (-(m : ℝ)) ≤ 2 * U ∧ 2 * U ≤ (N : ℝ) ^ m := by
      have hl : (N : ℝ) ^ (-(m : ℝ)) ≤ sc eU N :=
        Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith [show (7 : ℝ) ≤ m by exact_mod_cast hm])
      constructor
      · linarith
      · have h4 : (2 : ℝ) ≤ (N : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNR 4
          norm_num at this; linarith
        have hN7 : (N : ℝ) ^ 7 ≤ (N : ℝ) ^ m := pow_le_pow_right₀ hNR1 (by omega)
        have e7 : (N : ℝ) ^ 7 = (N : ℝ) ^ 3 * (N : ℝ) ^ 4 := by ring
        have := mul_le_mul_of_nonneg_left h4 (pow_nonneg hNpos.le 3)
        linarith
    exact dph_ok D.φ D.t₀ N m (D.γ 0 j) st (sc eH N) B (2 * U) hz hslab hmesh hBm hUm
  -- the two families of live labels
  set A1 := live D.O (fun i => ∃ u, (dphTest D.φ D.t₀ (D.γ 0 j) 0 (sc eH N) B (2 * U)).Hit
    D.φ D.t₀ K u (D.γ 0 i)) with hA1
  set A2 := live D.O (fun i => ∃ u, (dphTest D.φ D.t₀ (D.γ 0 j) (sc eH N) (sc eH N) B (2 * U)).Hit
    D.φ D.t₀ K u (D.γ 0 i)) with hA2
  have hsub : S ⊆ A1 ∪ A2 := by
    intro i hi
    obtain ⟨_, hex⟩ := Finset.mem_filter.1 hi
    obtain ⟨_, ⟨u, hu, hdisp, _, hcl⟩, hU1, hU2⟩ := hex
    have hiO : i ∉ D.O := fun h => hdisp.2.1 (Finset.mem_union_left _ h)
    by_cases hu1 : u ≤ sc eH N
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiO, u, ?_⟩)
      exact hitgen i u hu hdisp hcl hU2 0 ⟨hu.1, by linarith⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiO, u, ?_⟩)
      exact hitgen i u hu hdisp hcl hU2 (sc eH N) ⟨le_of_lt (not_le.1 hu1), by linarith [hu.2]⟩
  have hcnt1 : (A1.card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * (dphTest D.φ D.t₀ (D.γ 0 j) 0 (sc eH N) B
      (2 * U)).mean) := hV.1 _ (hok 0 le_rfl (by linarith))
  have hcnt2 : (A2.card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * (dphTest D.φ D.t₀ (D.γ 0 j) (sc eH N)
      (sc eH N) B (2 * U)).mean) := hV.1 _ (hok (sc eH N) hHr.le (by linarith))
  -- the mean of each test
  have hmean : (dphTest D.φ D.t₀ (D.γ 0 j) 0 (sc eH N) B (2 * U)).mean =
      sc eH N * B ^ 2 * (2 * U) * min 1 ((2 * U) ^ 3) := rfl
  have hmean2 : (dphTest D.φ D.t₀ (D.γ 0 j) (sc eH N) (sc eH N) B (2 * U)).mean =
      sc eH N * B ^ 2 * (2 * U) * min 1 ((2 * U) ^ 3) := rfl
  have hmin8 : min 1 ((2 * U) ^ 3) ≤ 8 * min 1 (U ^ 3) := by
    rcases le_total 1 (U ^ 3) with h | h
    · rw [min_eq_left h]
      have := min_le_left 1 ((2 * U) ^ 3)
      linarith
    · rw [min_eq_right h]
      have := min_le_right 1 ((2 * U) ^ 3)
      have e : (2 * U) ^ 3 = 8 * U ^ 3 := by ring
      linarith
  have hNM : N * (sc eH N * B ^ 2 * (2 * U) * min 1 ((2 * U) ^ 3)) ≤ 16 * (N * sc eH N * B ^ 2 * U * min 1 (U ^ 3)) := by
    have h0 : 0 ≤ (N : ℝ) * sc eH N * B ^ 2 * (2 * U) := by positivity
    have := mul_le_mul_of_nonneg_left hmin8 h0
    nlinarith [this]
  have hfin : (A1.card : ℝ) + A2.card ≤ 32 * C * logScale N ^ 4 * (1 + N * sc eH N * B ^ 2 * U * min 1 (U ^ 3)) := by
    rw [hmean] at hcnt1
    rw [hmean2] at hcnt2
    have := mul_le_mul_of_nonneg_left hNM hL4
    nlinarith [this, hL4]
  have hcS : S.card ≤ A1.card + A2.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcS' : (S.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) := by exact_mod_cast hcS
  exact hcS'.trans hfin

end ChaosF.Proofs

end
