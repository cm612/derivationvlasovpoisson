module

public import ChaosF.Section3.Proofs.DpCountB2
public import ChaosF.Section3.Proofs.DpFam

/-! # Part F, Section 3: the numerical glue of `dp_countB` (prefix `dpb3_`)

`dpb3_entry`: a label not in the current set at time `u ≤ tf` has entry time `≥ u`.
`dpb3_final`: the exponent translation of the two numerical inputs of `dp_countB` (the bound on `b₁` and the
bound `N Hs B² U4 min(1,U4³) ≤ max(1,U) · mr · sc(-eP/1000)/2`, with `U4 = 4U`), from `dpb2_Y`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

/-- A label outside `cur u` at a time `u ≤ tf` enters at or after `u`. -/
lemma dpb3_entry (D : Block N) (H : Entries N) (u : ℝ) (hu : u ≤ D.tf) (i : Fin N) (hi : i ∉ H.cur D u) :
    u ≤ H.entry D i := by
  unfold Entries.entry
  split_ifs with hO
  · exact absurd (by unfold Entries.cur; exact Finset.mem_union_left _ hO) hi
  · apply le_csInf ⟨D.tf + 1, Or.inl rfl⟩
    intro b hb
    rcases hb with hb | ⟨k, hk, hik, rfl⟩
    · rw [Set.mem_singleton_iff] at hb
      linarith
    · by_contra hlt
      push Not at hlt
      apply hi
      unfold Entries.cur
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hlt.le⟩, hik⟩)

/-- The numerical inputs of `dp_countB`, as exponents: `W` is `min(1,U)` (or `U` when `U ≤ 1`, `1` otherwise). -/
theorem dpb3_final : ∃ N₁ : ℕ, ∀ (N : ℕ), N₁ ≤ N → 2 ≤ N → ∀ (β : ℝ) (lf lg lU : ℕ) (x mr h' F d0 b1 B Hs : ℝ),
    7 / 10 ≤ β → β ≤ 739 / 1000 → 0 ≤ x →
    (2 : ℝ) ^ lf * sc ed0 N ≤ sc (eD EStar) N → (2 : ℝ) ^ lg * sc ed0 N ≤ sc (eD EStar) N →
    (2 : ℝ) ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
    mr = 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / (charge N / (N : ℝ) ^ (-β)) →
    sc (19 / 10 * eP) N ≤ mr → mr ≤ sc (6 * eP) N →
    sc (x * eP) N ≤ mr * sc (-(1 / 1000) * eP) N →
    mr * sc (-(1 / 1000) * eP) N ≤ sc ((x + 1 / 2000) * eP) N →
    h' = sc (eH - x * eP) N → F = max (2 ^ lf : ℝ) (2 ^ lg) → d0 = sc ed0 N →
    b1 = sc (eb - (ed0 - 2 * es β)) N → Hs = sc eH N → B = 80 * F * h' * d0 + 2 * b1 →
    b1 ≤ sc eU N * h' ∧
    N * Hs * B ^ 2 * (4 * (2 ^ lU * sc eU N)) * min 1 ((4 * (2 ^ lU * sc eU N)) ^ 3)
      ≤ max 1 (2 ^ lU * sc eU N) * (1 / 2 * (mr * sc (-(1 / 1000) * eP) N)) := by
  obtain ⟨N2, hY⟩ := dpb2_Y
  refine ⟨N2, fun N hN hN2 β lf lg lU x mr h' F d0 b1 B Hs hβ1 hβ2 hx0 hU1 hU2 hcase hmr hm1 hm2 hx1 hx2
    hh' hF hd0 hb1 hHs hB => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hsc0 : sc 0 N = 1 := by unfold sc; simp
  have hFq : (0 : ℝ) < 2 ^ lf := by positivity
  have hGq : (0 : ℝ) < 2 ^ lg := by positivity
  have hcore : ∀ W : ℝ, sc eU N ≤ W → W ≤ 1 → (2 : ℝ) ^ lf * 2 ^ lg * W ≤ sc (xiStar * eP) N →
      mr = 2 ^ lg * sc ed0 N * W / (charge N / (N : ℝ) ^ (-β)) →
      b1 ≤ sc eU N * h' ∧
      N * sc eH N * B ^ 2 * (4 * W) * min 1 ((4 * W) ^ 3) ≤ 1 / 2 * (mr * sc (-(1 / 1000) * eP) N) := by
    intro W hW1 hW2 hcW hmW
    have hV0 : 0 < W := lt_of_lt_of_le (dps_sc_pos hN2 _) hW1
    obtain ⟨Ve, hVedef⟩ : ∃ Ve : ℝ, Ve = Real.log W / Real.log N := ⟨_, rfl⟩
    have hVe : sc Ve N = W := by rw [hVedef]; exact dpb2_eq N hN2 W hV0
    obtain ⟨Fe, hFedef⟩ : ∃ Fe : ℝ, Fe = Real.log (2 ^ lf) / Real.log N := ⟨_, rfl⟩
    have hFe : sc Fe N = 2 ^ lf := by rw [hFedef]; exact dpb2_eq N hN2 _ hFq
    obtain ⟨Ge, hGedef⟩ : ∃ Ge : ℝ, Ge = Real.log (2 ^ lg) / Real.log N := ⟨_, rfl⟩
    have hGe : sc Ge N = 2 ^ lg := by rw [hGedef]; exact dpb2_eq N hN2 _ hGq
    have hVe1 : eU ≤ Ve := (dpb2_le N hN2 _ _).1 (by rw [hVe]; exact hW1)
    have hVe2 : Ve ≤ 0 := (dpb2_le N hN2 _ _).1 (by rw [hVe, hsc0]; exact hW2)
    have hFe0 : 0 ≤ Fe := (dpb2_le N hN2 _ _).1 (by rw [hFe, hsc0]; exact one_le_pow₀ (by norm_num))
    have hGe0 : 0 ≤ Ge := (dpb2_le N hN2 _ _).1 (by rw [hGe, hsc0]; exact one_le_pow₀ (by norm_num))
    have hp1 : sc (1 - β) N = N * (N : ℝ) ^ (-β) := by
      unfold sc
      rw [show 1 - β = 1 + -β by ring, Real.rpow_add (by positivity), Real.rpow_one]
    have hme : mr = sc (Ge + ed0 + Ve - (β - 1)) N := by
      rw [hmW, show Ge + ed0 + Ve - (β - 1) = (Ge + ed0 + Ve) + (1 - β) by ring,
        dps_sc_add' hN1, dps_sc_add' hN1, dps_sc_add' hN1, hGe, hVe, hp1]
      unfold charge
      field_simp
    have hm1' : 19 / 10 * eP ≤ Ge + ed0 + Ve - (β - 1) :=
      (dpb2_le N hN2 _ _).1 (by rw [← hme]; exact hm1)
    have hm2' : Ge + ed0 + Ve - (β - 1) ≤ 6 * eP :=
      (dpb2_le N hN2 _ _).1 (by rw [← hme]; exact hm2)
    have hx1' : x * eP ≤ Ge + ed0 + Ve - (β - 1) + -(1 / 1000) * eP := by
      have h := (dpb2_le N hN2 (x * eP) (Ge + ed0 + Ve - (β - 1) + -(1 / 1000) * eP)).1
        (by rw [dps_sc_add' hN1, ← hme]; exact hx1)
      exact h
    have hx2' : Ge + ed0 + Ve - (β - 1) + -(1 / 1000) * eP ≤ (x + 1 / 2000) * eP := by
      exact (dpb2_le N hN2 _ _).1 (by rw [dps_sc_add' hN1, ← hme]; exact hx2)
    have hcW' : Fe + Ge + Ve ≤ xiStar * eP := by
      refine (dpb2_le N hN2 _ _).1 ?_
      rw [dps_sc_add' hN1, dps_sc_add' hN1, hFe, hGe, hVe]
      exact hcW
    have hFle : F ≤ sc (max Fe Ge) N := by
      rw [hF]
      apply max_le
      · have := dps_sc_mono hN1 (le_max_left Fe Ge); rw [hFe] at this; exact this
      · have := dps_sc_mono hN1 (le_max_right Fe Ge); rw [hGe] at this; exact this
    have hF0 : 0 ≤ F := by rw [hF]; exact le_max_of_le_left hFq.le
    have hb1le : b1 ≤ sc eU N * h' := by
      rw [hb1, hh', ← dps_sc_add' hN1]
      refine (dpb2_le N hN2 _ _).2 ?_
      simp only [es, eb, ed0, eH, eU, eP, xiStar, eta] at hx1' hcW' hFe0 ⊢
      linarith [hx1', hcW', hFe0]
    refine ⟨hb1le, ?_⟩
    have hY1 := hY N hN hN2 β Fe Ge Ve (x * eP) F h' d0 b1 W Hs B (4 * W) mr hβ1 hβ2 hFe0 hGe0 hVe1 hVe2
      hcW' hm1' hm2' (by linarith [hx2']) (by linarith [hx1']) hF0 hFle hh' hd0 hb1 hVe.symm hHs hB rfl hme
    rw [hHs] at hY1
    exact hY1
  by_cases hU : 2 ^ lU * sc eU N ≤ 1
  · have hUe : sc eU N ≤ 2 ^ lU * sc eU N := le_mul_of_one_le_left (dps_sc_pos hN2 _).le (one_le_pow₀ (by norm_num))
    rw [min_eq_right hU] at hcase hmr
    have hc := hcore (2 ^ lU * sc eU N) hUe hU hcase hmr
    rw [max_eq_left hU, one_mul, hHs]
    exact hc
  · have hU' : 1 ≤ 2 ^ lU * sc eU N := le_of_lt (not_le.1 hU)
    have hsc1 : sc eU N ≤ 1 := by
      have := dps_sc_mono hN1 (show eU ≤ 0 by unfold eU eta; norm_num)
      rwa [hsc0] at this
    rw [min_eq_left hU'] at hcase hmr
    have hc := hcore 1 hsc1 le_rfl hcase hmr
    refine ⟨?_, ?_⟩
    · exact hc.1
    · have e4 : (N : ℝ) * sc eH N * B ^ 2 * (4 * 1) * min 1 ((4 * 1) ^ 3) = N * sc eH N * B ^ 2 * 4 := by
        norm_num
      have hc2 := hc.2
      rw [e4] at hc2
      rw [hHs]
      have hUpos : (0 : ℝ) ≤ 2 ^ lU * sc eU N := le_of_lt (mul_pos (by positivity) (dps_sc_pos hN2 _))
      have hstep : N * sc eH N * B ^ 2 * (4 * (2 ^ lU * sc eU N)) * min 1 ((4 * (2 ^ lU * sc eU N)) ^ 3)
          ≤ (2 ^ lU * sc eU N) * (N * sc eH N * B ^ 2 * 4) := by
        have hHsp : (0 : ℝ) ≤ sc eH N := (dps_sc_pos hN2 _).le
        have hA0 : (0 : ℝ) ≤ N * sc eH N * B ^ 2 * (4 * (2 ^ lU * sc eU N)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hHsp) (sq_nonneg B)) (by linarith)
        have := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) ((4 * (2 ^ lU * sc eU N)) ^ 3)) hA0
        nlinarith [this]
      rw [max_eq_right hU']
      calc _ ≤ (2 ^ lU * sc eU N) * (N * sc eH N * B ^ 2 * 4) := hstep
        _ ≤ (2 ^ lU * sc eU N) * (1 / 2 * (mr * sc (-(1 / 1000) * eP) N)) :=
          mul_le_mul_of_nonneg_left (by linarith [hc2]) hUpos

end ChaosF.Proofs

end
