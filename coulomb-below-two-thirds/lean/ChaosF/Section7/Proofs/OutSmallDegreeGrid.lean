module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutSmallDegreeMean
public import ChaosF.Section4.Proofs.CappedGrid

/-! # Finite grid weights for the small-pair degree tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory S7
open scoped ENNReal

private lemma out_small_degree_triangle (x y z : Pos) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  convert norm_add_le (x - y) (y - z) using 2
  abel

theorem out_small_degree_grid (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
        ∀ b, ∀ y ∈ Icc I.d I.h, ∀ u, y / I.h ≤ u →
          let μ := RepulsiveChaos.markLaw E.f (I.from' b)
          ∃ W : TubeIndex → Phase → ℝ,
            (∀ g, Measurable (W g) ∧ (∀ w, 0 ≤ W g w ∧ W g w ≤ 1) ∧
              (∫ w, W g w ∂μ) ≤ C / (N : ℝ) ∧
              (∫⁻ w, ENNReal.ofReal (W g w) ∂μ) ≤ ENNReal.ofReal (C / (N : ℝ))) ∧
            ∀ z : Phase, ‖z‖ ≤ (N : ℝ) ^ 3 → ∃ g ∈ tubeGrid N, ∀ w,
              I.pr E b z w ≤ y → ‖z.2 - w.2‖ ≤ u →
                1 ≤ (1 + (N : ℝ) * I.h * y ^ 2 * u ^ 4) * W g w := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨C, hC, Nm, hmean⟩ := out_small_degree_mean_wide T pad Cf cf
  obtain ⟨Ns, hsmall⟩ := ratio_small_steps (1 + Cf) (by linarith)
  refine ⟨64 * C, by positivity, Nm + Ns, ?_⟩
  intro E hE hET N hN hN2 I hIs hd ht b y hy u hu
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  have htE : I.InTime E.T := hET.symm ▸ ht
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData _
    (miss_padded hE htE (miss_from_mem htE b))).1
  obtain ⟨hh, hh1, hd₀, _, _⟩ := miss_step_scales I hN2 hIs
  have hsm : (1 + Cf) * I.h ≤ 1 / 2 := (hsmall N (by omega) hN2 I hIs).1.trans (by norm_num)
  have hy₀ : 0 < y := hd₀.trans_le hy.1
  have hu₀ : 0 < u := (div_pos hy₀ hh).trans_le hu
  have hyu : y ≤ u := (le_div_iff₀ hh).mpr (by linarith [mul_le_of_le_one_right hy₀.le hh1]) |>.trans hu
  let center (g : TubeIndex) : Phase := (tubeIntercept N g, tubeVelocity N g)
  have h2u : (2 * y) / I.h ≤ 2 * u := by rw [mul_div_assoc]; gcongr
  choose G hG hmass hcover using fun g : TubeIndex => hmean E hE hET N (by omega) hN2 I hIs hd ht b
    (center g) (2 * y) (by positivity) (2 * u) h2u
  let B := 1 + (N : ℝ) * I.h * y ^ 2 * u ^ 4
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let W (g : TubeIndex) := (G g).indicator (fun _ : Phase => B⁻¹)
  have hW (g : TubeIndex) (w : Phase) : 0 ≤ W g w ∧ W g w ≤ 1 := by
    by_cases hw : w ∈ G g
    · simp only [W, indicator_of_mem hw]
      exact ⟨inv_nonneg.mpr hB₀.le, inv_le_one_of_one_le₀ hB⟩
    · simp [W, indicator_of_notMem hw]
  have hInt (g : TubeIndex) : (∫ w, W g w ∂μ) ≤ 64 * C / (N : ℝ) := by
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    change (∫ w, W g w ∂μ) ≤ _
    rw [show W g = (G g).indicator (fun _ : Phase => B⁻¹) from rfl,
      integral_indicator_const _ (hG g), smul_eq_mul, measureReal_def, ← div_eq_mul_inv]
    apply (div_le_iff₀ hB₀).2
    refine (hmass g).trans ?_
    change C * I.h * (2 * y) ^ 2 * (2 * u) ^ 4 ≤ 64 * C / (N : ℝ) * B
    unfold B
    field_simp [hn.ne']
    nlinarith only [show 0 ≤ 64 * C from by positivity]
  have hWm (g : TubeIndex) : Measurable (W g) := measurable_const.indicator (hG g)
  refine ⟨W, fun g => ⟨hWm g, hW g, hInt g, ?_⟩, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (hInt g)
    · exact Integrable.mono' (integrable_const (1 : ℝ)) (hWm g).aestronglyMeasurable
        (ae_of_all _ fun w => by simpa [Real.norm_of_nonneg (hW g w).1] using (hW g w).2)
    · exact ae_of_all _ fun w => (hW g w).1
  · intro z hz
    have hz₁ := (norm_fst_le z).trans hz
    have hz₂ := (norm_snd_le z).trans hz
    have hn₃ : 0 ≤ (N : ℝ) ^ 3 := by positivity
    obtain ⟨i, hi, hi'⟩ := tube_round_vec N hN2 z.1 (hz₁.trans (by linarith))
    obtain ⟨j, hj, hj'⟩ := tube_round_vec N hN2 z.2 (hz₂.trans (by linarith))
    let g : TubeIndex := ((i, j), 0)
    have hg : g ∈ tubeGrid N := by
      unfold g tubeGrid
      exact mem_product.mpr ⟨mem_product.mpr ⟨hi, hj⟩, Finset.mem_Icc.mpr (by constructor <;> omega)⟩
    have hzw : ‖z - center g‖ ≤ tubeMesh N := by rw [Prod.norm_def]; exact max_le hi' hj'
    have hmesh := (tube_mesh_bounds N hN2 I.d I.d (capped_d_ge_inv I hN2 hIs) le_rfl).1
    have hdy : 2 * tubeMesh N ≤ y := by linarith [tube_mesh_pos N hN2, hy.1]
    have hdu : tubeMesh N ≤ u := by linarith [tube_mesh_pos N hN2, hyu]
    refine ⟨g, hg, ?_⟩
    intro w hpr hw
    obtain ⟨t, ht', htmin⟩ := (ratio_price_min I E hE htE hN2 b z w).2.2.2
    have hx : ‖(I.path E b t z).1 - (I.path E b t w).1‖ ≤ y :=
      (le_max_right _ _).trans (htmin.symm ▸ hpr)
    have hdist : ‖(I.path E b t (center g)).1 - (I.path E b t z).1‖ ≤ y := by
      rw [norm_sub_rev]
      exact (norm_fst_le (I.path E b t z - I.path E b t (center g))).trans
        ((capped_reference_lip I E hE htE hsm b z (center g) t ht').trans
          ((mul_le_mul_of_nonneg_left hzw (by norm_num)).trans hdy))
    have hpr' : I.pr E b (center g) w ≤ 2 * y := by
      unfold Step.pr
      let r (s : ℝ) := max (E.ε N) ‖(I.path E b s (center g)).1 - (I.path E b s w).1‖
      have hlow : BddBelow (r '' Icc I.a I.b) := by
        refine ⟨E.ε N, ?_⟩
        rintro _ ⟨s, _, rfl⟩
        exact le_max_left _ _
      have hle : sInf (r '' Icc I.a I.b) ≤ r t := csInf_le hlow ⟨t, ht', rfl⟩
      refine hle.trans (max_le ?_ ?_)
      · have hε : E.ε N ≤ y := (le_max_left _ _).trans (htmin.symm ▸ hpr)
        linarith
      · linarith [out_small_degree_triangle (I.path E b t (center g)).1 (I.path E b t z).1 (I.path E b t w).1]
    have hw' : ‖(center g).2 - w.2‖ ≤ 2 * u := by
      have hz' : ‖(center g).2 - z.2‖ ≤ u := by rw [norm_sub_rev]; exact hj'.trans hdu
      linarith [out_small_degree_triangle (center g).2 z.2 w.2]
    have hmem := hcover g w hpr' hw'
    change 1 ≤ B * (G g).indicator (fun _ : Phase => B⁻¹) w
    rw [indicator_of_mem hmem, mul_inv_cancel₀ hB₀.ne']

end ChaosF.Proofs
