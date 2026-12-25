module

public import ChaosF.Section7.Proofs.OutFarSpeed
public import ChaosF.Section7.Proofs.ArrVisitBallMean
public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section6.Proofs.CoarseLawTransport

/-! # Position tube mass on a bounded time window -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory
open scoped ENNReal

private lemma arr_tube_time_mesh {l r δ : ℝ} (hlr : l ≤ r) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ (r - l) / δ + 2 ∧
      (∀ t ∈ S, t ∈ Icc l r) ∧
      ∀ t ∈ Icc l r, ∃ v ∈ S, |t - v| ≤ δ := by
  classical
  let n := ⌈(r - l) / δ⌉₊
  let node (j : ℕ) := min r (l + (j : ℝ) * δ)
  let S := (range (n + 1)).image node
  refine ⟨S, ?_, ?_, ?_⟩
  · have hc : S.card ≤ n + 1 := card_image_le.trans_eq (card_range _)
    have hc' : (S.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hc
    have hn : (n : ℝ) < (r - l) / δ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlr) hδ.le)
    linarith
  · intro t ht
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    exact ⟨le_min hlr (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  · intro t ht
    obtain ⟨j, hj, htj, hjt⟩ := vp_mesh_index l (r - l) δ t hδ ht.1 (by linarith [ht.2])
    refine ⟨node j, mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, ?_⟩
    have hleft : t ≤ node j := le_min ht.2 htj
    have hright : node j ≤ t + δ := (min_le_right _ _).trans hjt
    rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
    linarith

theorem arr_tube_window {pad Cf cf : ℝ} {E : Env} (hE : E.Good pad Cf cf)
    {s l r τ y U : ℝ} (hs : s ∈ Icc 0 E.T) (hl : l ∈ Icc 0 E.T)
    (hr : r ∈ Icc 0 E.T) (hlr : l ≤ r) (hy : 0 < y)
    (hU : 1 + Cf * E.T ≤ U) (w : Phase) (hlen : (r - l) * (1 + ‖w.2‖) ≤ τ) :
    ∃ G : Set Phase, MeasurableSet G ∧
      RepulsiveChaos.markLaw E.f s G ≤ ENNReal.ofReal
        (375 * coarseMassK Cf cf * U * (τ * y ^ 2 + y ^ 3)) ∧
      ∀ z : Phase, ‖z.2‖ ≤ U →
        (∃ t ∈ Icc l r, ‖(E.φ t s w).1 - (E.φ t s z).1‖ ≤ 4 * y) → z ∈ G := by
  classical
  let K := coarseMassK Cf cf
  have hK : 0 ≤ K := coarseMassK_nonneg Cf cf hE.data.C_pos.le
  have hT : 0 ≤ E.T := hs.1.trans hs.2
  have hC : 0 ≤ Cf * E.T := mul_nonneg hE.data.C_pos.le hT
  have hU₁ : 1 ≤ U := by linarith
  let A := 3 * U + ‖w.2‖
  have hA : 0 < A := by unfold A; linarith [norm_nonneg w.2]
  let δ := y / A
  have hδ : 0 < δ := div_pos hy hA
  obtain ⟨S, hSc, hSm, hmesh⟩ := arr_tube_time_mesh hlr hδ
  have hsub : Icc l r ⊆ Icc 0 E.T := Icc_subset_Icc hl.1 hr.2
  let μ := RepulsiveChaos.markLaw E.f s
  let Ball (t : ℝ) : Set Phase := {z | ‖z.1 - (E.φ t s w).1‖ ≤ 5 * y}
  let B (t : ℝ) : Set Phase := E.φ t s ⁻¹' Ball t
  let G := ⋃ t ∈ S, B t
  have hball (t : ℝ) : MeasurableSet (Ball t) :=
    measurableSet_le (continuous_fst.sub continuous_const).norm.measurable measurable_const
  have hpad (t : ℝ) (ht : t ∈ Icc 0 E.T) : t ∈ paddedWindow E.T pad := by
    exact ⟨by linarith [ht.1, hE.data.pad_pos], by linarith [ht.2, hE.data.pad_pos]⟩
  have htransport (t : ℝ) (ht : t ∈ S) :=
    coarse_reference_transport hE.data hE.flow (hpad s hs)
      (hpad t (hsub (hSm t ht)))
  have hm (t : ℝ) (ht : t ∈ S) : μ (B t) ≤ ENNReal.ofReal (K * (5 * y)^3) := by
    change μ (E.φ t s ⁻¹' Ball t) ≤ _
    rw [← Measure.map_apply (htransport t ht).1.measurable (hball t), (htransport t ht).2]
    exact arr_visit_first_mark_ball hE.data (hpad t (hsub (hSm t ht))) _ (by positivity)
  refine ⟨G, S.measurableSet_biUnion (fun t ht => (hball t).preimage (htransport t ht).1.measurable), ?_, ?_⟩
  · have hAupper : A ≤ 3 * U * (1 + ‖w.2‖) := by
      unfold A
      nlinarith only [mul_le_mul_of_nonneg_right hU₁ (norm_nonneg w.2), norm_nonneg w.2]
    have hAT : (r - l) * A ≤ 3 * U * τ := by
      calc
        _ ≤ (r - l) * (3 * U * (1 + ‖w.2‖)) := mul_le_mul_of_nonneg_left hAupper (sub_nonneg.mpr hlr)
        _ = 3 * U * ((r - l) * (1 + ‖w.2‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by positivity)
    have hcard : (S.card : ℝ) * y ≤ 3 * U * (τ + y) := by
      have hh := mul_le_mul_of_nonneg_right hSc hy.le
      have hEq : ((r-l) / δ + 2) * y = (r-l) * A + 2*y := by
        unfold δ
        field_simp
      rw [hEq] at hh
      nlinarith only [hh, hAT, mul_le_mul_of_nonneg_right hU₁ hy.le, hy.le]
    calc
      μ G ≤ ∑ t ∈ S, μ (B t) := measure_biUnion_finset_le S B
      _ ≤ ∑ _t ∈ S, ENNReal.ofReal (K * (5*y)^3) := sum_le_sum hm
      _ = ENNReal.ofReal ((S.card : ℝ) * (K * (5*y)^3)) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 125 * K * y^2 by positivity)
        unfold K at h ⊢
        convert h using 1 <;> ring)
  · rintro z hz ⟨t, ht, hhit⟩
    obtain ⟨v, hv, htv⟩ := hmesh t ht
    have htv' : |v - t| ≤ δ := by rwa [abs_sub_comm]
    have hwMove := out_ref_position_modulus hE hs w (hsub (hSm v hv)) (hsub ht)
    have hzMove := out_ref_position_modulus hE hs z (hsub (hSm v hv)) (hsub ht)
    have hM : (‖w.2‖ + Cf * E.T) + (‖z.2‖ + Cf * E.T) ≤ A := by unfold A; linarith
    have hmove : ‖(E.φ v s w).1 - (E.φ t s w).1‖ +
        ‖(E.φ v s z).1 - (E.φ t s z).1‖ ≤ y := by
      calc
        _ ≤ ((‖w.2‖ + Cf * E.T) + (‖z.2‖ + Cf * E.T)) * |v - t| := by rw [add_mul]; exact add_le_add hwMove hzMove
        _ ≤ A * δ := mul_le_mul hM htv' (abs_nonneg _) hA.le
        _ = y := by unfold δ; field_simp
    refine Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, ?_⟩⟩
    change ‖(E.φ v s z).1 - (E.φ v s w).1‖ ≤ 5*y
    rw [norm_sub_rev]
    have he : (E.φ v s w).1 - (E.φ v s z).1 =
        ((E.φ v s w).1 - (E.φ t s w).1 + ((E.φ t s w).1 - (E.φ t s z).1)) -
          ((E.φ v s z).1 - (E.φ t s z).1) := by abel
    rw [he]
    linarith [norm_sub_le
      ((E.φ v s w).1 - (E.φ t s w).1 + ((E.φ t s w).1 - (E.φ t s z).1))
      ((E.φ v s z).1 - (E.φ t s z).1),
      norm_add_le ((E.φ v s w).1 - (E.φ t s w).1) ((E.φ t s w).1 - (E.φ t s z).1)]

end ChaosF.Proofs
