module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailDiffMean
public import ChaosF.Section7.Proofs.OutOTailConfidence
public import ChaosF.Section7.Proofs.ArrWeightedMainTail

/-! # Concentration of the averaged excess for the cutoff difference -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S7

private lemma out_o_tail_excess_change (u v : Pos) (τ : ℝ) :
    max 0 (‖u‖-τ) - max 0 (‖v‖-τ) ≤ ‖u-v‖ := by
  apply sub_le_iff_le_add.2
  apply max_le
  · exact add_nonneg (norm_nonneg _) (le_max_left _ _)
  · linarith only [norm_sub_norm_le u v, le_max_right (0 : ℝ) (‖v‖-τ)]

private lemma out_o_tail_average_change (μ : Measure Phase) [IsProbabilityMeasure μ]
    (u v : Phase → Pos) (hu : Measurable u) (hv : Measurable v) (τ M : ℝ)
    (huB : ∀ x, ‖u x‖ ≤ M) (hvB : ∀ x, ‖v x‖ ≤ M)
    (hi : Integrable (fun x => max 0 (‖u x‖-τ)) μ)
    (hi' : Integrable (fun x => max 0 (‖v x‖-τ)) μ) :
    (∫ x, max 0 (‖u x‖-τ) ∂μ) - (∫ x, max 0 (‖v x‖-τ) ∂μ) ≤
      ∫ x, ‖u x-v x‖ ∂μ := by
  have hdi : Integrable (fun x => ‖u x-v x‖) μ :=
    Integrable.mono' (integrable_const (M+M)) (hu.sub hv).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (huB x) (hvB x)))
  rw [← integral_sub hi hi']
  exact integral_mono (hi.sub hi') hdi (fun x => out_o_tail_excess_change (u x) (v x) τ)

private lemma out_o_tail_excess_replacement {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (D : Config N → Phase → Pos) (hD : Measurable (fun p : Config N × Phase => D p.1 p.2))
    (τ M : ℝ) (hB : ∀ Y x, ‖D Y x‖ ≤ M)
    (hI : ∀ Y, Integrable (fun x => max 0 (‖D Y x‖-τ)) μ)
    (Z Z' : Config N) :
    (∫ x, max 0 (‖D Z x‖-τ) ∂μ) - (∫ x, max 0 (‖D Z' x‖-τ) ∂μ) ≤
      ∫ x, ‖D Z x-D Z' x‖ ∂μ := by
  have hDm (Y : Config N) : Measurable (D Y) := by
    have hmap : Measurable (fun x : Phase => (Y,x)) := measurable_const.prodMk measurable_id
    exact hD.comp hmap
  exact out_o_tail_average_change μ (D Z) (D Z') (hDm Z) (hDm Z') τ M
    (hB Z) (hB Z') (hI Z) (hI Z')

theorem out_o_tail_diff_good (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ)
    (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (E : Env) (L : Restart N),
      E.Good pad Cf cf → E.T = T → L.I.InTime E.T → L.Outer →
      ∀ (b : Bool) (J : Finset (Fin N)) (w : ℝ → ℝ), Continuous w →
      (∀ u ∈ Icc L.I.a L.I.b, |w u| ≤ 1) →
      let μ := RepulsiveChaos.markLaw E.f (L.I.from' b)
      SampleGood a 1 (productLaw E.f (L.I.from' b) N)
        {Z | (∫⁻ x, ENNReal.ofReal
            (max 0 (‖out_o_diff E L.I b χ (rr L) (out_o_far N) w J Z x‖ - T0 L/8)) ∂μ) ≤
          ENNReal.ofReal (C*logScale N^3*(L.sq/scLam N))} := by
  obtain ⟨K, hK, n₁, hmean⟩ := out_o_tail_diff_mean χ hχ T pad Cf cf
  obtain ⟨C, hC, hchange⟩ := out_o_tail_change χ hχ T pad Cf cf
  obtain ⟨n₂, hconf⟩ := out_o_tail_confidence C a hC ha
  obtain ⟨n₃, hscale⟩ := out_o_far_scale K a hK ha
  refine ⟨K+1, by positivity, max 2 (max n₁ (max n₂ n₃)), ?_⟩
  intro N hN E L hE hT hI hO b J w hw hwB μ
  have hn : 2 ≤ N := by omega
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh : 0 < L.I.h := by rw [hO.1]; exact Real.rpow_pos_of_pos hn₀ _
  have hh₁ : L.I.h ≤ 1 := by
    rw [hO.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [sch1,powScale,eta])
  let r := rr L
  let d := out_o_far N
  let B := C*charge N*L.I.h*d
  let t := (a+2)*likelihoodScale N
  let ν := productLaw E.f (L.I.from' b) N
  have hq : 0 < charge N := inv_pos.mpr hn₀
  obtain ⟨_, hqr, hrd, hd₁, _⟩ := hscale (N := N) (by omega) L hO
  have hqd : charge N ≤ d := hqr.trans hrd
  have hd : 0 < d := hq.trans_le hqd
  have hr : 0 < r := hq.trans_le hqr
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts hE.data.toDensData _ (miss_padded hE hI (miss_from_mem hI b))).1
  let D := out_o_diff E L.I b χ r d w J
  let P (p : Config N × Phase) := max 0 (‖D p.1 p.2‖-T0 L/8)
  let F (Z : Config N) := ∫ x, P (Z,x) ∂μ
  obtain ⟨hRm,hRb,_⟩ := out_o_tail_meas χ hχ T pad Cf cf hn E L.I hE hT hI hh hh₁ r hqr
    (hrd.trans hd₁) b J w hw hwB
  obtain ⟨hDm,hDb,_⟩ := out_o_tail_meas χ hχ T pad Cf cf hn E L.I hE hT hI hh hh₁ d hqd hd₁ b J w hw hwB
  have hPm : Measurable P :=
    measurable_const.max ((hRm.sub hDm).norm.sub measurable_const)
  have hP₀ (p : Config N × Phase) : 0 ≤ P p := le_max_left _ _
  let M := 32*L.I.h/r^2 + 32*L.I.h/d^2
  have hT₀ : 0 ≤ T0 L := mul_nonneg (Real.rpow_nonneg hn₀.le _) (Real.sqrt_nonneg _)
  have hPb (p : Config N × Phase) : P p ≤ M := by
    have hD : ‖D p.1 p.2‖ ≤ M := (norm_sub_le _ _).trans (add_le_add (hRb _ _) (hDb _ _))
    refine max_le (by dsimp [M]; positivity) ?_
    linarith
  have hPi (Z : Config N) : Integrable (fun x => P (Z,x)) μ :=
    Integrable.mono' (integrable_const M)
      (hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hP₀ (Z,x))]
        exact hPb (Z,x))
  have hFm : Measurable F := (hPm.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have hFb (Z : Config N) : |F Z| ≤ M := by
    rw [abs_of_nonneg (integral_nonneg fun x => hP₀ (Z,x))]
    exact (integral_mono (hPi Z) (integrable_const M) (fun x => hPb (Z,x))).trans_eq (by simp)
  have hrep (Z Z' : Config N) (k : Fin N) (heq : ∀ i, i ≠ k → Z i = Z' i) :
      F Z - F Z' ≤ B+B := by
    have hm : Measurable (fun p : Config N × Phase => D p.1 p.2) := hRm.sub hDm
    have hDb' (Y : Config N) (x : Phase) : ‖D Y x‖ ≤ M :=
      (norm_sub_le _ _).trans (add_le_add (hRb Y x) (hDb Y x))
    have hv := out_o_tail_excess_replacement μ D hm (T0 L/8) M hDb' hPi Z Z'
    have hch : (∫ x, ‖D Z x-D Z' x‖ ∂μ) ≤ B :=
      hchange hn E L.I hE hT hI hh hh₁ r d hqr hrd hd₁ b J w hw hwB Z Z' k heq
    exact hv.trans (hch.trans (le_add_of_nonneg_right hB))
  obtain ⟨ht₁, hexp, hdev⟩ := hconf (N := N) (by omega) L hO
  have htail := arr_weighted_main_tail μ (fun _ => B) hB (sq_nonneg B) ht₁
    (fun _ => ⟨hB,le_rfl⟩) (integrable_const (B^2)) (by simp) N F hFm ⟨M, hFb⟩ hrep
  let Q := L.sq/scLam N
  have hQ : 0 ≤ Q := div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn₀.le _)
  have hlg : 1 ≤ logScale N^3 := one_le_pow₀ (st_logScale_one hn)
  have hcap : 0 ≤ (K+1)*logScale N^3*Q := mul_nonneg
    (mul_nonneg (by positivity) (zero_le_one.trans hlg)) hQ
  have hlevel : (∫ Z, F Z ∂ν) + 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤ (K+1)*logScale N^3*Q := by
    have hm := hmean (N := N) (by omega) E L hE hT hI hO b J w hw hwB
    have hlgQ := mul_le_mul_of_nonneg_right hlg hQ
    change (∫ Z, F Z ∂ν) ≤ K*logScale N^3*Q at hm
    change 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤ Q at hdev
    nlinarith only [hm, hdev, hlgQ]
  have hset : {Z | (∫⁻ x, ENNReal.ofReal (P (Z,x)) ∂μ) ≤ ENNReal.ofReal ((K+1)*logScale N^3*Q)} =
      {Z | F Z ≤ (K+1)*logScale N^3*Q} := by
    ext Z
    simp only [mem_setOf_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hPi Z) (Filter.Eventually.of_forall fun x => hP₀ (Z,x))]
    exact ENNReal.ofReal_le_ofReal_iff hcap
  change SampleGood a 1 ν {Z | (∫⁻ x, ENNReal.ofReal (P (Z,x)) ∂μ) ≤ ENNReal.ofReal ((K+1)*logScale N^3*Q)}
  rw [hset]
  refine ⟨measurableSet_le hFm measurable_const, ?_⟩
  rw [one_mul]
  refine (measure_mono (t := {Z | (∫ Y, F Y ∂ν) + 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) < F Z})
    (fun Z hZ => hlevel.trans_lt (lt_of_not_ge hZ))).trans ?_
  exact htail.trans (ENNReal.ofReal_le_ofReal (by simpa [neg_mul] using hexp))

end ChaosF.Proofs
