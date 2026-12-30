module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailChange
public import ChaosF.Section7.Proofs.OutOTailFarScale

/-! # Mean excess of the centered difference between two tail cutoffs -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S7

private lemma out_o_diff_excess (v v' : Pos) {t : ℝ} (ht : 0 < t) :
    max 0 (‖v-v'‖-t) ≤ (2/t)*(‖v‖^2+‖v'‖^2) := by
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ ht).2
  have hl : max 0 (‖v-v'‖-t)*t ≤ ‖v-v'‖^2 := by
    rw [max_mul_of_nonneg _ _ ht.le]
    apply max_le
    · simp
    · nlinarith only [sq_nonneg (‖v-v'‖-t), sq_nonneg ‖v-v'‖, sq_nonneg t]
  have hs : ‖v-v'‖^2 ≤ (‖v‖+‖v'‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  exact (hl.trans hs).trans (by nlinarith only [sq_nonneg (‖v‖-‖v'‖)])

theorem out_o_tail_diff_mean (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (E : Env) (L : Restart N),
      E.Good pad Cf cf → E.T = T → L.I.InTime E.T → L.Outer →
      ∀ (b : Bool) (J : Finset (Fin N)) (w : ℝ → ℝ), Continuous w →
      (∀ u ∈ Icc L.I.a L.I.b, |w u| ≤ 1) →
      let μ := RepulsiveChaos.markLaw E.f (L.I.from' b)
      (∫ Z, (∫ x, max 0 (‖out_o_diff E L.I b χ (rr L) (out_o_far N) w J Z x‖ - T0 L/8) ∂μ)
        ∂productLaw E.f (L.I.from' b) N) ≤ C*logScale N^3*(L.sq/scLam N) := by
  obtain ⟨C, hC, hsecond⟩ := out_o_tail_second χ hχ T pad Cf cf
  obtain ⟨n, hscale⟩ := out_o_far_scale C 1 hC zero_lt_one
  refine ⟨32*C, by positivity, max 2 n, ?_⟩
  intro N hN E L hE hT hI hO b J w hw hwB μ
  have hN₂ : 2 ≤ N := by omega
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh : 0 < L.I.h := by rw [hO.1]; exact Real.rpow_pos_of_pos hn₀ _
  have hh₁ : L.I.h ≤ 1 := by
    rw [hO.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [sch1,powScale,eta])
  let r := rr L
  let d := out_o_far N
  let t := T0 L/8
  let ν := productLaw E.f (L.I.from' b) N
  obtain ⟨_, hqr, hrd, hd₁, _⟩ := hscale (N := N) (by omega) L hO
  have hqd : charge N ≤ d := hqr.trans hrd
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hsq : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hh)
  have hGam : 0 < scGam N := Real.rpow_pos_of_pos hn₀ _
  have hLam : 0 < scLam N := Real.rpow_pos_of_pos hn₀ _
  have hLamGam : scLam N ≤ scGam N := by
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [scLam,scGam,powScale,eta])
  have ht : 0 < t := by
    unfold t T0
    positivity
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts hE.data.toDensData _ (miss_padded hE hI (miss_from_mem hI b))).1
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  let R (p : Config N × Phase) := out_o_tail_Z E L.I b χ r w J p.1 p.2
  let D (p : Config N × Phase) := out_o_tail_Z E L.I b χ d w J p.1 p.2
  obtain ⟨hRm,hRb,_⟩ := out_o_tail_meas χ hχ T pad Cf cf hN₂ E L.I hE hT hI hh hh₁ r hqr
    (hrd.trans hd₁) b J w hw hwB
  obtain ⟨hDm,hDb,_⟩ := out_o_tail_meas χ hχ T pad Cf cf hN₂ E L.I hE hT hI hh hh₁ d hqd hd₁ b J w hw hwB
  let H (p : Config N × Phase) := (2/t)*(‖R p‖^2+‖D p‖^2)
  have hH : Measurable H := ((hRm.norm.pow_const 2).add (hDm.norm.pow_const 2)).const_mul (2/t)
  have hHb (p : Config N × Phase) : H p ≤ (2/t)*((32*L.I.h/r^2)^2+(32*L.I.h/d^2)^2) :=
    mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hRb p.1 p.2) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hDb p.1 p.2) 2)) (by positivity)
  have hH₀ (p : Config N × Phase) : 0 ≤ H p := by unfold H; positivity
  have hHi : Integrable H (ν.prod μ) := Integrable.mono' (integrable_const _)
    hH.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_of_nonneg (hH₀ p)]
      exact hHb p))
  let P (p : Config N × Phase) := max 0 (‖R p-D p‖-t)
  have hPm : Measurable P := measurable_const.max ((hRm.sub hDm).norm.sub measurable_const)
  have hPi : Integrable P (ν.prod μ) := hHi.mono' hPm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact out_o_diff_excess (R p) (D p) ht)
  have hpoint (x : Phase) :
      (∫ Z, H (Z,x) ∂ν) ≤ (2/t)*(2*(C*logScale N^3*charge N*L.I.h)) := by
    have hi (e : ℝ) (hm : Measurable (Function.uncurry (out_o_tail_Z E L.I b χ e w J)))
        (hb : ∀ Z x, ‖out_o_tail_Z E L.I b χ e w J Z x‖ ≤ 32*L.I.h/e^2) :
        Integrable (fun Z => ‖out_o_tail_Z E L.I b χ e w J Z x‖^2) ν := by
      refine Integrable.mono' (integrable_const ((32*L.I.h/e^2)^2))
        (((hm.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun Z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb Z x) 2
    simp only [H, R, D, integral_const_mul]
    rw [integral_add (hi r hRm hRb) (hi d hDm hDb)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hr := hsecond hN₂ E L.I hE hT hI hh hh₁ r hqr (hrd.trans hd₁) b J x w hw hwB
    have hd := hsecond hN₂ E L.I hE hT hI hh hh₁ d hqd hd₁ b J x w hw hwB
    exact (add_le_add hr hd).trans_eq (by ring)
  change (∫ Z, (∫ x, P (Z,x) ∂μ) ∂ν) ≤ _
  have hm := integral_mono hPi hHi (fun p => out_o_diff_excess (R p) (D p) ht)
  have hfub : (∫ Z, ∫ x, H (Z,x) ∂μ ∂ν) = ∫ x, ∫ Z, H (Z,x) ∂ν ∂μ :=
    integral_integral_swap hHi
  rw [integral_prod P hPi, integral_prod H hHi, hfub] at hm
  refine hm.trans ((integral_mono hHi.swap.integral_prod_left (integrable_const _) hpoint).trans ?_)
  rw [integral_const, probReal_univ, one_smul]
  have hqhs : charge N*L.I.h = L.sq^2 := (Real.sq_sqrt (mul_nonneg hq.le hh.le)).symm
  have htEq : t = scGam N * L.sq / 8 := rfl
  have hlog := st_logScale_one hN₂
  calc
    _ = 32*C*logScale N^3*(L.sq/scGam N) := by
      rw [mul_assoc (C*logScale N^3), hqhs, htEq]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hsq.le hLam hLamGam) (by positivity)

end ChaosF.Proofs
