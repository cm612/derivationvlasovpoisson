module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailFar

/-! # Receiver-averaged excess at the far exterior cutoff -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S7
open scoped ENNReal

private theorem out_o_far_mean_entropy :
    ∃ n : ℕ, ∀ N ≥ n, (N : ℝ)^7 ≤ Real.exp (likelihoodScale N) := by
  obtain ⟨n, hn⟩ := pth_log_small 7 0.100315 1 (by norm_num)
  refine ⟨max n 2, fun N hN => ?_⟩
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hsmall := (div_le_iff₀ (Real.rpow_pos_of_pos hN₀ (0.100315 : ℝ))).mp (hn N (by omega))
  have hp : likelihoodScale N = (N : ℝ)^(0.100315 : ℝ) := by
    unfold likelihoodScale
    congr 1
    norm_num [eta]
  have hlog : Real.log (N:ℝ) ≤ logScale N := Real.log_le_log hN₀ (by linarith)
  have hle : 7*Real.log (N:ℝ) ≤ likelihoodScale N := by
    rw [hp]
    rw [pow_one] at hsmall
    linarith [Real.rpow_nonneg hN₀.le (0.100315 : ℝ)]
  calc
    (N : ℝ)^7 = Real.exp ((7 : ℕ) * Real.log (N:ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hN₀]
    _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hle)

private theorem out_o_far_mean_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {r M : ℝ} (hr : 0 < r)
    (hm : (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal M) :
    μ {x | ENNReal.ofReal r < f x} ≤ ENNReal.ofReal (M/r) := by
  rw [ENNReal.ofReal_div_of_pos hr]
  refine (measure_mono (t := {x | ENNReal.ofReal r ≤ f x}) (fun x hx => show ENNReal.ofReal r ≤ f x from le_of_lt hx)).trans ?_
  refine (meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hm _)

set_option maxHeartbeats 440000 in
theorem out_o_tail_far_mean (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (E : Env) (L : Restart N),
      E.Good pad Cf cf → E.T = T → L.I.InTime E.T → L.Outer →
      ∀ (b : Bool) (J : Finset (Fin N)) (w : ℝ → ℝ), Continuous w →
      (∀ u ∈ Icc L.I.a L.I.b, |w u| ≤ 1) →
      let μ := RepulsiveChaos.markLaw E.f (L.I.from' b)
      SampleGood a 1 (productLaw E.f (L.I.from' b) N)
        {Z | (∫⁻ x, ENNReal.ofReal (max 0
          (‖out_o_tail_Z E L.I b χ (out_o_far N) w J Z x‖ - T0 L/8)) ∂μ) ≤
            ENNReal.ofReal (L.sq/scLam N)} := by
  obtain ⟨n, hfar⟩ := out_o_tail_far χ hχ T pad Cf cf (a+2) (by linarith)
  obtain ⟨n', hent⟩ := out_o_far_mean_entropy
  refine ⟨max 6 (max n n'), ?_⟩
  intro N hN E L hE hT ht ho b J w hw hw₁ μ
  have hn₆ : 6 ≤ N := by omega
  have hn₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hh : 0 < L.I.h := by rw [ho.1]; exact Real.rpow_pos_of_pos hn₀ _
  have hh₁ : L.I.h ≤ 1 := by
    rw [ho.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [sch1,powScale,eta])
  have hqh : charge N ≤ L.I.h := by
    rw [ho.1, charge, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [sch1,powScale,eta])
  let d := out_o_far N
  have hqd : charge N ≤ d := by
    rw [charge, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hd₁ : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hlam₀ : 0 < scLam N := Real.rpow_pos_of_pos hn₀ _
  have hlam₁ : scLam N ≤ (N : ℝ) := by
    change (N:ℝ)^((108759 : ℤ)*eta) ≤ _
    simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta] : 108759*eta ≤ (1:ℝ))
  let r := L.sq/scLam N
  have hsq : charge N ≤ L.sq := by
    calc
      charge N = Real.sqrt (charge N ^ 2) := (Real.sqrt_sq hq.le).symm
      _ ≤ L.sq := Real.sqrt_le_sqrt (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hqh hq.le)
  have hr : 0 < r := div_pos (hq.trans_le hsq) hlam₀
  have hrl : (N:ℝ)⁻¹ ^ 2 ≤ r := by
    apply (le_div_iff₀ hlam₀).mpr
    have h := mul_le_mul_of_nonneg_left hlam₁ (sq_nonneg ((N:ℝ)⁻¹))
    have he : (N:ℝ)⁻¹ ^ 2 * N = charge N := by unfold charge; field_simp
    exact (h.trans_eq he).trans hsq
  let ν := productLaw E.f (L.I.from' b) N
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts hE.data.toDensData _ (miss_padded hE ht (miss_from_mem ht b))).1
  have : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  let A (Z : Config N) (x : Phase) := ‖out_o_tail_Z E L.I b χ d w J Z x‖
  let g (p : Config N × Phase) := ENNReal.ofReal (max 0 (A p.1 p.2 - T0 L/8))
  let G (Z : Config N) := ∫⁻ x, g (Z,x) ∂μ
  obtain ⟨hm,hb,_⟩ := out_o_tail_meas χ hχ T pad Cf cf (by omega) E L.I hE hT ht hh hh₁
    d hqd hd₁ b J w hw hw₁
  have hAm : Measurable (fun p : Config N × Phase => A p.1 p.2) := hm.norm
  have hgm : Measurable g := (measurable_const.max (hAm.sub measurable_const)).ennreal_ofReal
  have hG : Measurable G := hgm.lintegral_prod_right'
  have hT₀ : 0 ≤ T0 L/8 := by unfold T0 Restart.sq scGam powScale; positivity
  have hpow : (32 : ℝ) ≤ (N : ℝ)^2 :=
    (show (32 : ℝ) ≤ 6^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn₆) 2)
  have hcap (Z : Config N) (x : Phase) : A Z x ≤ (N:ℝ)^4 := by
    have dpos := hq.trans_le hqd
    calc
      _ ≤ 32*L.I.h/d^2 := hb Z x
      _ ≤ 32/(charge N)^2 := div_le_div₀ (by norm_num)
        (by simpa using mul_le_mul_of_nonneg_left hh₁ (by norm_num : (0:ℝ) ≤ 32))
        (by positivity) (pow_le_pow_left₀ hq.le hqd 2)
      _ = 32*(N:ℝ)^2 := by unfold charge; field_simp
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right hpow (sq_nonneg (N:ℝ))
        nlinarith only [he]
  let p := likelihoodScale N
  let U := (N : ℝ)^4 * (2*Real.exp (-(a+2)*p))
  have hmean (x : Phase) : (∫⁻ Z, g (Z,x) ∂ν) ≤ ENNReal.ofReal U := by
    let S := {Z | T0 L/8 < A Z x}
    have hmap : Measurable (fun Z : Config N => (Z,x)) := measurable_id.prodMk measurable_const
    have hmA := hAm.comp hmap
    have hS : MeasurableSet S := measurableSet_lt measurable_const hmA
    have hdom (Z : Config N) : g (Z,x) ≤ S.indicator (fun _ => ENNReal.ofReal ((N:ℝ)^4)) Z := by
      by_cases he : Z ∈ S
      · rw [indicator_of_mem he]
        exact ENNReal.ofReal_le_ofReal (max_le (by positivity)
          ((sub_le_self _ hT₀).trans (hcap Z x)))
      · rw [indicator_of_notMem he]
        have he' : A Z x ≤ T0 L/8 := le_of_not_gt he
        change ENNReal.ofReal (max 0 (A Z x - T0 L/8)) ≤ 0
        rw [max_eq_left (sub_nonpos.mpr he'), ENNReal.ofReal_zero]
    refine (lintegral_mono hdom).trans ?_
    rw [lintegral_indicator_const hS, show U = (N:ℝ)^4 * (2*Real.exp (-(a+2)*p)) from rfl,
      ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ bot_le
    simpa only [neg_mul] using hfar (by omega) E L hE hT ht ho b J x w hw hw₁
  have htotal : (∫⁻ Z, G Z ∂ν) ≤ ENNReal.ofReal U := by
    unfold G
    rw [lintegral_lintegral_swap hgm.aemeasurable]
    exact (lintegral_mono hmean).trans_eq (by simp)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hbudget : U/r ≤ Real.exp (-a*p) := by
    calc
      _ ≤ U/((N:ℝ)⁻¹^2) := div_le_div_of_nonneg_left hU (by positivity) hrl
      _ = (2*(N:ℝ)^6)*Real.exp (-(a+2)*p) := by unfold U; field_simp
      _ ≤ (N:ℝ)^7*Real.exp (-(a+2)*p) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have h₂ : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        rw [show (N:ℝ)^7 = (N:ℝ)^6*N from pow_succ _ _]
        simpa only [mul_comm (N:ℝ) ((N:ℝ)^6)] using mul_le_mul_of_nonneg_right h₂ (pow_nonneg hn₀.le 6)
      _ ≤ Real.exp p*Real.exp (-(a+2)*p) :=
        mul_le_mul_of_nonneg_right (hent N (by omega)) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hp : 0 ≤ p := Real.rpow_nonneg hn₀.le _
        linarith
  refine ⟨measurableSet_le hG measurable_const, ?_⟩
  rw [one_mul]
  have he : {Z | G Z ≤ ENNReal.ofReal r}ᶜ = {Z | ENNReal.ofReal r < G Z} := by ext Z; simp [not_le]
  change ν ({Z | G Z ≤ ENNReal.ofReal r}ᶜ) ≤ _
  rw [he]
  exact (out_o_far_mean_markov hG hr htotal).trans (ENNReal.ofReal_le_ofReal hbudget)

end ChaosF.Proofs
