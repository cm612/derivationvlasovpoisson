module

public import RieszChaos.ProofsB.Lead.CrzA
public import RieszChaos.ProofsB.Lead.CrpL
public import RieszChaos.ProofsB.Lead.CrfI
public import RieszChaos.ProofsB.Lead.CrcMain3
public import RieszChaos.Soft.Coefficient

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

lemma crz_good_meas (ρ : ℝ) : MeasurableSet (crsGood ρ) := by
  have c : Continuous (fun p : CrsVar => p.2.2) := continuous_snd.comp continuous_snd
  have c2 : Continuous (fun p : CrsVar => p.2.2 + (p.1.2 - p.2.1)) :=
    c.add ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
  have m1 : Measurable (fun p : CrsVar => ‖p.2.2‖) := (continuous_norm.comp c).measurable
  have m2 : Measurable (fun p : CrsVar => ‖p.2.2 + (p.1.2 - p.2.1)‖) :=
    (continuous_norm.comp c2).measurable
  have e : crsGood ρ = {p : CrsVar | ρ < ‖p.2.2‖} ∩ {p : CrsVar | ‖p.2.2‖ < ρ⁻¹} ∩
      {p : CrsVar | 2 * ρ < ‖p.2.2 + (p.1.2 - p.2.1)‖} := by
    ext p
    simp [crsGood, and_assoc]
  rw [e]
  exact ((measurableSet_lt measurable_const m1).inter (measurableSet_lt m1 measurable_const)).inter
    (measurableSet_lt measurable_const m2)

/-- The gap bound: `|∫ crsPhys - 2π I_r|` split over the good set and its complement. -/
lemma crz_gap {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {L : ℝ} (hL0 : 0 ≤ L)
    {Cc Cp Cf : ℝ}
    (hcompC : ∀ d r h ρ : ℝ, 0 < d → 0 < h → h ≤ 1 → r ∈ softTimeInterval T0 →
      r + h ∈ softTimeInterval T0 → 0 < ρ → ρ ≤ 1 → Cc * h ≤ ρ → 2 * d ≤ ρ * h →
      ∫ p in crsGood ρ, |crsPhys χ d f Φ r h p - crsFree f r p| ≤ Cc * h / ρ ^ 8)
    (hpbC : ∀ d r h : ℝ, 0 < d → 0 < h → h ≤ 1 / (L + 1) → r ∈ softTimeInterval T0 →
      r + h ∈ softTimeInterval T0 → ∫ p, |crsPhys χ d f Φ r h p| ≤ Cp ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → Cp * h ≤ ρ → ∫ p in (crsGood ρ)ᶜ, |crsPhys χ d f Φ r h p| ≤ Cp * ρ)
    (hfreeC : ∀ r ∈ softTimeInterval T0, Integrable (crsFree f r) ∧
      ∫ p, crsFree f r p = 2 * Real.pi * landauCoefficient f r ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∫ p in (crsGood ρ)ᶜ, |crsFree f r p| ≤ Cf * ρ)
    (d r h ρ : ℝ) (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / (L + 1))
    (hr : r ∈ softTimeInterval T0) (hrh : r + h ∈ softTimeInterval T0)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hCc : Cc * h ≤ ρ) (hCp : Cp * h ≤ ρ) (hdρ : 2 * d ≤ ρ * h) :
    |(∫ p, crsPhys χ d f Φ r h p) - 2 * Real.pi * landauCoefficient f r| ≤
      Cc * h / ρ ^ 8 + (Cp + Cf) * ρ := by
  have hh1 : h ≤ 1 := hhL.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hL0])
  obtain ⟨hIf, hfval, htail⟩ := hfreeC r hr
  obtain ⟨_, hpT⟩ := hpbC d r h hd hh hhL hr hrh
  have hIp : Integrable (crsPhys χ d f Φ r h) :=
    (crs_phys_eq hb hT0 hΦ hχ d r h hd hh hr hrh).1
  have hg : Integrable (fun p => crsPhys χ d f Φ r h p - crsFree f r p) := hIp.sub hIf
  have e1 : (∫ p, crsPhys χ d f Φ r h p) - 2 * Real.pi * landauCoefficient f r =
      ∫ p, (crsPhys χ d f Φ r h p - crsFree f r p) := by
    rw [integral_sub hIp hIf, hfval]
  rw [e1, ← integral_add_compl (crz_good_meas ρ) hg]
  have hGp : |∫ p in crsGood ρ, (crsPhys χ d f Φ r h p - crsFree f r p)| ≤ Cc * h / ρ ^ 8 := by
    have := hcompC d r h ρ hd hh hh1 hr hrh hρ0 hρ1 hCc hdρ
    calc |∫ p in crsGood ρ, (crsPhys χ d f Φ r h p - crsFree f r p)|
        ≤ ∫ p in crsGood ρ, |crsPhys χ d f Φ r h p - crsFree f r p| := abs_integral_le_integral_abs
      _ ≤ Cc * h / ρ ^ 8 := this
  have hCp' : |∫ p in (crsGood ρ)ᶜ, (crsPhys χ d f Φ r h p - crsFree f r p)| ≤ (Cp + Cf) * ρ := by
    calc |∫ p in (crsGood ρ)ᶜ, (crsPhys χ d f Φ r h p - crsFree f r p)|
        ≤ ∫ p in (crsGood ρ)ᶜ, |crsPhys χ d f Φ r h p - crsFree f r p| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p in (crsGood ρ)ᶜ, (|crsPhys χ d f Φ r h p| + |crsFree f r p|) :=
          integral_mono (hg.abs.integrableOn) ((hIp.abs.add hIf.abs).integrableOn)
            (fun p => abs_sub _ _)
      _ = (∫ p in (crsGood ρ)ᶜ, |crsPhys χ d f Φ r h p|) +
            ∫ p in (crsGood ρ)ᶜ, |crsFree f r p| :=
          integral_add (hIp.abs.integrableOn) (hIf.abs.integrableOn)
      _ ≤ Cp * ρ + Cf * ρ := add_le_add (hpT ρ hρ0 hρ1 hCp) (htail ρ hρ0 hρ1)
      _ = (Cp + Cf) * ρ := by ring
  exact (abs_add_le _ _).trans (add_le_add hGp hCp')

/-- Arithmetic, regime `ρ ≤ 1`. -/
lemma crz_arith_I {h t B ρ K Cc Cp Cf EC X : ℝ} (hh : 0 < h) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htpow : t ^ 12 = h) (hB0 : 0 ≤ B) (hK1 : 1 ≤ K) (hCc : Cc ≤ K) (hCp : Cp ≤ K)
    (hCf : Cf ≤ K) (hEC : 0 ≤ EC) (hρ0 : 0 < ρ) (hρK : K * t ≤ ρ) (hρsum : ρ ≤ K * t + 2 * B)
    (hX : X ≤ Cc * h / ρ ^ 8 + (Cp + Cf) * ρ) :
    EC * t + X ≤ (EC + K + 2 * K ^ 2 + 4 * K) * (t + B) := by
  have hK0 : 0 ≤ K := by linarith
  have hρt : t ≤ ρ := le_trans (le_mul_of_one_le_left ht0.le hK1) hρK
  have hpow11 : t ^ 11 ≤ ρ ^ 8 :=
    le_trans (pow_le_pow_of_le_one ht0.le ht1 (by norm_num : 8 ≤ 11)) (pow_le_pow_left₀ ht0.le hρt 8)
  have hhρ : h ≤ t * ρ ^ 8 := by
    rw [← htpow]
    calc t ^ 12 = t * t ^ 11 := by ring
      _ ≤ t * ρ ^ 8 := mul_le_mul_of_nonneg_left hpow11 ht0.le
  have hA : Cc * h / ρ ^ 8 ≤ K * t := by
    rw [div_le_iff₀ (pow_pos hρ0 8)]
    calc Cc * h ≤ K * h := mul_le_mul_of_nonneg_right hCc hh.le
      _ ≤ K * (t * ρ ^ 8) := mul_le_mul_of_nonneg_left hhρ hK0
      _ = K * t * ρ ^ 8 := by ring
  have hB' : (Cp + Cf) * ρ ≤ 2 * K * (K * t + 2 * B) := by
    have h2K : Cp + Cf ≤ 2 * K := by linarith
    calc (Cp + Cf) * ρ ≤ (2 * K) * ρ := mul_le_mul_of_nonneg_right h2K hρ0.le
      _ ≤ (2 * K) * (K * t + 2 * B) := mul_le_mul_of_nonneg_left hρsum (by linarith)
  have hsum : X ≤ K * t + 2 * K * (K * t + 2 * B) := hX.trans (add_le_add hA hB')
  have hpos : 0 ≤ (EC + K + 2 * K ^ 2) * B :=
    mul_nonneg (by have := sq_nonneg K; linarith) hB0
  have hpos2 : 0 ≤ K * t := mul_nonneg hK0 ht0.le
  calc EC * t + X ≤ EC * t + (K * t + 2 * K * (K * t + 2 * B)) := by linarith
    _ ≤ (EC + K + 2 * K ^ 2 + 4 * K) * (t + B) := by nlinarith [hpos, hpos2]

/-- Arithmetic, regime `ρ > 1`. -/
lemma crz_arith_II {t B K ρ EC X A : ℝ} (ht0 : 0 ≤ t) (hB0 : 0 ≤ B) (hK1 : 1 ≤ K)
    (hA0 : 0 ≤ A) (hEC : 0 ≤ EC) (hρ1 : 1 < ρ) (hρsum : ρ ≤ K * t + 2 * B) (hX : X ≤ A) :
    EC * t + X ≤ (EC + A * (K + 2)) * (t + B) := by
  have hK0 : 0 ≤ K := by linarith
  have h1 : 1 < (K + 2) * (t + B) := by nlinarith [mul_nonneg hK0 hB0]
  have h2 : A ≤ A * ((K + 2) * (t + B)) := le_mul_of_one_le_right hA0 h1.le
  calc EC * t + X ≤ EC * (t + B) + A * ((K + 2) * (t + B)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hEC) (hX.trans h2)
    _ = (EC + A * (K + 2)) * (t + B) := by ring

/-- The final bound on `h ∫ bSource bSource - 2π I_r`, with the two side bounds. -/
theorem crs_final {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hχ : SmoothCutoff χ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x x' : Pos,
      ‖rieszField 2 f t x - rieszField 2 f t x'‖ ≤ L * ‖x - x'‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r h : ℝ, 0 < d → d < 1 → 0 < h → h ≤ 1 / (L + 1) →
      r ∈ softTimeInterval T0 → r + h ∈ softTimeInterval T0 →
      |h * ∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f Φ r p.1 p.2 *
          SoftGrad.bSourceKernel χ d f Φ (r + h) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) - 2 * Real.pi * landauCoefficient f r|
        ≤ C * (h ^ (1 / 12 : ℝ) + d / h) ∧
      |∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f Φ r p.1 p.2 *
          SoftGrad.bSourceKernel χ d f Φ (r + h) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ C / h ∧
      ∫ p : Phase × Phase, (SoftGrad.bSourceKernel χ d f Φ r p.1 p.2) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C / d := by
  obtain ⟨Cc, hCc0, hcompC⟩ := crs_compare hb hT0 hΦ hχ
  obtain ⟨Cp, hCp0, hpb⟩ := crs_phys_bad_L hb hT0 hΦ hχ hL0 hL
  obtain ⟨Cf, hCf0, hfree⟩ := crs_free hb hT0
  obtain ⟨EC, hEC0, hdiffB⟩ := crz_diff hb hΦ hT0 hχ
  obtain ⟨C2, hC20, hsq⟩ := crz_sq_bound hb hΦ hT0 hχ
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |Cc| + |Cp| + |Cf| + 1 := ⟨_, rfl⟩
  have hac := abs_nonneg Cc
  have hap := abs_nonneg Cp
  have haf := abs_nonneg Cf
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hKc : Cc ≤ K := by rw [hKdef]; linarith [le_abs_self Cc]
  have hKp : Cp ≤ K := by rw [hKdef]; linarith [le_abs_self Cp]
  have hKf : Cf ≤ K := by rw [hKdef]; linarith [le_abs_self Cf]
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = |Cp| + 2 * Real.pi * |Cf| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (EC + K + 2 * K ^ 2 + 4 * K) + (EC + A * (K + 2))
      + (EC + |Cp|) + C2 := ⟨_, rfl⟩
  have hC1nn : 0 ≤ EC + K + 2 * K ^ 2 + 4 * K := by have := sq_nonneg K; linarith
  have hEAnn : 0 ≤ EC + A * (K + 2) := by
    have := mul_nonneg hA0 (by linarith : (0:ℝ) ≤ K + 2); linarith
  have hC1C : EC + K + 2 * K ^ 2 + 4 * K ≤ C := by rw [hCdef]; linarith
  have hEAC : EC + A * (K + 2) ≤ C := by rw [hCdef]; linarith
  have hECpC : EC + Cp ≤ C := by rw [hCdef]; linarith [le_abs_self Cp]
  have hC2C : C2 ≤ C := by rw [hCdef]; linarith
  have hC0 : 0 ≤ C := le_trans (by linarith) hC2C
  refine ⟨C, hC0, ?_⟩
  intro d r h hd hd1 hh hhL hr hrh
  have hh1 : h ≤ 1 := by
    have h1 : 1 / (L + 1) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = h ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact Real.rpow_pos_of_pos hh _
  have ht1 : t ≤ 1 := by rw [htdef]; exact Real.rpow_le_one hh.le hh1 (by norm_num)
  have htpow : t ^ 12 = h := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
  have hht : h ≤ t := by
    have := pow_le_pow_of_le_one ht0.le ht1 (by norm_num : 1 ≤ 12)
    rw [pow_one, htpow] at this
    exact this
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = d / h := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact div_nonneg hd.le hh.le
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = max (K * t) (2 * B) := ⟨_, rfl⟩
  have hKt0 : 0 ≤ K * t := mul_nonneg hK0 ht0.le
  have hρ0 : 0 < ρ := by
    rw [hρdef]; exact lt_of_lt_of_le (mul_pos (by linarith) ht0) (le_max_left _ _)
  have hρK : K * t ≤ ρ := by rw [hρdef]; exact le_max_left _ _
  have hρB : 2 * B ≤ ρ := by rw [hρdef]; exact le_max_right _ _
  have hρsum : ρ ≤ K * t + 2 * B := by
    rw [hρdef]; exact max_le (by linarith) (by linarith)
  have hdρ : 2 * d ≤ ρ * h := by
    have e : 2 * B * h = 2 * d := by rw [hBdef]; field_simp
    have := mul_le_mul_of_nonneg_right hρB hh.le
    linarith
  have hCc_h : Cc * h ≤ ρ :=
    le_trans (mul_le_mul_of_nonneg_right hKc hh.le) (le_trans (mul_le_mul_of_nonneg_left hht hK0) hρK)
  have hCp_h : Cp * h ≤ ρ :=
    le_trans (mul_le_mul_of_nonneg_right hKp hh.le) (le_trans (mul_le_mul_of_nonneg_left hht hK0) hρK)
  have hfreeC : ∀ r ∈ softTimeInterval T0, Integrable (crsFree f r) ∧
      ∫ p, crsFree f r p = 2 * Real.pi * landauCoefficient f r ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∫ p in (crsGood ρ)ᶜ, |crsFree f r p| ≤ Cf * ρ :=
    fun r hr => ⟨(hfree r hr).1, (hfree r hr).2.1, (hfree r hr).2.2.2⟩
  have hLr0 : 0 ≤ landauCoefficient f r :=
    landauCoefficient_nonneg (fun x v => (SoftProfileCoulomb.positive_at hb hr (x, v)).le)
  have hLrf : landauCoefficient f r ≤ Cf := (hfree r hr).2.2.1
  have hIabs0 := (hpb d r h hd hh hhL hr hrh).1
  have hQ := (crs_phys_eq hb hT0 hΦ hχ d r h hd hh hr hrh).2
  set P := ∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f Φ r p.1 p.2 *
      SoftGrad.bSourceKernel χ d f Φ (r + h) p.1 p.2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) with hPdef
  set Q := ∫ p : Phase × Phase, crsSym χ d f Φ r p.1 p.2 * crsSym χ d f Φ (r + h) p.1 p.2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) with hQdef
  set I := ∫ p, crsPhys χ d f Φ r h p with hIdef
  set L2 := landauCoefficient f r with hL2def
  have hdiffB' : |P - Q| ≤ EC := hdiffB d hd hd1 r hr (r + h) hrh
  have hIabs : |I| ≤ Cp := (abs_integral_le_integral_abs).trans hIabs0
  have hX : |h * P - 2 * Real.pi * L2| ≤ EC * t + |I - 2 * Real.pi * L2| := by
    have hdec : h * P - 2 * Real.pi * L2 = h * (P - Q) + (I - 2 * Real.pi * L2) := by
      rw [mul_sub, hQ]; ring
    have e1 : |h * (P - Q)| ≤ EC * t := by
      rw [abs_mul, abs_of_pos hh, mul_comm EC t]
      exact (mul_le_mul_of_nonneg_left hdiffB' hh.le).trans (mul_le_mul_of_nonneg_right hht hEC0)
    rw [hdec]
    exact (abs_add_le _ _).trans (add_le_add e1 le_rfl)
  have hmain : |h * P - 2 * Real.pi * L2| ≤ C * (t + B) := by
    by_cases hreg : ρ ≤ 1
    · have hgap := crz_gap hb hΦ hT0 hχ hL0 hcompC hpb hfreeC d r h ρ hd hh hhL hr hrh hρ0 hreg
        hCc_h hCp_h hdρ
      have hcr := crz_arith_I hh ht0 ht1 htpow hB0 hK1 hKc hKp hKf hEC0 hρ0 hρK hρsum hgap
      exact (hX.trans (hcr.trans (mul_le_mul_of_nonneg_right hC1C (by linarith))))
    · have hρ1 : 1 < ρ := not_le.mp hreg
      have hXA : |I - 2 * Real.pi * L2| ≤ A := by
        have h1 := abs_add_le I (-(2 * Real.pi * L2))
        rw [abs_neg, ← sub_eq_add_neg] at h1
        have hLbd : |2 * Real.pi * L2| ≤ 2 * Real.pi * |Cf| := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hLr0)]
          exact mul_le_mul_of_nonneg_left (hLrf.trans (le_abs_self Cf)) (by positivity)
        rw [hAdef]
        linarith [le_abs_self Cp]
      have hcr := crz_arith_II ht0.le hB0 hK1 hA0 hEC0 hρ1 hρsum hXA
      exact (hX.trans (hcr.trans (mul_le_mul_of_nonneg_right hEAC (by linarith))))
  have hQabs : |Q| ≤ Cp / h := by
    have e : |Q| * h = |I| := by
      rw [← hQ, abs_mul, abs_of_pos hh]; ring
    rw [le_div_iff₀ hh]; linarith
  have hPQ : |P| ≤ EC + Cp / h := by
    have := abs_add_le (P - Q) Q
    rw [sub_add_cancel] at this
    linarith [hdiffB', hQabs]
  have hECh : EC ≤ EC / h := by
    rw [le_div_iff₀ hh]; exact mul_le_of_le_one_right hEC0 hh1
  have hsumC : EC + Cp / h ≤ C / h := by
    have := div_le_div_of_nonneg_right hECpC hh.le
    rw [add_div] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← htdef, ← hBdef]
    exact hmain.trans (mul_le_mul_of_nonneg_left (le_refl _) hC0)
  · exact hPQ.trans hsumC
  · exact (hsq d hd hd1 r hr).trans (div_le_div_of_nonneg_right hC2C hd.le)

end RieszChaos.ProofsB
