module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpCtrW
public import ChaosF.Section4.Proofs.TrpCtrU
public import ChaosF.Section4.Proofs.TrpCtr
public import ChaosF.Section4.Proofs.TrpCtrB
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.TrpBounds
public import ChaosF.Section4.Proofs.TrpPassB
public import ChaosF.Section4.Proofs.TrpPassN
public import ChaosF.Section4.Proofs.TrpTop
public import ChaosF.Section4.Proofs.TrpCen
public import ChaosF.Section4.Proofs.TrpPassC
public import ChaosF.Section4.Proofs.TrpMeanKerA

/-! # `triple_sum_test`, the centred part: transfer of `trp_cen`, the colour identity and the crude bound (helper prefix `ctr_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology
open scoped ENNReal

/-- `trp_cen` at confidence `A` and exponents `γ = 20000 η`, `θ = 100315 η`, for one `N`. -/
def CtrCenAt (N : ℕ) (A η : ℝ) : Prop :=
  ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)) (P : (Fin N → Phase) → ℝ → Fin N → Pos) (h : ℝ)
    (C A' B : Finset (Fin N)) (MB PB b : ℝ), TrpCenData μ M P C A' B MB PB → 0 < b →
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      (Measure.pi fun _ : Fin N => μ) Bad ≤ ENNReal.ofReal (Real.exp (-A * (N : ℝ) ^ (100315 * eta + η))) ∧
      ∀ Z ∉ Bad, (∀ j ∈ B, |trpX μ ν M P h A' Z j| ≤ b * (N : ℝ) ^ (-(20000 * eta))) →
        trpVar μ ν M P h A' B Z ≤ (N : ℝ) ^ (100315 * eta - 20000 * eta) * b ^ 2 →
        |∑ j ∈ B, trpX μ ν M P h A' Z j| < b * (N : ℝ) ^ (100315 * eta - η)

/-- The time-zero probability of the marks of a step. -/
theorem ctr_prob {N : ℕ} {pad Cf cf : ℝ} {E : Env} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (back : Bool) : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
  (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I ht back)).1

/-- The constant of the kernel is nonnegative (from the derivative bound at a point `x ≠ 0`). -/
theorem ctr_CK {N : ℕ} {E : Env} {K : Pos → Pos} {CK : ℝ} (hε : 0 < E.ε N) (hK : TrpKernel (E.ε N) CK K) :
    0 ≤ CK := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Pos)
  have h0 := hK.deriv x hx
  have hpos : 0 < (if ‖x‖ ≤ E.ε N then (E.ε N) ^ (-3 : ℝ) * (E.ε N / ‖x‖) ^ (1 + sigmaStar)
      else ‖x‖ ^ (-3 : ℝ)) := by
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    split_ifs
    · exact mul_pos (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos (div_pos hε hxn) _)
    · exact Real.rpow_pos_of_pos hxn _
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_neg_of_pos hneg hpos
  linarith [norm_nonneg (fderiv ℝ K x)]

/-- (a) The implication of `trp_cen` for each colouring and list, with the smaller exponent `η₁ ≤ η`. -/
theorem ctr_a {N : ℕ} {pad Cf cf T CK a η η₁ : ℝ} {χ : ℝ → ℝ} {E : Env} {K : Pos → Pos} {back : Bool}
    {g : Phase → Phase → ℝ} {I : Step N} (hη₁ : 0 < η₁) (hηη : η₁ ≤ η) (ha : 0 < a)
    (hcen : CtrCenAt N (a + 2) η) (hE : E.Good pad Cf cf) (hT : E.T = T) (H : TrpHyp I E T CK K g)
    (hχ : RadialCutoff χ) (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) :
    ∀ (c : Fin N → Bool) (D : Finset (Fin N)), ∃ B : Set (Config N), MeasurableSet B ∧
      RepulsiveChaos.productLaw E.f (I.from' back) N B ≤
        ENNReal.ofReal (Real.exp (-(a + 2) * (N : ℝ) ^ (100315 * eta + η₁))) ∧
      ∀ Z ∉ B, ctrImp I E χ K back g η₁ (20000 * eta) (100315 * eta) c D Z := by
  intro c D
  have htE : I.InTime E.T := by rw [hT]; exact H.time
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hεf := trp_eps_facts hE.beta (by omega : 1 ≤ N)
  have hR := trp_dflat_facts hN
  have hI : I.h = scH N := H.inner.1
  have hh : 0 < I.h := by rw [hI, trp_scH_eq]; exact Real.rpow_pos_of_pos (by linarith) _
  have hC : 0 ≤ CK := ctr_CK hεf.1 H.kernel
  obtain ⟨MB, hMB⟩ := ctr_data hE htE hχ back H.kernel hC hεf.1 hεf.2.1 hεf.2.2.1 hεf.2.2.2 H.bound
    H.meas hN hbig hR.1 hR.2 hh
  haveI := ctr_prob hE I htE back
  obtain ⟨Bad, hBm, hBμ, hBZ⟩ := hcen (RepulsiveChaos.markLaw E.f (I.from' back)) (trpNu I)
    (trpM I E χ K back g) (fun Z t i => trpP I E χ back (priceFirst c) Z t i) I.h (priceFirst c)
    (Dᶜ.filter (fun i => c i = true)) (Dᶜ.filter (fun j => c j = false)) MB (I.h * (N : ℝ) ^ 5) I.h
    (hMB c Dᶜ) hh
  refine ⟨Bad, hBm, ?_, ?_⟩
  · show (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw E.f (I.from' back)) Bad ≤ _
    refine hBμ.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hXY : (N : ℝ) ^ (100315 * eta + η₁) ≤ (N : ℝ) ^ (100315 * eta + η) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have := mul_le_mul_of_nonneg_left hXY (by linarith : (0 : ℝ) ≤ a + 2)
    linarith
  · intro Z hZ
    unfold ctrImp
    intro h1 h2
    have hb := hBZ Z hZ h1 h2
    have hcmp : (N : ℝ) ^ (100315 * eta - η) ≤ (N : ℝ) ^ (100315 * eta - η₁) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hcmp hh.le)

/-- (e) The colour identity of the centred sum (`ctr_colour`, hypotheses discharged). -/
theorem ctr_e {N : ℕ} {pad Cf cf T CK : ℝ} {E : Env} {χ : ℝ → ℝ} {K : Pos → Pos} {back : Bool}
    {g : Phase → Phase → ℝ} {I : Step N} (hE : E.Good pad Cf cf) (hT : E.T = T) (H : TrpHyp I E T CK K g)
    (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hχ : RadialCutoff χ) (G : Finset (Fin N)) (Z : Config N) :
    trpCentredSum I E χ K back g Z G = 8 * ((2 : ℝ) ^ N)⁻¹ *
      ∑ c : Fin N → Bool, ∑ j ∈ G.filter (fun j => c j = false), ctrX I E χ K back g c G Z j := by
  have htE : I.InTime E.T := by rw [hT]; exact H.time
  have hεf := trp_eps_facts hE.beta (by omega : 1 ≤ N)
  have hR := trp_dflat_facts hN
  have hI : I.h = scH N := H.inner.1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh : 0 < I.h := by rw [hI, trp_scH_eq]; exact Real.rpow_pos_of_pos hN0 _
  have hC : 0 ≤ CK := ctr_CK hεf.1 H.kernel
  haveI := ctr_prob hE I htE back
  obtain ⟨MB, hMB⟩ := trpM_bounded hE htE hχ back H.kernel hC hεf.1 hεf.2.1 hεf.2.2.1 hεf.2.2.2 H.bound
  have hmeasM := trpM_meas (K := K) hE htE hχ back H.meas
  have hDm := trpD_meas (μ := RepulsiveChaos.markLaw E.f (I.from' back)) hmeasM
  have hDb := trpD_bound (μ := RepulsiveChaos.markLaw E.f (I.from' back)) hMB
  refine ctr_colour back G Z (fun t i S => trp_add hE I htE χ hχ back hN hbig hR.1 hR.2 hεf.1 hh S Z t i)
    ?_
  intro i j k
  have hmeasP := (trpP_meas hE htE hχ back hN hbig hR.1 hR.2 hεf.1 hh {k} i)
  have h1 : Measurable fun t => trpM I E χ K back g t (Z i) (Z j) :=
    hmeasM.comp (by fun_prop : Measurable fun t : ℝ => (t, Z i, Z j))
  have h2 : Measurable fun t => trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i) :=
    hDm.comp (by fun_prop : Measurable fun t : ℝ => (t, Z i))
  have h3 : Measurable fun t => trpP I E χ back {k} Z t i :=
    hmeasP.1.comp (by fun_prop : Measurable fun t : ℝ => (Z, t))
  refine Integrable.of_bound ?_ ((2 * MB) * (I.h * (N : ℝ) ^ 5)) (ae_of_all _ fun t => ?_)
  · have hev : Measurable fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2 :=
      (by fun_prop : Continuous fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2).measurable
    exact (hev.comp ((h1.sub h2).prodMk h3)).aestronglyMeasurable
  · have hA : ‖trpM I E χ K back g t (Z i) (Z j) - trpD (RepulsiveChaos.markLaw E.f (I.from' back))
        (trpM I E χ K back g) t (Z i)‖ ≤ 2 * MB :=
      (norm_sub_le _ _).trans (by linarith [hMB t (Z i) (Z j), hDb t (Z i)])
    have hP := hmeasP.2 Z t
    calc ‖(trpM I E χ K back g t (Z i) (Z j) - trpD (RepulsiveChaos.markLaw E.f (I.from' back))
          (trpM I E χ K back g) t (Z i)) (trpP I E χ back {k} Z t i)‖
        ≤ ‖trpM I E χ K back g t (Z i) (Z j) - trpD (RepulsiveChaos.markLaw E.f (I.from' back))
          (trpM I E χ K back g) t (Z i)‖ * ‖trpP I E χ back {k} Z t i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * MB) * (I.h * (N : ℝ) ^ 5) :=
          mul_le_mul hA hP (norm_nonneg _) ((norm_nonneg _).trans hA) 

/-- An integral of `(M t - D t) (p t)` against a finite measure, by its pointwise bound. -/
theorem ctr_term {ν : Measure ℝ} [IsFiniteMeasure ν] (M D : ℝ → Pos →L[ℝ] ℝ) (p : ℝ → Pos) (Cp Qm : ℝ)
    (hCp : 0 ≤ Cp) (hQm : 0 ≤ Qm) (hM : Integrable (fun t => ‖M t‖) ν) (hD : ∀ t, ‖D t‖ ≤ Qm)
    (hp : ∀ t, ‖p t‖ ≤ Cp) :
    ‖∫ t, (M t - D t) (p t) ∂ν‖ ≤ (∫ t, ‖M t‖ ∂ν + Qm * ν.real Set.univ) * Cp := by
  have hg : Integrable (fun t => (‖M t‖ + Qm) * Cp) ν := (hM.add (integrable_const Qm)).mul_const Cp
  have hpt : ∀ t, ‖(M t - D t) (p t)‖ ≤ (‖M t‖ + Qm) * Cp := fun t =>
    calc ‖(M t - D t) (p t)‖ ≤ ‖M t - D t‖ * ‖p t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖M t‖ + ‖D t‖) * Cp := mul_le_mul (norm_sub_le _ _) (hp t) (norm_nonneg _) (by positivity)
      _ ≤ (‖M t‖ + Qm) * Cp := mul_le_mul_of_nonneg_right (by linarith [hD t]) hCp
  have key := norm_integral_le_of_norm_le hg (ae_of_all _ hpt)
  rw [integral_mul_const, integral_add hM (integrable_const Qm), integral_const, smul_eq_mul] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- (f) The crude bound of every column sum, for every colouring. -/
theorem ctr_f {N : ℕ} {pad Cf cf T CK : ℝ} {E : Env} {χ : ℝ → ℝ} {K : Pos → Pos} {back : Bool}
    {g : Phase → Phase → ℝ} {I : Step N} (hE : E.Good pad Cf cf) (hT : E.T = T) (H : TrpHyp I E T CK K g)
    (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hχ : RadialCutoff χ) (Cs Cm : ℝ) (ms : ℕ)
    (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hsup : ∀ z z', trpV I E χ K back g z z' ≤ Cs * logScale N ^ ms * trpW I E)
    (hLs : Cs * logScale N ^ ms ≤ N)
    (hmean : ∀ t z, ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ≤
      Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)))
    (hCq : Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ N)
    (G : Finset (Fin N)) (c : Fin N → Bool) (Z : Config N) :
    |∑ j ∈ G.filter (fun j => c j = false), ctrX I E χ K back g c G Z j| ≤ I.h * (N : ℝ) ^ 40 := by
  have htE : I.InTime E.T := by rw [hT]; exact H.time
  have hεf := trp_eps_facts hE.beta (by omega : 1 ≤ N)
  have hR := trp_dflat_facts hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hI : I.h = scH N := H.inner.1
  have hh : 0 < I.h := by rw [hI, trp_scH_eq]; exact Real.rpow_pos_of_pos hN0 _
  have hh1 : I.h ≤ 1 := by
    rw [hI, trp_scH_eq]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hC : 0 ≤ CK := ctr_CK hεf.1 H.kernel
  haveI := ctr_prob hE I htE back
  obtain ⟨MB, hMB⟩ := trpM_bounded hE htE hχ back H.kernel hC hεf.1 hεf.2.1 hεf.2.2.1 hεf.2.2.2 H.bound
  have hmeasM := trpM_meas (K := K) hE htE hχ back H.meas
  have hW0 := trp_W_nonneg hE.beta (by omega : 1 ≤ N) I hh.le
  have hWle : trpW I E ≤ N := by
    have h1 := trp_W_le hE.beta hN I hI
    have h2 : (N : ℝ) ^ (217121 * eta) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
    rw [Real.rpow_one] at h2
    linarith
  have hCsLW : Cs * logScale N ^ ms * trpW I E ≤ (N : ℝ) ^ 2 := by
    have := mul_le_mul hLs hWle hW0 hN0.le
    nlinarith
  have hQ0 : 0 ≤ Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
    mul_nonneg (mul_nonneg hCm (abs_nonneg _)) (Real.rpow_nonneg hεf.1.le _)
  have hpt : ∀ i t, ‖trpP I E χ back (priceFirst c) Z t i‖ ≤ I.h * (N : ℝ) ^ 5 :=
    fun i t => (trpP_meas hE htE hχ back hN hbig hR.1 hR.2 hεf.1 hh (priceFirst c) i).2 Z t
  have hCp0 : 0 ≤ I.h * (N : ℝ) ^ 5 := mul_nonneg hh.le (pow_nonneg hN0.le _)
  have hν := ctr_nu I htE
  have hcolI : ∀ j i, I.h * |∫ t, (trpM I E χ K back g t (Z i) (Z j) -
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
        (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)|
      ≤ I.h * ((N : ℝ) ^ 5 * ((N : ℝ) ^ 2 + N)) := by
    intro j i
    have hM : Integrable (fun t => ‖trpM I E χ K back g t (Z i) (Z j)‖) (trpNu I) :=
      ctrB_norm_int hmeasM (fun t z w => hMB t z w) (Z i) (Z j)
    have hD : ∀ t, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)‖
        ≤ Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := fun t => by
      unfold trpD
      exact (norm_integral_le_integral_norm _).trans (hmean t (Z i))
    have hT := ctr_term (fun t => trpM I E χ K back g t (Z i) (Z j))
      (fun t => trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
      (fun t => trpP I E χ back (priceFirst c) Z t i) (I.h * (N : ℝ) ^ 5)
      (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) hCp0 hQ0 hM hD (fun t => hpt i t)
    have hXh : I.h * (∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I)) ≤ (N : ℝ) ^ 2 :=
      (hsup (Z i) (Z j)).trans hCsLW
    have hνQ : Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (trpNu I).real Set.univ
        ≤ Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) * I.h :=
      mul_le_mul_of_nonneg_left hν hQ0
    have h2 : I.h ^ 2 ≤ 1 := by nlinarith
    have hh2 : I.h ^ 2 * (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) ≤ N := by
      calc I.h ^ 2 * (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)))
          ≤ 1 * (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) :=
            mul_le_mul_of_nonneg_right h2 hQ0
        _ ≤ N := by linarith
    have hle : |∫ t, (trpM I E χ K back g t (Z i) (Z j) -
        trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
          (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)|
        ≤ ((∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I))
          + (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h) * (I.h * (N : ℝ) ^ 5) := by
      rw [← Real.norm_eq_abs]
      exact hT.trans (mul_le_mul_of_nonneg_right (by linarith) hCp0)
    calc I.h * |∫ t, (trpM I E χ K back g t (Z i) (Z j) -
        trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
          (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)|
        ≤ I.h * (((∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I))
          + (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h) * (I.h * (N : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_left hle hh.le
      _ = (I.h * (∫ t, ‖trpM I E χ K back g t (Z i) (Z j)‖ ∂(trpNu I))) * (I.h * (N : ℝ) ^ 5)
          + (I.h ^ 2 * (Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)))) * (I.h * (N : ℝ) ^ 5) := by ring
      _ ≤ (N : ℝ) ^ 2 * (I.h * (N : ℝ) ^ 5) + (N : ℝ) * (I.h * (N : ℝ) ^ 5) :=
          add_le_add (mul_le_mul_of_nonneg_right hXh hCp0) (mul_le_mul_of_nonneg_right hh2 hCp0)
      _ = I.h * ((N : ℝ) ^ 5 * ((N : ℝ) ^ 2 + N)) := by ring
  have hcardA : ∀ A : Finset (Fin N), (A.card : ℝ) ≤ N := fun A => by
    exact_mod_cast (Finset.card_le_univ A).trans (by simp)
  have hcol : ∀ j, |ctrX I E χ K back g c G Z j| ≤ 2 * I.h * (N : ℝ) ^ 8 := by
    intro j
    unfold ctrX trpX
    rw [abs_mul, abs_of_pos hh]
    have hsum := Finset.abs_sum_le_sum_abs (fun i => ∫ t, (trpM I E χ K back g t (Z i) (Z j) -
        trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
          (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)) (G.filter fun i => c i = true)
    calc I.h * |∑ i ∈ G.filter (fun i => c i = true), ∫ t, (trpM I E χ K back g t (Z i) (Z j) -
        trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
          (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)|
        ≤ I.h * ∑ i ∈ G.filter (fun i => c i = true), |∫ t, (trpM I E χ K back g t (Z i) (Z j) -
        trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
          (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)| := mul_le_mul_of_nonneg_left hsum hh.le
      _ = ∑ i ∈ G.filter (fun i => c i = true), I.h * |∫ t, (trpM I E χ K back g t (Z i) (Z j) -
        trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
          (trpP I E χ back (priceFirst c) Z t i) ∂(trpNu I)| := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ G.filter (fun i => c i = true), I.h * ((N : ℝ) ^ 5 * ((N : ℝ) ^ 2 + N)) :=
          Finset.sum_le_sum fun i _ => hcolI j i
      _ = ((G.filter (fun i => c i = true)).card : ℝ) * (I.h * ((N : ℝ) ^ 5 * ((N : ℝ) ^ 2 + N))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (I.h * ((N : ℝ) ^ 5 * ((N : ℝ) ^ 2 + N))) :=
          mul_le_mul_of_nonneg_right (hcardA _) (mul_nonneg hh.le (mul_nonneg (pow_nonneg hN0.le _)
            (by positivity)))
      _ ≤ 2 * I.h * (N : ℝ) ^ 8 := by
          have hpoly : (N : ℝ) * ((N : ℝ) ^ 5 * ((N : ℝ) ^ 2 + N)) ≤ 2 * (N : ℝ) ^ 8 := by
            have : (N : ℝ) ^ 8 ≤ (N : ℝ) ^ 8 * 1 := by norm_num
            nlinarith [pow_nonneg hN0.le 7, pow_nonneg hN0.le 6]
          nlinarith [mul_le_mul_of_nonneg_left hpoly hh.le]
  calc |∑ j ∈ G.filter (fun j => c j = false), ctrX I E χ K back g c G Z j|
      ≤ ∑ j ∈ G.filter (fun j => c j = false), |ctrX I E χ K back g c G Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ G.filter (fun j => c j = false), 2 * I.h * (N : ℝ) ^ 8 :=
        Finset.sum_le_sum fun j _ => hcol j
    _ = ((G.filter (fun j => c j = false)).card : ℝ) * (2 * I.h * (N : ℝ) ^ 8) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (2 * I.h * (N : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_right (hcardA _) (by positivity)
    _ ≤ I.h * (N : ℝ) ^ 40 := by
        have h31 : (2 : ℝ) ≤ (N : ℝ) ^ 31 := by
          calc (2 : ℝ) ≤ (N : ℝ) ^ (1 : ℕ) := by simpa using (show (2 : ℝ) ≤ N by exact_mod_cast hN)
            _ ≤ (N : ℝ) ^ 31 := pow_le_pow_right₀ hN1 (by norm_num)
        have h9 := mul_le_mul_of_nonneg_left h31 (pow_nonneg hN0.le 9)
        have h40 : (N : ℝ) ^ 40 = (N : ℝ) ^ 9 * (N : ℝ) ^ 31 := by rw [← pow_add]
        calc (N : ℝ) * (2 * I.h * (N : ℝ) ^ 8) = I.h * (2 * (N : ℝ) ^ 9) := by ring
          _ ≤ I.h * (N : ℝ) ^ 40 := by
              apply mul_le_mul_of_nonneg_left _ hh.le
              rw [h40]; linarith

end ChaosF.Proofs
