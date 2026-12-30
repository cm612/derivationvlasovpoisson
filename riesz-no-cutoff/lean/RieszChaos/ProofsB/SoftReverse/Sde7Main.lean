module

public import RieszChaos.ProofsB.SoftReverse.Sde7Fun2
public import RieszChaos.ProofsB.SoftReverse.Sde7Alg
public import RieszChaos.ProofsB.SoftReverse.Sde7P
public import RieszChaos.ProofsB.SoftReverse.Sde7M5

/-! # M6 main: the L² bound of the physical error `sde_err_L2` (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sde_err_L2 : ∀ C : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ N : ℕ, 2 ≤ N → ∀ s ∈ softTimeInterval T,
      ∀ Q : Phase → Phase → ℝ, (∀ a b, Q a b = Q b a) →
        ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
        (∃ MQ : ℝ, (∀ a b, |Q a b| ≤ MQ) ∧
          ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ) →
        (∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0) →
        Real.sqrt (∫ ξ : Fin N → Phase,
            (sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q ξ) ^ 2
              ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0))
          ≤ C' * ((N : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-2 : ℤ))
            * (Real.sqrt (∫ z, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
              + Real.sqrt (∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))) := by
  intro C
  obtain ⟨K₁, K₂, hK₁, hK₂, hM4⟩ := sde7_M4 C
  obtain ⟨C5, hC5, hM3⟩ := sde7_M3 C
  obtain ⟨Cw, hCw0, hWbd⟩ := sdk_W_bound C
  refine ⟨Real.sqrt (5 * (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂)),
    Real.sqrt_nonneg _, ?_⟩
  intro d T χ g Φ hD N hN s hs Q hQsym hQ hQb hcent
  obtain ⟨MQ, hQv, hQd⟩ := hQb
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hprob0 : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hprobs : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hrowM3, hcolM3, hbM3⟩ := hM3 d T χ g Φ hD s hs
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ,
      ∫ z, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) = G2 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2 : ℝ,
      ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) = Q2 := ⟨_, rfl⟩
  have hG2nn : 0 ≤ G2 := by
    rw [← hG2]; exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  have hQ2nn : 0 ≤ Q2 := by
    rw [← hQ2]; exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.sqrt G2 := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = Real.sqrt Q2 := ⟨_, rfl⟩
  have hGnn : 0 ≤ G := by rw [hGdef]; exact Real.sqrt_nonneg _
  have hqnn : 0 ≤ q := by rw [hqdef]; exact Real.sqrt_nonneg _
  have hG2' : G ^ 2 = G2 := by rw [hGdef, Real.sq_sqrt hG2nn]
  have hQ2' : q ^ 2 = Q2 := by rw [hqdef, Real.sq_sqrt hQ2nn]
  -- exponents
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (N : ℝ) ^ (-1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (d : ℝ) ^ (-1 / 2 : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXdef]; exact Real.rpow_nonneg hNpos.le _
  have hX2 : X ^ 2 = (N : ℝ)⁻¹ := by rw [hXdef]; exact sde7_rpow_half_sq hNpos.le
  have hY1 : 1 ≤ Y := by
    rw [hYdef]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
  have hY2 : Y ^ 2 = d⁻¹ := by rw [hYdef]; exact sde7_rpow_half_sq hd.le
  have hY4 : Y ^ 4 = (d ^ 2)⁻¹ := by
    rw [show Y ^ 4 = (Y ^ 2) ^ 2 by ring, hY2, inv_pow]
  have hYd : (d : ℝ) ^ (-2 : ℤ) = Y ^ 4 := by
    rw [hY4, zpow_neg]
    norm_num
  have hX1 : X ^ 2 ≤ 1 := by
    rw [hX2]; exact inv_le_one_of_one_le₀ hNr
  have hC5d : C5 / d = C5 * Y ^ 2 := by rw [hY2, div_eq_mul_inv]
  have hC5d2 : C5 / d ^ 2 = C5 * Y ^ 4 := by rw [hY4, div_eq_mul_inv]
  have hXsqrt : Real.sqrt ((N : ℝ)⁻¹) = X := by
    rw [← hX2]
    exact ((pow_left_inj₀ (Real.sqrt_nonneg _) hX0 two_ne_zero).1
      (by rw [Real.sq_sqrt (sq_nonneg X)]))
  -- the five terms
  obtain ⟨Af, hAf⟩ : ∃ f : (Fin N → Phase) → ℝ, ∀ z, f z =
      indeA (fun x y w => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
        - ∫ x', ⟪beG (sde5Qs Φ s Q) x' y, regularisedForceKernel 2 χ d g s x' w⟫_ℝ
            ∂(vlasovMeasure g s)) N z := ⟨_, fun z => rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ f : (Fin N → Phase) → ℝ, ∀ z, f z =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
        (⟪beG (sde5Qs Φ s Q) (z i) (z j), regularisedForceKernel 2 χ d g s (z i) (z j)⟫_ℝ
          - pairOverallMean (vlasovMeasure g s)
              (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
                regularisedForceKernel 2 χ d g s x y⟫_ℝ)) := ⟨_, fun z => rfl⟩
  obtain ⟨Ef, hEf⟩ : ∃ f : (Fin N → Phase) → ℝ, ∀ z, f z =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
        ⟪beG (sde5Qs Φ s Q) (z i) (z j), regularisedRieszField 2 χ d g s (position (z i))⟫_ℝ :=
    ⟨_, fun z => rfl⟩
  obtain ⟨TQ, hTQ⟩ : ∃ R : Phase → Phase → ℝ,
      R = sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ f : (Fin N → Phase) → ℝ, ∀ z, f z =
      (2 / (N : ℝ)) * pairKernelAverage TQ z := ⟨_, fun z => rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, D0 = (1 / (N : ℝ)) *
      ∫ z, (∫ z', Q z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0) :=
    ⟨_, rfl⟩
  -- splitting of sdeErr
  have hsplit : ∀ ξ : Fin N → Phase,
      sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q ξ
        = Af (fun i => Φ s 0 (ξ i)) + Bf ξ + Cf (fun i => Φ s 0 (ξ i)) + D0
          - Ef (fun i => Φ s 0 (ξ i)) := fun ξ => by
    rw [sde7_err_phys hD hs hQ hQv hQd hQsym hN1 ξ, hAf, hBf, hCf, hEf, hD0, hTQ]
  have hγm : Measurable (Function.uncurry (beG (sde5Qs Φ s Q))) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hLm : Measurable (Function.uncurry (regularisedForceKernel 2 χ d g s)) :=
    sde5_L_measurable hD hs
  have hh : Measurable (fun p : Phase × Phase =>
      ⟪beG (sde5Qs Φ s Q) p.1 p.2, regularisedForceKernel 2 χ d g s p.1 p.2⟫_ℝ) :=
    sde5_h_measurable hD hs hQ
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous.measurable
  have hWm : Measurable (fun p : Phase × Phase => sdyW χ d g Φ s p.1 p.2) :=
    sde7_W_meas hD hs
  have hTQm : Measurable (fun p : Phase × Phase => TQ p.1 p.2) := by
    rw [hTQ]; exact sde7_TQ_meas hWm hQm
  have hWb : ∀ a b : Phase, |sdyW χ d g Φ s a b| ≤ Cw / d ^ 2 := fun a b =>
    (hWbd d T χ g Φ hD s hs a b).2
  have hCT0 : 0 ≤ 2 * (Cw / d ^ 2 * MQ) := by
    have : 0 ≤ Cw / d ^ 2 := div_nonneg hCw0 (sq_nonneg _)
    nlinarith
  have hTQb : ∀ a b : Phase, |TQ a b| ≤ 2 * (Cw / d ^ 2 * MQ) := fun a b => by
    rw [hTQ]
    exact sde7_TQ_bdd (μ := vlasovMeasure g 0) (W := sdyW χ d g Φ s) (MW := Cw / d ^ 2)
      (MQ := MQ) hWb hQv a b
  have hBm : Measurable Bf := by
    have : Bf = fun z => (2 / (N : ℝ)) * pairKernelAverage TQ z := funext fun z => hBf z
    rw [this]
    exact (sde7_pkA_meas hTQm).const_mul _
  have hBb : ∀ ξ, |Bf ξ| ≤ 2 * (2 * (Cw / d ^ 2 * MQ)) := by
    intro ξ
    rw [hBf, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (N : ℝ))]
    calc 2 / (N : ℝ) * |pairKernelAverage TQ ξ|
        ≤ 2 / (N : ℝ) * ((N : ℝ) * (2 * (Cw / d ^ 2 * MQ))) :=
          mul_le_mul_of_nonneg_left (sde7_pkA_bdd hN1 TQ hCT0 hTQb ξ) (by positivity)
      _ = 2 * (2 * (Cw / d ^ 2 * MQ)) := by field_simp
  have hAm := (sde7_A_fun hD hs hQ hQd hC5 hbM3 hN1).1
  have hAb := (sde7_A_fun hD hs hQ hQd hC5 hbM3 hN1).2
  have hCm := (sde7_C_fun hD hs hQ hQd hC5 hbM3 hN1).1
  have hCb := (sde7_C_fun hD hs hQ hQd hC5 hbM3 hN1).2
  have hEm := (sde7_E_fun hD hs hQ hQd hN1).1
  have hEb := (sde7_E_fun hD hs hQ hQd hN1).2
  have hAm' : Measurable (fun ξ : Fin N → Phase => Af (fun i => Φ s 0 (ξ i))) := by
    simp only [hAf]; exact hAm
  have hAb' : ∀ ξ : Fin N → Phase, |Af (fun i => Φ s 0 (ξ i))| ≤ (N : ℝ) * (2 * (MQ * C * (C5 / d ^ 2))) :=
    fun ξ => by rw [hAf]; exact hAb ξ
  have hCm' : Measurable (fun ξ : Fin N → Phase => Cf (fun i => Φ s 0 (ξ i))) := by
    simp only [hCf]; exact hCm
  have hCb' : ∀ ξ : Fin N → Phase, |Cf (fun i => Φ s 0 (ξ i))| ≤ 2 * (MQ * C * (C5 / d ^ 2)) :=
    fun ξ => by rw [hCf]; exact hCb ξ
  have hEm' : Measurable (fun ξ : Fin N → Phase => Ef (fun i => Φ s 0 (ξ i))) := by
    simp only [hEf]; exact hEm
  have hEb' : ∀ ξ : Fin N → Phase, |Ef (fun i => Φ s 0 (ξ i))| ≤ MQ * C * C :=
    fun ξ => by rw [hEf]; exact hEb ξ
  -- integrability of the squares on configuration space
  have iA : Integrable (fun ξ : Fin N → Phase => Af (fun i => Φ s 0 (ξ i)) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) :=
    sde7_sq_int hAm' hAb'
  have iB : Integrable (fun ξ : Fin N → Phase => Bf ξ ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) := sde7_sq_int hBm hBb
  have iC : Integrable (fun ξ : Fin N → Phase => Cf (fun i => Φ s 0 (ξ i)) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) :=
    sde7_sq_int hCm' hCb'
  have iD : Integrable (fun _ : Fin N → Phase => D0 ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) := integrable_const _
  have iE : Integrable (fun ξ : Fin N → Phase => Ef (fun i => Φ s 0 (ξ i)) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) :=
    sde7_sq_int hEm' hEb'
  have hmink := sde7_mink5 (fun ξ => Af (fun i => Φ s 0 (ξ i))) Bf
    (fun ξ => Cf (fun i => Φ s 0 (ξ i))) (fun _ => D0)
    (fun ξ => Ef (fun i => Φ s 0 (ξ i))) iA iB iC iD iE
  -- transport of the z-dependent terms to the physical measure
  have hAz : Measurable Af := by
    convert sde7_indeA_meas (ν := vlasovMeasure g s) N hγm hLm using 1
    exact funext hAf
  have hCz : Measurable Cf := by
    convert sde7_C_meas (ν := vlasovMeasure g s) (N := N)
      (h := fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ) hh
      using 1
    funext z
    rw [hCf]
    exact sde7_C_eq (vlasovMeasure g s)
      (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ) N z
  have hEz : Measurable Ef := by
    convert sde7_E_form_meas (N := N) (γ := beG (sde5Qs Φ s Q))
      (E := fun x : Phase => regularisedRieszField 2 χ d g s (position x)) hγm
      (sde7_E_cont hD hs).measurable using 1
    funext z
    rw [hEf, sde7_inv_sq]
  have hTa : ∫ ξ : Fin N → Phase, Af (fun i => Φ s 0 (ξ i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      = ∫ z : Fin N → Phase, Af z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s) :=
    sde7_M5 hD hs N (fun z => Af z ^ 2) (hAz.pow_const 2)
  have hTc : ∫ ξ : Fin N → Phase, Cf (fun i => Φ s 0 (ξ i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      = ∫ z : Fin N → Phase, Cf z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s) :=
    sde7_M5 hD hs N (fun z => Cf z ^ 2) (hCz.pow_const 2)
  have hTe : ∫ ξ : Fin N → Phase, Ef (fun i => Φ s 0 (ξ i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      = ∫ z : Fin N → Phase, Ef z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s) :=
    sde7_M5 hD hs N (fun z => Ef z ^ 2) (hEz.pow_const 2)
  -- the per-term L² bounds
  have hbA : ∫ z : Fin N → Phase, Af z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ 6 * (N : ℝ)⁻¹ * (C ^ 2 * G2 * (C5 / d)) := by
    simp only [hAf]
    exact sde7_termA hD hs hQ hQv hQd hcent hC5 hrowM3 hbM3 hN hG2
  have hbC : ∫ z : Fin N → Phase, Cf z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ (13 * (Real.sqrt ((N : ℝ)⁻¹) * (Real.sqrt (C5 / d) * (C * Real.sqrt G2))
          + (N : ℝ)⁻¹ * (C5 / d ^ 2 * (C * Real.sqrt G2)))) ^ 2 := by
    simp only [hCf]
    exact sde7_termC hD hs hQ hQv hQd hcent hC5 hrowM3 hcolM3 hbM3 hN hG2
  have hbE : ∫ z : Fin N → Phase, Ef z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ (18 * (Real.sqrt ((N : ℝ)⁻¹) * C * (C * Real.sqrt G2))) ^ 2 := by
    simp only [hEf]
    exact sde7_termE hD hs hQ hQv hQd hcent hN hG2
  have hM4f := hM4 d T χ g Φ hD s hs Q hQm ⟨MQ, hQv⟩ hQsym hcent
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hM4f
  have hsymT : ∀ a b : Phase, TQ a b = TQ b a := by
    intro a b; rw [hTQ]; exact hm2 a b
  have hmeanT : ∀ a : Phase, ∫ b, TQ a b ∂(vlasovMeasure g 0) = 0 := by
    intro a; rw [hTQ]; exact hm1 a
  have hsqT : ∫ z, ∫ z', (TQ z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) ≤ K₁ * Q2 := by
    rw [hQ2] at hm3; rw [hTQ]; exact hm3
  have hbB : ∫ ξ : Fin N → Phase, Bf ξ ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      ≤ (2 / (N : ℝ)) ^ 2 * (40 * (K₁ * Q2)) := by
    simp only [hBf]
    exact sde7_termB TQ hTQm hTQb hsymT hmeanT hK₁ hQ2nn hsqT hN
  have hDsq : D0 ^ 2 ≤ (1 / (N : ℝ)) ^ 2 * (K₂ / d * Q2) := by
    rw [hQ2] at hm4
    have e : D0 ^ 2 = (1 / (N : ℝ)) ^ 2 * (∫ z, ∫ z', Q z z' * sdyW χ d g Φ s z z'
        ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)) ^ 2 := by
      rw [hD0]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm4 (sq_nonneg _)
  have hDint : ∫ ξ : Fin N → Phase, D0 ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      = D0 ^ 2 := by
    simp
  -- combine
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ ξ : Fin N → Phase,
      (sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q ξ) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0) := ⟨_, rfl⟩
  have hI : I = ∫ ξ : Fin N → Phase, (Af (fun i => Φ s 0 (ξ i)) + Bf ξ
      + Cf (fun i => Φ s 0 (ξ i)) + D0 - Ef (fun i => Φ s 0 (ξ i))) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0) := by
    rw [hIdef]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [hsplit ξ])
  have hmink' : I ≤ 5 * (∫ z : Fin N → Phase, Af z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      + ∫ ξ : Fin N → Phase, Bf ξ ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      + ∫ z : Fin N → Phase, Cf z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      + D0 ^ 2
      + ∫ z : Fin N → Phase, Ef z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)) := by
    rw [hI, ← hTa, ← hTc, ← hTe, ← hDint]
    exact hmink
  -- real-variable bounds
  have hK0 : 0 ≤ 6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂ := by
    have h1 := mul_nonneg (sq_nonneg C) hC5
    have h2 := sq_nonneg (13 * C * (1 + C5))
    have h3 := pow_nonneg hC0 4
    nlinarith
  have hsq5 : Real.sqrt (5 * (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2
      + 324 * C ^ 4 + K₂)) ^ 2
      = 5 * (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂) :=
    Real.sq_sqrt (by linarith)
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hS0 : 0 ≤ X * Y + X ^ 2 * Y ^ 4 :=
    add_nonneg (mul_nonneg hX0 hY0) (mul_nonneg (sq_nonneg X) (pow_nonneg hY0 4))
  have ha : ∫ z : Fin N → Phase, Af z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ 6 * X ^ 2 * (C ^ 2 * G ^ 2 * (C5 * Y ^ 2)) := by
    refine hbA.trans (le_of_eq ?_)
    rw [hX2, ← hG2', hC5d]
  have hb : ∫ ξ : Fin N → Phase, Bf ξ ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      ≤ 160 * K₁ * X ^ 4 * q ^ 2 := by
    refine hbB.trans (le_of_eq ?_)
    have e : (2 / (N : ℝ)) ^ 2 = 4 * X ^ 4 := by
      rw [div_eq_mul_inv, mul_pow, ← hX2]; ring
    rw [e, ← hQ2']
    ring
  have ha' : Real.sqrt (C5 / d) ≤ (1 + C5) * Y := by
    rw [hC5d]
    have hsqY : C5 * Y ^ 2 ≤ ((1 + C5) * Y) ^ 2 := by
      have hpos : 0 ≤ (1 + C5 + C5 ^ 2) * Y ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg Y)
      nlinarith
    calc Real.sqrt (C5 * Y ^ 2) ≤ Real.sqrt (((1 + C5) * Y) ^ 2) := Real.sqrt_le_sqrt hsqY
      _ = (1 + C5) * Y := Real.sqrt_sq (mul_nonneg (by linarith) hY0)
  have hRle : 13 * (Real.sqrt ((N : ℝ)⁻¹) * (Real.sqrt (C5 / d) * (C * Real.sqrt G2))
      + (N : ℝ)⁻¹ * (C5 / d ^ 2 * (C * Real.sqrt G2)))
      ≤ 13 * C * G * ((1 + C5) * (X * Y) + C5 * (X ^ 2 * Y ^ 4)) := by
    rw [hXsqrt, ← hX2, hC5d2, ← hGdef]
    nlinarith [mul_le_mul_of_nonneg_left ha' (mul_nonneg hX0 (mul_nonneg hC0 hGnn))]
  have hR0 : 0 ≤ 13 * (Real.sqrt ((N : ℝ)⁻¹) * (Real.sqrt (C5 / d) * (C * Real.sqrt G2))
      + (N : ℝ)⁻¹ * (C5 / d ^ 2 * (C * Real.sqrt G2))) :=
    mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg hC0 (Real.sqrt_nonneg _))))
      (mul_nonneg (inv_nonneg.2 hNpos.le) (mul_nonneg (div_nonneg hC5 (sq_nonneg _))
        (mul_nonneg hC0 (Real.sqrt_nonneg _)))))
  have hc : ∫ z : Fin N → Phase, Cf z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ (13 * C * G * ((1 + C5) * (X * Y) + C5 * (X ^ 2 * Y ^ 4))) ^ 2 :=
    hbC.trans (pow_le_pow_left₀ hR0 hRle 2)
  have he : ∫ z : Fin N → Phase, Ef z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ 324 * X ^ 2 * C ^ 4 * G ^ 2 := by
    refine hbE.trans (le_of_eq ?_)
    rw [hXsqrt, ← hGdef]
    ring
  have hd : D0 ^ 2 ≤ K₂ * X ^ 4 * Y ^ 2 * q ^ 2 := by
    have e2 : (1 / (N : ℝ)) ^ 2 = X ^ 4 := by
      rw [one_div, ← hX2]; ring
    have hK2d : K₂ / d = K₂ * Y ^ 2 := by rw [hY2, div_eq_mul_inv]
    refine hDsq.trans (le_of_eq ?_)
    rw [e2, hK2d, ← hQ2']
    ring
  have halg := sde7_alg C C5 K₁ K₂ G q X Y
    (∫ z : Fin N → Phase, Af z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s))
    (∫ ξ : Fin N → Phase, Bf ξ ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0))
    (∫ z : Fin N → Phase, Cf z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s))
    (D0 ^ 2)
    (∫ z : Fin N → Phase, Ef z ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s))
    hC0 hC5 hK₁ hK₂ hGnn hqnn hX0 hX1 hY1 ha hb hc hd he
  have hfin : I ≤ (Real.sqrt (5 * (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2
      + 324 * C ^ 4 + K₂)) * (X * Y + X ^ 2 * Y ^ 4) * (G + q)) ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left halg (by norm_num : (0 : ℝ) ≤ 5)
    have e5 : (Real.sqrt (5 * (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2
        + 324 * C ^ 4 + K₂)) * (X * Y + X ^ 2 * Y ^ 4) * (G + q)) ^ 2
        = 5 * ((6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂)
          * (X * Y + X ^ 2 * Y ^ 4) ^ 2 * (G + q) ^ 2) := by
      rw [mul_pow, mul_pow, hsq5]
      ring
    rw [e5]
    exact hmink'.trans h5
  rw [← hIdef, hG2, hQ2, ← hGdef, ← hqdef, ← hXdef, ← hYdef, ← hX2, hYd]
  calc Real.sqrt I ≤ Real.sqrt ((Real.sqrt (5 * (6 * C ^ 2 * C5 + 160 * K₁
          + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂)) * (X * Y + X ^ 2 * Y ^ 4) * (G + q)) ^ 2) :=
        Real.sqrt_le_sqrt hfin
    _ = Real.sqrt (5 * (6 * C ^ 2 * C5 + 160 * K₁ + (13 * C * (1 + C5)) ^ 2 + 324 * C ^ 4 + K₂))
          * (X * Y + X ^ 2 * Y ^ 4) * (G + q) :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hS0) (add_nonneg hGnn hqnn))

end RieszChaos.ProofsB
