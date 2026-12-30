module

public import RieszChaos.ProofsB.SoftReverse.Sds1Main
public import RieszChaos.ProofsB.SoftReverse.Sds2Inc
public import RieszChaos.ProofsB.SoftReverse.SdgFin
public import RieszChaos.ProofsB.SoftReverse.SdgGradD
public import RieszChaos.ProofsB.SoftReverse.Sds1Lin
public import RieszChaos.ProofsB.SoftReverse.Sds1Bd
public import RieszChaos.ProofsB.SoftReverse.Sds1Cont

/-! # Sup-in-time L² bound for `sdeErr` with the analytic inputs discharged (prefix `sds2_`)

* `sds2_hInc` proves the increment bound `hInc` of `sds1_sup_L2_of_inc` from the explicit hypothesis
  `hErr` (the L² bound `sde_err_L2` for a symmetric, separately centred kernel `Q`), applied to
  `Q = P s t' - P s t`, together with `sdg_item5` and `sdg_item2L2`.
* `sds2_hDt` (in `Sds2Inc`) supplies the continuity hypothesis `hDt`.
* `sds_sup_L2` is `sds1_sup_L2_of_inc` with `hInc` and `hDt` removed; `hErr` is its only hypothesis. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Elementary bound: `‖Q‖₂ ≤ K (1+ℓ)³ min(√Δ/d, Δ/d^{3/2})` from the two `sdg_item2L2` forms. -/
lemma sds2_norm2_le {X Δ d ℓ K : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (hd1 : d ≤ 1) (hΔ : 0 ≤ Δ)
    (hℓ : 0 ≤ ℓ) (h1 : X ≤ K * Real.sqrt (Δ * (1 + ℓ))) (h2 : X ≤ K * (Δ / Real.sqrt d)) :
    X ≤ K * (1 + ℓ) ^ 3 * min (Real.sqrt Δ / d) (Δ / d ^ ((3:ℝ) / 2)) := by
  have hsΔ : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hr2 : Real.sqrt (1 + ℓ) ^ 2 = 1 + ℓ := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ Real.sqrt (1 + ℓ) := Real.sqrt_nonneg _
  have hr1 : 1 ≤ Real.sqrt (1 + ℓ) := by nlinarith
  have hcube : Real.sqrt (1 + ℓ) ≤ (1 + ℓ) ^ 3 := by
    have h6 : Real.sqrt (1 + ℓ) ≤ Real.sqrt (1 + ℓ) ^ 6 := le_self_pow₀ hr1 (by norm_num)
    have h7 : (1 + ℓ) ^ 3 = (Real.sqrt (1 + ℓ) ^ 2) ^ 3 := by rw [hr2]
    rw [h7]; ring_nf; ring_nf at h6; linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hdd : (1 : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have hA : Real.sqrt Δ ≤ Real.sqrt Δ / d := by
    rw [le_div_iff₀ hd]; nlinarith
  have hYa : Real.sqrt (Δ * (1 + ℓ)) ≤ (1 + ℓ) ^ 3 * (Real.sqrt Δ / d) := by
    rw [Real.sqrt_mul hΔ]
    have h3 : Real.sqrt Δ * Real.sqrt (1 + ℓ) ≤ Real.sqrt Δ * (1 + ℓ) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube hsΔ
    have h4 : Real.sqrt Δ * (1 + ℓ) ^ 3 ≤ (1 + ℓ) ^ 3 * (Real.sqrt Δ / d) := by
      have : (1 + ℓ) ^ 3 * (Real.sqrt Δ / d) = (1 + ℓ) ^ 3 * Real.sqrt Δ * (1 / d) := by ring
      rw [this]
      have hpow : (0:ℝ) ≤ (1 + ℓ) ^ 3 * Real.sqrt Δ := by positivity
      nlinarith
    linarith
  have hd32 : d ^ ((3:ℝ) / 2) = d * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, show (3:ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one]
  have hYb : Δ / Real.sqrt d ≤ (1 + ℓ) ^ 3 * (Δ / d ^ ((3:ℝ) / 2)) := by
    rw [hd32]
    have hpos : 0 < d * Real.sqrt d := mul_pos hd hsd
    have h5 : Δ / Real.sqrt d ≤ Δ / (d * Real.sqrt d) :=
      div_le_div_of_nonneg_left hΔ hpos (by nlinarith)
    have h6 : Δ / (d * Real.sqrt d) ≤ (1 + ℓ) ^ 3 * (Δ / (d * Real.sqrt d)) := by
      have : 1 ≤ (1 + ℓ) ^ 3 := one_le_pow₀ (by linarith)
      have hq : 0 ≤ Δ / (d * Real.sqrt d) := div_nonneg hΔ hpos.le
      nlinarith
    linarith
  rcases le_total (Real.sqrt Δ / d) (Δ / d ^ ((3:ℝ) / 2)) with hab | hab
  · rw [min_eq_left hab]
    have hx : X ≤ K * Real.sqrt (Δ * (1 + ℓ)) := h1
    have hy : K * Real.sqrt (Δ * (1 + ℓ)) ≤ K * ((1 + ℓ) ^ 3 * (Real.sqrt Δ / d)) :=
      mul_le_mul_of_nonneg_left hYa hK
    calc X ≤ K * ((1 + ℓ) ^ 3 * (Real.sqrt Δ / d)) := hx.trans hy
      _ = K * (1 + ℓ) ^ 3 * (Real.sqrt Δ / d) := by ring
  · rw [min_eq_right hab]
    have hy : K * (Δ / Real.sqrt d) ≤ K * ((1 + ℓ) ^ 3 * (Δ / d ^ ((3:ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left hYb hK
    calc X ≤ K * (Δ / Real.sqrt d) := h2
      _ ≤ K * ((1 + ℓ) ^ 3 * (Δ / d ^ ((3:ℝ) / 2))) := hy
      _ = K * (1 + ℓ) ^ 3 * (Δ / d ^ ((3:ℝ) / 2)) := by ring

/-- The increment bound `hInc` of `sds1_sup_L2_of_inc`, from the explicit `L²` hypothesis `hErr`. -/
theorem sds2_hInc
    (hErr : ∀ C : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T, ∀ Q : Phase → Phase → ℝ,
        (∀ a b, Q a b = Q b a) →
        ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
        (∃ M : ℝ, ∀ a b, |Q a b| ≤ M) →
        (∃ L : ℝ, ∀ a b : Phase, ‖fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)‖ ≤ L) →
        (∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0) →
        Real.sqrt (∫ ξ : Config N,
            (sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q ξ) ^ 2
              ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0))
          ≤ C' * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
            * (Real.sqrt (∫ z : Phase, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
              + Real.sqrt (∫ z : Phase, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)))) :
    ∀ C C₁ : ℝ, ∃ G : ℝ, 0 ≤ G ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (hD : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s t t' : ℝ, s ∈ softTimeInterval T → s ≤ t → t ≤ t' → t' ∈ softTimeInterval T →
      ∫⁻ ξ : Config N,
          ENNReal.ofReal ((sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t') ξ
            - sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ) ^ 2)
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
        ≤ ENNReal.ofReal ((G * (1 + Real.log (1 / d)) ^ 3
            * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
            * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ (3 / 2 : ℝ))) ^ 2) := by
  intro C C₁
  obtain ⟨CE, hCE0, hE⟩ := hErr C
  obtain ⟨CI, hCI0, hI⟩ := sdg_item5 C C₁
  obtain ⟨C2, hC20, hC2⟩ := sdg_item2L2 C C₁
  refine ⟨CE * (CI + C2), mul_nonneg hCE0 (add_nonneg hCI0 hC20), ?_⟩
  intro d T χ g Φ hD O N hN s t t' hs hst htt' ht'
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have ht : t ∈ softTimeInterval T := ⟨hs.1.trans hst, htt'.trans ht'.2⟩
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr hd1)
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  rcases hs.2.eq_or_lt with hsT | hslt
  · -- `s = T`: then `t = t' = s` and the increment vanishes
    have e1 : t = s := le_antisymm (by linarith [ht'.2]) hst
    have e2 : t' = s := le_antisymm (by linarith [ht'.2]) (hst.trans htt')
    subst e1
    subst e2
    simp
  have hs' : s ∈ Ico 0 T := ⟨hs.1, hslt⟩
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hs2 : s ∈ softTimeInterval T := hs
  -- the bounds of `P`
  have hPc1 : ContDiff ℝ 1 (fun p : Phase × Phase => O.P s t' p.1 p.2) := O.P_C1 s hs t' ht'
  have hPc2 : ContDiff ℝ 1 (fun p : Phase × Phase => O.P s t p.1 p.2) := O.P_C1 s hs t ht
  have hdA : Differentiable ℝ (fun p : Phase × Phase => O.P s t' p.1 p.2) :=
    hPc1.differentiable (by norm_num)
  have hdB : Differentiable ℝ (fun p : Phase × Phase => O.P s t p.1 p.2) :=
    hPc2.differentiable (by norm_num)
  obtain ⟨LP, hLP⟩ := sdg_P_dbd hD O
  have hLP0 : 0 ≤ 2 * LP := by
    have := (norm_nonneg _).trans (hLP s hs t' ht' 0 0)
    linarith
  -- the difference kernel `Q`
  have hsym : ∀ a b, (fun a b => O.P s t' a b - O.P s t a b) a b
      = (fun a b => O.P s t' a b - O.P s t a b) b a := by
    intro a b
    show O.P s t' a b - O.P s t a b = O.P s t' b a - O.P s t b a
    rw [O.P_symm s hs t' ht' a b, O.P_symm s hs t ht a b]
  have hCQ : ContDiff ℝ 1 (fun p : Phase × Phase =>
      (fun a b => O.P s t' a b - O.P s t a b) p.1 p.2) := hPc1.sub hPc2
  have hbd : ∃ M : ℝ, ∀ a b, |(fun a b => O.P s t' a b - O.P s t a b) a b| ≤ M := by
    refine ⟨C₁ / d + C₁ / d, fun a b => ?_⟩
    show |O.P s t' a b - O.P s t a b| ≤ C₁ / d + C₁ / d
    exact (abs_sub _ _).trans (add_le_add (O.P_sup s hs t' ht' a b) (O.P_sup s hs t ht a b))
  have hder : ∃ L : ℝ, ∀ a b : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => (fun a b => O.P s t' a b - O.P s t a b) p.1 p.2) (a, b)‖ ≤ L := by
    refine ⟨2 * LP, fun a b => ?_⟩
    show ‖fderiv ℝ (fun p : Phase × Phase => O.P s t' p.1 p.2 - O.P s t p.1 p.2) (a, b)‖ ≤ 2 * LP
    rw [show (fun p : Phase × Phase => O.P s t' p.1 p.2 - O.P s t p.1 p.2)
        = (fun p : Phase × Phase => O.P s t' p.1 p.2) - (fun p : Phase × Phase => O.P s t p.1 p.2) from rfl,
      fderiv_sub (hdA (a, b)) (hdB (a, b))]
    exact (norm_sub_le _ _).trans (by linarith [hLP s hs t' ht' a b, hLP s hs t ht a b])
  have hcen : ∀ z : Phase, ∫ z', (fun a b => O.P s t' a b - O.P s t a b) z z' ∂(vlasovMeasure g 0) = 0 := by
    intro z
    have hc1 : Continuous (fun z' : Phase => O.P s t' z z') :=
      hPc1.continuous.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun z' : Phase => O.P s t z z') :=
      hPc2.continuous.comp (continuous_const.prodMk continuous_id)
    have i1 := sds1_integrable_of_bdd (μ := vlasovMeasure g 0) hc1 (M := C₁ / d) (fun z' => O.P_sup s hs t' ht' z z')
    have i2 := sds1_integrable_of_bdd (μ := vlasovMeasure g 0) hc2 (M := C₁ / d) (fun z' => O.P_sup s hs t ht z z')
    show ∫ z', (O.P s t' z z' - O.P s t z z') ∂(vlasovMeasure g 0) = 0
    rw [integral_sub i1 i2, (O.P_centred s hs t' ht').1 z, (O.P_centred s hs t ht).1 z, sub_zero]
  -- the L² bound for `Q`
  obtain ⟨Bw, hBw⟩ := sds1_W_bdd hD hs
  have hWB : ∀ a b, |sdyW χ d g Φ s a b| ≤ max Bw 0 :=
    fun a b => (hBw a b).trans (le_max_left _ _)
  have hWc : Continuous (fun p : Phase × Phase => sdyW χ d g Φ s p.1 p.2) := sds1_W_cont hD hs
  obtain ⟨MQ, hMQ⟩ := hbd
  obtain ⟨LQ, hLQ⟩ := hder
  have hMQ0 : 0 ≤ MQ := (abs_nonneg _).trans (hMQ 0 0)
  have hLQ0 : 0 ≤ LQ := (norm_nonneg _).trans (hLQ 0 0)
  have hQ := hE d T χ g Φ hD N hN s hs (fun a b => O.P s t' a b - O.P s t a b) hsym hCQ
    ⟨MQ, hMQ⟩ ⟨LQ, hLQ⟩ hcen
  beta_reduce at hQ
  have hG : Real.sqrt (∫ z : Phase, ∫ z', ‖sdeD1 (fun a b => O.P s t' a b - O.P s t a b) z z'‖ ^ 2
      ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
      ≤ CI * (1 + Real.log (1 / d)) ^ 3
        * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) :=
    hI d T χ g Φ hD O s hs t ht t' ht' hst htt'
  have hQ2 : Real.sqrt (∫ z : Phase, ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2
      ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
      ≤ C2 * (1 + Real.log (1 / d)) ^ 3
        * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) :=
    sds2_norm2_le hC20 hd hd1 hΔ hℓ (hC2 d T χ g Φ hD O s hs t ht t' ht' hst htt').1
      (hC2 d T χ g Φ hD O s hs t ht t' ht' hst htt').2
  have hS0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    positivity
  have hX : Real.sqrt (∫ ξ : Config N,
      (sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
        (fun a b => O.P s t' a b - O.P s t a b) ξ) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0))
      ≤ CE * (CI + C2) * (1 + Real.log (1 / d)) ^ 3
        * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
        * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ (3 / 2 : ℝ)) := by
    have hmin : (0 : ℝ) ≤ min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) := by
      apply le_min
      · exact div_nonneg (Real.sqrt_nonneg _) hd.le
      · exact div_nonneg hΔ (Real.rpow_nonneg hd.le _)
    have hsum : CI * (1 + Real.log (1 / d)) ^ 3 * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2))
        + C2 * (1 + Real.log (1 / d)) ^ 3 * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2))
        = (CI + C2) * (1 + Real.log (1 / d)) ^ 3 * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) := by
      ring
    have hGQ := add_le_add hG hQ2
    have hpos : 0 ≤ CE * (((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ))))
      := mul_nonneg hCE0 hS0
    calc _ ≤ CE * (((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ))))
            * (Real.sqrt (∫ z : Phase, ∫ z', ‖sdeD1 (fun a b => O.P s t' a b - O.P s t a b) z z'‖ ^ 2
                ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
              + Real.sqrt (∫ z : Phase, ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2
                ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))) := hQ
      _ ≤ CE * (((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ))))
            * ((CI + C2) * (1 + Real.log (1 / d)) ^ 3
              * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          linarith [hGQ, hsum]
      _ = CE * (CI + C2) * (1 + Real.log (1 / d)) ^ 3
            * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
            * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ (3 / 2 : ℝ)) := by
          ring_nf
  obtain ⟨K, hK⟩ := sds1_sdeErr_bdd hD hs (μ := vlasovMeasure g 0) (W := sdyW χ d g Φ) hWB
    (le_max_right _ _) hCQ hMQ hMQ0 hLQ0 hLQ
  have hcont : Continuous (fun ξ : Config N => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
      (fun a b => O.P s t' a b - O.P s t a b) ξ) :=
    sds1_sdeErr_cont_xi (C := C) hD hs' hWc hWB hCQ hMQ
  have hf : Integrable (fun ξ : Config N => (sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
      (fun a b => O.P s t' a b - O.P s t a b) ξ) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) :=
    sds1_sdeErr_sq_int (C := C) (T := T) hcont (K := K) hK
  have hsub : ∀ ξ : Config N,
      sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t') ξ
        - sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ
      = sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
          (fun a b => O.P s t' a b - O.P s t a b) ξ := fun ξ =>
    (sds1_sdeErr_sub (N := N) hWc hWB (Q1 := O.P s t') hPc1 (M1 := C₁ / d)
      (fun a b => O.P_sup s hs t' ht' a b) (Q2 := O.P s t) hPc2 (M2 := C₁ / d)
      (fun a b => O.P_sup s hs t ht a b) ξ).symm
  have key := sds1_lintegral_sq_le (f := fun ξ : Config N => sdeErr χ d g Φ (vlasovMeasure g 0)
      (sdyW χ d g Φ) s (fun a b => O.P s t' a b - O.P s t a b) ξ) hf hX
  simp only [hsub]
  exact key

/-- Sup-in-time L² bound for `sdeErr` with the time-continuity input `sds2_hDt` and the increment bound
`sds2_hInc` both proved; the only hypothesis is the explicit `L²` bound `hErr`. -/
theorem sds_sup_L2
    (hErr : ∀ C : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T, ∀ Q : Phase → Phase → ℝ,
        (∀ a b, Q a b = Q b a) →
        ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
        (∃ M : ℝ, ∀ a b, |Q a b| ≤ M) →
        (∃ L : ℝ, ∀ a b : Phase, ‖fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)‖ ≤ L) →
        (∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0) →
        Real.sqrt (∫ ξ : Config N,
            (sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q ξ) ^ 2
              ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0))
          ≤ C' * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
            * (Real.sqrt (∫ z : Phase, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
              + Real.sqrt (∫ z : Phase, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)))) :
    ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (hD : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s : ℝ, s ∈ softTimeInterval T →
      ∫⁻ ξ : Config N,
          (sSup (Set.range fun t : Set.Icc s T =>
            ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t.1) ξ|)) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
        ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4
            * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(3 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(3 : ℝ)))) ^ 2) := by
  exact sds1_sup_L2_of_inc (sds2_hInc hErr) (fun C C₁ d T χ g Φ hD O s hs a b => sds2_hDt hD O s hs a b)

end RieszChaos.ProofsB
