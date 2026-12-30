module

public import RieszChaos.ProofsB.SoftReverse.Sde7Fun

/-! # M6h: measurability and sup bounds of A, C, E composed with the flow (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

/-- The flow pushes configurations forward measurably. -/
lemma sde7_xi_meas {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (N : ℕ) :
    Measurable (fun ξ : Fin N → Phase => fun i => Φ s 0 (ξ i)) :=
  measurable_pi_iff.mpr fun i =>
    ((sdk_flow_contDiff hD hs).continuous.measurable).comp (measurable_pi_apply i)

/-- Measurability and sup bound of the transported term `A`. -/
lemma sde7_A_fun {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    {C5 : ℝ} (hC5 : 0 ≤ C5)
    (hb : ∀ z w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ≤ C5 / d ^ 2)
    {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun ξ : Fin N → Phase =>
        indeA (fun x y w => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
          - ∫ x', ⟪beG (sde5Qs Φ s Q) x' y, regularisedForceKernel 2 χ d g s x' w⟫_ℝ
              ∂(vlasovMeasure g s)) N (fun i => Φ s 0 (ξ i))) ∧
      ∀ ξ : Fin N → Phase,
        |indeA (fun x y w => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
          - ∫ x', ⟪beG (sde5Qs Φ s Q) x' y, regularisedForceKernel 2 χ d g s x' w⟫_ℝ
              ∂(vlasovMeasure g s)) N (fun i => Φ s 0 (ξ i))|
          ≤ (N : ℝ) * (2 * (MQ * C * (C5 / d ^ 2))) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMg0 : 0 ≤ MQ * C := mul_nonneg ((norm_nonneg _).trans (hQd (0, 0))) hC0
  have hγm : Measurable (Function.uncurry (beG (sde5Qs Φ s Q))) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hLm : Measurable (Function.uncurry (regularisedForceKernel 2 χ d g s)) :=
    sde5_L_measurable hD hs
  have hγb : ∀ x y, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hb0 : 0 ≤ C5 / d ^ 2 := div_nonneg hC5 (sq_nonneg _)
  have hmeas := sde7_indeA_meas (ν := vlasovMeasure g s) N hγm hLm
  refine ⟨hmeas.comp (sde7_xi_meas hD hs N), fun ξ => ?_⟩
  exact sde7_indeA_bdd hN _ (mul_nonneg (by positivity) (mul_nonneg hMg0 hb0))
    (fun x y w => sde7_inner_bdd (ν := vlasovMeasure g s) hMg0 hγb hb x y w) _

/-- Measurability and sup bound of the transported centred pair term `C`. -/
lemma sde7_C_fun {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    {C5 : ℝ} (hC5 : 0 ≤ C5)
    (hb : ∀ z w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ≤ C5 / d ^ 2)
    {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun ξ : Fin N → Phase =>
        (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          (⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
              regularisedForceKernel 2 χ d g s (Φ s 0 (ξ i)) (Φ s 0 (ξ j))⟫_ℝ
            - pairOverallMean (vlasovMeasure g s)
                (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
                  regularisedForceKernel 2 χ d g s x y⟫_ℝ)))) ∧
      ∀ ξ : Fin N → Phase,
        |((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          (⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
              regularisedForceKernel 2 χ d g s (Φ s 0 (ξ i)) (Φ s 0 (ξ j))⟫_ℝ
            - pairOverallMean (vlasovMeasure g s)
                (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
                  regularisedForceKernel 2 χ d g s x y⟫_ℝ))| ≤ 2 * (MQ * C * (C5 / d ^ 2)) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMg0 : 0 ≤ MQ * C := mul_nonneg ((norm_nonneg _).trans (hQd (0, 0))) hC0
  have hb0 : 0 ≤ C5 / d ^ 2 := div_nonneg hC5 (sq_nonneg _)
  have hγb : ∀ x y, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hh : Measurable (fun p : Phase × Phase =>
      ⟪beG (sde5Qs Φ s Q) p.1 p.2, regularisedForceKernel 2 χ d g s p.1 p.2⟫_ℝ) :=
    sde5_h_measurable hD hs hQ
  have hhb : ∀ x y : Phase, |⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ|
      ≤ MQ * C * (C5 / d ^ 2) := fun x y =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hγb x y) (hb x y) (norm_nonneg _) hMg0)
  have hfe : ∀ ξ : Fin N → Phase,
      (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          (⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
              regularisedForceKernel 2 χ d g s (Φ s 0 (ξ i)) (Φ s 0 (ξ j))⟫_ℝ
            - pairOverallMean (vlasovMeasure g s)
                (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
                  regularisedForceKernel 2 χ d g s x y⟫_ℝ)))
        = sde6G N (vlasovMeasure g s)
            (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
              regularisedForceKernel 2 χ d g s x y⟫_ℝ) (fun i => Φ s 0 (ξ i)) :=
    fun ξ => sde7_C_eq (vlasovMeasure g s)
      (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ) N _
  refine ⟨?_, fun ξ => ?_⟩
  · have hm := (sde7_C_meas (ν := vlasovMeasure g s) (N := N)
      (h := fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ) hh).comp
      (sde7_xi_meas hD hs N)
    convert hm using 1
    funext ξ
    exact hfe ξ
  · rw [hfe ξ]
    exact sde7_C_bdd (h := fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
      regularisedForceKernel 2 χ d g s x y⟫_ℝ) hN (mul_nonneg hMg0 hb0) hhb _

/-- Measurability and sup bound of the transported field term `E`. -/
lemma sde7_E_fun {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun ξ : Fin N → Phase =>
        (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
            regularisedRieszField 2 χ d g s (position (Φ s 0 (ξ i)))⟫_ℝ)) ∧
      ∀ ξ : Fin N → Phase,
        |((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
            regularisedRieszField 2 χ d g s (position (Φ s 0 (ξ i)))⟫_ℝ| ≤ MQ * C * C := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMg0 : 0 ≤ MQ * C := mul_nonneg ((norm_nonneg _).trans (hQd (0, 0))) hC0
  have hγm : Measurable (Function.uncurry (beG (sde5Qs Φ s Q))) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hγb : ∀ x y, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have he : Measurable (fun x : Phase => regularisedRieszField 2 χ d g s (position x)) :=
    (sde7_E_cont hD hs).measurable
  have he_b : ∀ x : Phase, ‖regularisedRieszField 2 χ d g s (position x)‖ ≤ C := fun x =>
    hD.field s hs (position x)
  have hfe : ∀ ξ : Fin N → Phase,
      (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
            regularisedRieszField 2 χ d g s (position (Φ s 0 (ξ i)))⟫_ℝ)
        = ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
            regularisedRieszField 2 χ d g s (position (Φ s 0 (ξ i)))⟫_ℝ := fun ξ => by
    rw [sde7_inv_sq]
  have hm := (sde7_E_form_meas (N := N) (E := fun x : Phase => regularisedRieszField 2 χ d g s (position x))
    hγm he).comp (sde7_xi_meas hD hs N)
  refine ⟨?_, fun ξ => ?_⟩
  · convert hm using 1
    funext ξ
    exact hfe ξ
  · rw [hfe ξ]
    exact sde7_E_form_bdd hN hMg0 hγb hC0 he_b _

end RieszChaos.ProofsB
