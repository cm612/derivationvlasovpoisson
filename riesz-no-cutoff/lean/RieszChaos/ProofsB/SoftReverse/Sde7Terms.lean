module

public import RieszChaos.ProofsB.SoftReverse.Sde7Mk
public import RieszChaos.ProofsB.SoftReverse.Sde7M1
public import RieszChaos.ProofsB.SoftReverse.Sde7M2
public import RieszChaos.ProofsB.SoftReverse.Sde7M3
public import RieszChaos.ProofsB.SoftReverse.Sde6Triple
public import RieszChaos.ProofsB.SoftReverse.Sde6Dot
public import RieszChaos.ProofsB.SoftReverse.Sde6Field

/-! # M6e: L² bounds of the physical error terms A, C, E (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

/-- A nonnegative quantity whose square root is at most `R` is at most `R²`. -/
lemma sde7_sqrt_sq_le {x R : ℝ} (hx : 0 ≤ x) (h : Real.sqrt x ≤ R) : x ≤ R ^ 2 := by
  calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
    _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2

/-- Rewriting the centred pair average in the `sde6G` form. -/
lemma sde7_C_eq (ν : Measure Phase) (h : Phase → Phase → ℝ) (N : ℕ) (z : Fin N → Phase) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
      (h (z i) (z j) - pairOverallMean ν h) = sde6G N ν h z := by
  unfold sde6G pairOverallMean
  rw [inv_pow]

/-- `(N²)⁻¹ = (N⁻¹)²`. -/
lemma sde7_inv_sq (N : ℝ) : (N ^ 2)⁻¹ = (N⁻¹) ^ 2 := (inv_pow N 2).symm

/-- L² bound for the transported term `A` (triple sum), via `sde6_triple`. -/
lemma sde7_termA {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0)
    {C5 : ℝ} (hC5 : 0 ≤ C5)
    (hrow : ∀ z : Phase, ∫ w, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2
      ∂(vlasovMeasure g s) ≤ C5 / d)
    (hb : ∀ z w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ≤ C5 / d ^ 2)
    {N : ℕ} (hN : 2 ≤ N) {G2 : ℝ}
    (hG2 : ∫ z, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) = G2) :
    ∫ z : Fin N → Phase,
        (indeA (fun x y w => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
          - ∫ x', ⟪beG (sde5Qs Φ s Q) x' y, regularisedForceKernel 2 χ d g s x' w⟫_ℝ
              ∂(vlasovMeasure g s)) N z) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ 6 * (N : ℝ)⁻¹ * (C ^ 2 * G2 * (C5 / d)) := by
  have hd : 0 < d := hD.d_pos
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hG2nn : 0 ≤ G2 := by
    rw [← hG2]
    exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  have hγm : Measurable (Function.uncurry (beG (sde5Qs Φ s Q))) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hLm : Measurable (Function.uncurry (regularisedForceKernel 2 χ d g s)) :=
    sde5_L_measurable hD hs
  have hγb : ∀ x y, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hγmean : ∀ x, ∫ y, beG (sde5Qs Φ s Q) x y ∂(vlasovMeasure g s) = 0 := fun x =>
    sde7_M2_gamma hD hs hQ hQv hQd hcent x
  have hLmean : ∀ x, ∫ y, regularisedForceKernel 2 χ d g s x y ∂(vlasovMeasure g s) = 0 :=
    fun x => sde7_M2_L hD hs x
  have hΓ : ∫ x, ∫ y, ‖beG (sde5Qs Φ s Q) x y‖ ^ 2 ∂(vlasovMeasure g s) ∂(vlasovMeasure g s)
      ≤ (C * Real.sqrt G2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG2nn, ← hG2]
    exact sde7_M1 hD hs hQ hQd
  have ha : ∀ x, ∫ z, ‖regularisedForceKernel 2 χ d g s x z‖ ^ 2 ∂(vlasovMeasure g s)
      ≤ (Real.sqrt (C5 / d)) ^ 2 := fun x => by
    rw [Real.sq_sqrt (div_nonneg hC5 hd.le)]
    exact hrow x
  have key := sde6_triple N (vlasovMeasure g s) (beG (sde5Qs Φ s Q))
    (regularisedForceKernel 2 χ d g s) hγm hLm (mul_nonneg hMQ0 hC0) hγb
    (div_nonneg hC5 (pow_nonneg hd.le 2)) hb hγmean hLmean hΓ ha
  calc _ ≤ 6 * (N : ℝ)⁻¹ * ((C * Real.sqrt G2) ^ 2 * (Real.sqrt (C5 / d)) ^ 2) := key
    _ = 6 * (N : ℝ)⁻¹ * (C ^ 2 * G2 * (C5 / d)) := by
      rw [mul_pow, Real.sq_sqrt hG2nn, Real.sq_sqrt (div_nonneg hC5 hd.le)]

/-- L² bound for the transported centred pair term `C`, via `sde6_dot`. -/
lemma sde7_termC {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0)
    {C5 : ℝ} (hC5 : 0 ≤ C5)
    (hrow : ∀ z : Phase, ∫ w, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2
      ∂(vlasovMeasure g s) ≤ C5 / d)
    (hcol : ∀ w : Phase, ∫ z, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2
      ∂(vlasovMeasure g s) ≤ C5 / d)
    (hb : ∀ z w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ≤ C5 / d ^ 2)
    {N : ℕ} (hN : 2 ≤ N) {G2 : ℝ}
    (hG2 : ∫ z, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) = G2) :
    ∫ z : Fin N → Phase,
        (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          (⟪beG (sde5Qs Φ s Q) (z i) (z j), regularisedForceKernel 2 χ d g s (z i) (z j)⟫_ℝ
            - pairOverallMean (vlasovMeasure g s)
                (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
                  regularisedForceKernel 2 χ d g s x y⟫_ℝ))) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ (13 * (Real.sqrt ((N : ℝ)⁻¹) * (Real.sqrt (C5 / d) * (C * Real.sqrt G2))
          + (N : ℝ)⁻¹ * (C5 / d ^ 2 * (C * Real.sqrt G2)))) ^ 2 := by
  have hd : 0 < d := hD.d_pos
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hG2nn : 0 ≤ G2 := by
    rw [← hG2]
    exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  have hγm : Measurable (Function.uncurry (beG (sde5Qs Φ s Q))) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hLm : Measurable (Function.uncurry (regularisedForceKernel 2 χ d g s)) :=
    sde5_L_measurable hD hs
  have hγb : ∀ x y, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hΓ : ∫ x, ∫ y, ‖beG (sde5Qs Φ s Q) x y‖ ^ 2 ∂(vlasovMeasure g s) ∂(vlasovMeasure g s)
      ≤ (C * Real.sqrt G2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG2nn, ← hG2]
    exact sde7_M1 hD hs hQ hQd
  have hrow' : ∀ x, ∫ y, ‖regularisedForceKernel 2 χ d g s x y‖ ^ 2 ∂(vlasovMeasure g s)
      ≤ (Real.sqrt (C5 / d)) ^ 2 := fun x => by
    rw [Real.sq_sqrt (div_nonneg hC5 hd.le)]
    exact hrow x
  have hcol' : ∀ y, ∫ x, ‖regularisedForceKernel 2 χ d g s x y‖ ^ 2 ∂(vlasovMeasure g s)
      ≤ (Real.sqrt (C5 / d)) ^ 2 := fun y => by
    rw [Real.sq_sqrt (div_nonneg hC5 hd.le)]
    exact hcol y
  have hdot := sde6_dot hN (vlasovMeasure g s) (beG (sde5Qs Φ s Q))
    (regularisedForceKernel 2 χ d g s) hγm hLm (mul_nonneg hMQ0 hC0) hγb
    (div_nonneg hC5 (pow_nonneg hd.le 2)) hb (mul_nonneg hC0 (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _) hΓ hrow' hcol'
  have hfun : ∀ z : Fin N → Phase,
      (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          (⟪beG (sde5Qs Φ s Q) (z i) (z j), regularisedForceKernel 2 χ d g s (z i) (z j)⟫_ℝ
            - pairOverallMean (vlasovMeasure g s)
                (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y,
                  regularisedForceKernel 2 χ d g s x y⟫_ℝ))) ^ 2
        = (sde6G N (vlasovMeasure g s)
            (fun x y => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ) z) ^ 2 :=
    fun z => by
      congr 1
      exact sde7_C_eq (vlasovMeasure g s)
        (fun x y => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ) N z
  rw [integral_congr_ae (ae_of_all _ hfun)]
  have hR := sde7_sqrt_sq_le (integral_nonneg fun z => sq_nonneg _) hdot
  exact hR

/-- L² bound for the transported field term `E`, via `sde6_field_nom`. -/
lemma sde7_termE {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0)
    {N : ℕ} (hN : 2 ≤ N) {G2 : ℝ}
    (hG2 : ∫ z, ∫ z', ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) = G2) :
    ∫ z : Fin N → Phase,
        (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ⟪beG (sde5Qs Φ s Q) (z i) (z j), regularisedRieszField 2 χ d g s (position (z i))⟫_ℝ) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
      ≤ (18 * (Real.sqrt ((N : ℝ)⁻¹) * C * (C * Real.sqrt G2))) ^ 2 := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hG2nn : 0 ≤ G2 := by
    rw [← hG2]
    exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  have hγm : Measurable (Function.uncurry (beG (sde5Qs Φ s Q))) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hγb : ∀ x y, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hγmean : ∀ x, ∫ y, beG (sde5Qs Φ s Q) x y ∂(vlasovMeasure g s) = 0 := fun x =>
    sde7_M2_gamma hD hs hQ hQv hQd hcent x
  have hΓ : ∫ x, ∫ y, ‖beG (sde5Qs Φ s Q) x y‖ ^ 2 ∂(vlasovMeasure g s) ∂(vlasovMeasure g s)
      ≤ (C * Real.sqrt G2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG2nn, ← hG2]
    exact sde7_M1 hD hs hQ hQd
  have he : Measurable (fun x : Phase => regularisedRieszField 2 χ d g s (position x)) :=
    (sde7_E_cont hD hs).measurable
  have he_b : ∀ x : Phase, ‖regularisedRieszField 2 χ d g s (position x)‖ ≤ C := fun x =>
    hD.field s hs (position x)
  have hfn := sde6_field_nom hN (vlasovMeasure g s) (beG (sde5Qs Φ s Q)) hγm (mul_nonneg hMQ0 hC0)
    hγb hγmean (mul_nonneg hC0 (Real.sqrt_nonneg _)) hΓ
    (fun x => regularisedRieszField 2 χ d g s (position x)) he hC0 he_b
  have hfun : ∀ z : Fin N → Phase,
      (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ⟪beG (sde5Qs Φ s Q) (z i) (z j), regularisedRieszField 2 χ d g s (position (z i))⟫_ℝ) ^ 2
        = (((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          inner ℝ (beG (sde5Qs Φ s Q) (z i) (z j))
            (regularisedRieszField 2 χ d g s (position (z i)))) ^ 2 :=
    fun z => by rw [sde7_inv_sq]
  rw [integral_congr_ae (ae_of_all _ hfun)]
  exact sde7_sqrt_sq_le (integral_nonneg fun z => sq_nonneg _) hfn

end RieszChaos.ProofsB
