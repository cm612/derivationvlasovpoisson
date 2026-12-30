module

public import RieszChaos.ProofsB.SoftReverse.SdgRowInc
public import RieszChaos.ProofsB.SoftReverse.SdgSup
public import RieszChaos.ProofsB.SoftReverse.Sdu2
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.SdoT
public import RieszChaos.ProofsB.SoftReverse.SdkCen1
public import RieszChaos.ProofsB.SoftUniform.MainSharp
public import RieszChaos.Proofs.BeOpenPos

/-! # Fourth moment of the pair-kernel increment (prefix `sdsc_`, item (5), part c1)

For `s ≤ t` in `[0,T]`, the kernel `P_{0,t} - P_{0,s}` is symmetric, separately centred, with row bound
`C' (t-s)(1+ℓ)` (`sdg_row_inc`) and sup bound `C' min(1/d, (t-s)/d²)` (`sdg_sup_inc`).  The sharp fourth-moment
bound `sun_pairKernelAverage_fourth_le_sharp` then gives, under `N² d³ ≥ 1` (i.e. `d ≥ N^{-2/3}`),
`E (B_N(P_{0,t}) - B_N(P_{0,s}))⁴ ≤ C' ((1+ℓ)|t-s|)²`.  The kernel `X` of `U - 1` comes from `sdu_X`.
The constant depends on `C`, `C₁` and the row constant `R` only. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The pair statistic is linear in the kernel. -/
lemma sdsc_pkA_sub {N : ℕ} (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => P x y - Q x y) Z
      = pairKernelAverage P Z - pairKernelAverage Q Z := by
  unfold pairKernelAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- The kernel of `U_{t,s} - 1` from `sdu_X`, with one constant `K` depending only on `C`. -/
theorem sdsc_kernel (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (C₁ d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∃ X : Phase → Phase → ℝ,
      Continuous (fun p : Phase × Phase => X p.1 p.2) ∧ (∃ B : ℝ, ∀ z z', |X z z'| ≤ B) ∧
      RepresentsIntegralOperator X (O.U t s - 1) ∧
      (∀ z, ∫ w, |X w z| ∂(vlasovMeasure g 0) ≤ K * (t - s)) ∧
      (∀ w, ∫ z', |X w z'| ∂(vlasovMeasure g 0) ≤ K * (t - s)) := by
  obtain ⟨Ck, hCk1, hker⟩ := sdk2_ker C
  refine ⟨Ck * Real.exp (2 * Ck), mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
  intro C₁ d T χ g Φ h O s hs t ht hst
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont h h0).measurable (h.pos 0 h0)
  have hk := hker d T χ g Φ h
  obtain ⟨Tt, hTc, hM, hrep, hfix⟩ := sdo_Tt_exists hk
  obtain ⟨X, -, hXrep, hXd, -, hXB, hXr, hXc⟩ := sdu_X hk hTc hM hrep hfix O t ht s hs
  have hts : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
  refine ⟨X, hXd.continuous, hXB, hXrep, fun z => ?_, fun w => ?_⟩
  · exact (hXc z).trans (le_of_eq (by rw [hts]))
  · exact (hXr w).trans (le_of_eq (by rw [hts]))

/-- **Item (5), first statement.** Fourth moment of the increment of the pair statistic, for `N² d³ ≥ 1`
(that is `d ≥ N^{-2/3}`), with a constant depending only on `C`, `C₁` and the row constant `R`. -/
theorem sdsc_fourth (C C₁ R : ℝ) (hC₁ : 0 ≤ C₁) (hR : 0 ≤ R) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      (∀ a ∈ softTimeInterval T, ∀ b ∈ softTimeInterval T, a ≤ b → ∀ z : Phase,
          ∫ z', (O.P a b z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (b - a) * (1 + Real.log (1 / d)) ∧
          ∫ z', (O.P a b z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (b - a) ^ 2 / d) →
      ∀ N : ℕ, 1 ≤ (N : ℝ) ^ 2 * d ^ 3 →
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
        ∫ Z : Config N, (pairKernelAverage (O.P 0 t) Z - pairKernelAverage (O.P 0 s) Z) ^ 4
            ∂(initialProductLaw (g 0) N)
          ≤ C' * ((1 + Real.log (1 / d)) * |t - s|) ^ 2 := by
  obtain ⟨K, hK0, hXL⟩ := sdsc_kernel C
  obtain ⟨Cr, hCr0, hrowL⟩ := sdg_row_inc C₁ K R hC₁ hK0 hR
  obtain ⟨Cs, hCs0, hsupL⟩ := sdg_sup_inc C₁ K hC₁ hK0
  refine ⟨8 * (Cr ^ 2 + Cr * Cs ^ 2), by positivity, ?_⟩
  intro d T χ g Φ h O hRowO N hN
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont h h0).measurable (h.pos 0 h0)
  have hd : 0 < d := h.d_pos
  have hd3 : 0 < d ^ 3 := by positivity
  have hN2 : 0 < (N : ℝ) ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [hd3]
  have hNinv : ((N : ℝ) ^ 2)⁻¹ ≤ d ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ hN2]
    linarith [hN]
  -- the key case `s ≤ t`
  have key : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t →
      ∫ Z : Config N, (pairKernelAverage (O.P 0 t) Z - pairKernelAverage (O.P 0 s) Z) ^ 4
          ∂(initialProductLaw (g 0) N)
        ≤ 8 * (Cr ^ 2 + Cr * Cs ^ 2) * ((1 + Real.log (1 / d)) * (t - s)) ^ 2 := by
    intro s hs t ht hst
    have h0s : 0 ≤ s := hs.1
    have hΔ : 0 ≤ t - s := sub_nonneg.mpr hst
    have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr h.d_le)
    have hXLs : ∀ a ∈ softTimeInterval T, ∀ b ∈ softTimeInterval T, a ≤ b →
        ∃ X : Phase → Phase → ℝ, Continuous (fun p : Phase × Phase => X p.1 p.2) ∧
          (∃ B : ℝ, ∀ z z', |X z z'| ≤ B) ∧ RepresentsIntegralOperator X (O.U b a - 1) ∧
          (∀ z, ∫ w, |X w z| ∂(vlasovMeasure g 0) ≤ K * (b - a)) ∧
          ∀ w, ∫ z', |X w z'| ∂(vlasovMeasure g 0) ≤ K * (b - a) := fun a ha b hb hab =>
      hXL C₁ d T χ g Φ h O a ha b hb hab
    have hXLs4 : ∀ a ∈ softTimeInterval T, ∀ b ∈ softTimeInterval T, a ≤ b →
        ∃ X : Phase → Phase → ℝ, Continuous (fun p : Phase × Phase => X p.1 p.2) ∧
          (∃ B : ℝ, ∀ z z', |X z z'| ≤ B) ∧ RepresentsIntegralOperator X (O.U b a - 1) ∧
          ∀ z, ∫ w, |X w z| ∂(vlasovMeasure g 0) ≤ K * (b - a) := by
      intro a ha b hb hab
      obtain ⟨X, h1, h2, h3, h4, -⟩ := hXLs a ha b hb hab
      exact ⟨X, h1, h2, h3, h4⟩
    -- row bound of the increment `P_{0,t} - P_{0,s}`
    have hrow1 : ∀ z : Phase, ∫ z', (O.P 0 t z z' - O.P 0 s z z') ^ 2 ∂(vlasovMeasure g 0)
        ≤ Cr * (t - s) * (1 + Real.log (1 / d)) := fun z =>
      (hrowL C d T χ g Φ h O hRowO hXLs 0 h0 s hs t ht h0s hst z).1
    -- sup bound of the increment
    have hsup1 : ∀ x y : Phase, |O.P 0 t x y - O.P 0 s x y|
        ≤ Cs * min (1 / d) ((t - s) / d ^ 2) := fun x y =>
      hsupL C d T χ g Φ h O hXLs4 0 h0 s hs t ht h0s hst x y
    have hPc : ∀ u ∈ softTimeInterval T, Continuous (fun p : Phase × Phase => O.P 0 u p.1 p.2) :=
      fun u hu => (O.P_C1 0 h0 u hu).continuous
    have hint1 : ∀ u ∈ softTimeInterval T, ∀ z : Phase,
        Integrable (fun z' => O.P 0 u z z') (vlasovMeasure g 0) := fun u hu z =>
      sdg_integrable_of_bdd ((hPc u hu).comp (continuous_const.prodMk continuous_id))
        (B := C₁ / d) (fun w => O.P_sup 0 h0 u hu z w)
    have hint2 : ∀ u ∈ softTimeInterval T, ∀ z' : Phase,
        Integrable (fun z => O.P 0 u z z') (vlasovMeasure g 0) := fun u hu z' =>
      sdg_integrable_of_bdd ((hPc u hu).comp (continuous_id.prodMk continuous_const))
        (B := C₁ / d) (fun w => O.P_sup 0 h0 u hu w z')
    have hHm : Measurable (Function.uncurry (fun x y => O.P 0 t x y - O.P 0 s x y)) :=
      (((hPc t ht).sub (hPc s hs))).measurable
    have hHsym : IsPointwiseSymmetricKernel (fun x y => O.P 0 t x y - O.P 0 s x y) := by
      intro x y
      show O.P 0 t x y - O.P 0 s x y = O.P 0 t y x - O.P 0 s y x
      rw [O.P_symm 0 h0 t ht x y, O.P_symm 0 h0 s hs x y]
    have hHcent : IsSeparatelyCentred (vlasovMeasure g 0) (fun x y => O.P 0 t x y - O.P 0 s x y) :=
      ⟨fun z => by
        show ∫ z', (O.P 0 t z z' - O.P 0 s z z') ∂(vlasovMeasure g 0) = 0
        rw [integral_sub (hint1 t ht z) (hint1 s hs z), (O.P_centred 0 h0 t ht).1 z,
          (O.P_centred 0 h0 s hs).1 z, sub_zero],
       fun z' => by
        show ∫ z, (O.P 0 t z z' - O.P 0 s z z') ∂(vlasovMeasure g 0) = 0
        rw [integral_sub (hint2 t ht z') (hint2 s hs z'), (O.P_centred 0 h0 t ht).2 z',
          (O.P_centred 0 h0 s hs).2 z', sub_zero]⟩
    have hL0 : 0 ≤ Cs * min (1 / d) ((t - s) / d ^ 2) :=
      mul_nonneg hCs0 (le_min (div_nonneg zero_le_one hd.le) (div_nonneg hΔ (sq_nonneg d)))
    have hR'2 : Real.sqrt (Cr * (t - s) * (1 + Real.log (1 / d))) ^ 2
        = Cr * (t - s) * (1 + Real.log (1 / d)) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg hCr0 hΔ) (by linarith))
    have hsun := sun_pairKernelAverage_fourth_le_sharp (μ := vlasovMeasure g 0)
      (fun _ : ℕ => fun x y => O.P 0 t x y - O.P 0 s x y)
      (fun _ => hHm) (fun _ => hHsym) (fun _ => hHcent)
      (R := Real.sqrt (Cr * (t - s) * (1 + Real.log (1 / d))))
      (L := Cs * min (1 / d) ((t - s) / d ^ 2))
      (Real.sqrt_nonneg _) hL0
      (fun _ x => by rw [hR'2]; exact hrow1 x)
      (fun _ x y => hsup1 x y)
    -- the arithmetic of the bound
    set R' := Real.sqrt (Cr * (t - s) * (1 + Real.log (1 / d))) with hR'def
    set L := Cs * min (1 / d) ((t - s) / d ^ 2) with hLdef
    set ℓ := Real.log (1 / d) with hℓdef
    have hm2 : min (1 / d) ((t - s) / d ^ 2) ^ 2 ≤ (t - s) / d ^ 3 := by
      have hm0 : 0 ≤ min (1 / d) ((t - s) / d ^ 2) :=
        le_min (div_nonneg zero_le_one hd.le) (div_nonneg hΔ (sq_nonneg d))
      have h1 : min (1 / d) ((t - s) / d ^ 2) ≤ 1 / d := min_le_left _ _
      have h2 : min (1 / d) ((t - s) / d ^ 2) ≤ (t - s) / d ^ 2 := min_le_right _ _
      calc min (1 / d) ((t - s) / d ^ 2) ^ 2
          = min (1 / d) ((t - s) / d ^ 2) * min (1 / d) ((t - s) / d ^ 2) := sq _
        _ ≤ (1 / d) * ((t - s) / d ^ 2) := mul_le_mul h1 h2 hm0 (by positivity)
        _ = (t - s) / d ^ 3 := by field_simp
    have hLsq : d ^ 3 * L ^ 2 ≤ Cs ^ 2 * (t - s) := by
      have e1 : L ^ 2 = Cs ^ 2 * min (1 / d) ((t - s) / d ^ 2) ^ 2 := by rw [hLdef, mul_pow]
      have e2 : d ^ 3 * L ^ 2 ≤ d ^ 3 * (Cs ^ 2 * ((t - s) / d ^ 3)) :=
        mul_le_mul_of_nonneg_left (by rw [e1]; exact mul_le_mul_of_nonneg_left hm2 (sq_nonneg Cs)) hd3.le
      calc d ^ 3 * L ^ 2 ≤ d ^ 3 * (Cs ^ 2 * ((t - s) / d ^ 3)) := e2
        _ = Cs ^ 2 * (t - s) := by field_simp
    have hX : ((N : ℝ) ^ 2)⁻¹ * R' ^ 2 * L ^ 2 ≤ Cr * Cs ^ 2 * ((1 + ℓ) * (t - s)) ^ 2 := by
      have hq : (1 + ℓ) * (t - s) ^ 2 ≤ ((1 + ℓ) * (t - s)) ^ 2 := by
        have : 0 ≤ ℓ * (1 + ℓ) * (t - s) ^ 2 := by
          have : 0 ≤ 1 + ℓ := by linarith
          positivity
        nlinarith [this]
      calc ((N : ℝ) ^ 2)⁻¹ * R' ^ 2 * L ^ 2
          = ((N : ℝ) ^ 2)⁻¹ * (R' ^ 2 * L ^ 2) := by ring
        _ ≤ d ^ 3 * (R' ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_right hNinv (by positivity)
        _ = R' ^ 2 * (d ^ 3 * L ^ 2) := by ring
        _ ≤ R' ^ 2 * (Cs ^ 2 * (t - s)) := mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = (Cr * (t - s) * (1 + ℓ)) * (Cs ^ 2 * (t - s)) := by rw [hR'2]
        _ = (Cr * Cs ^ 2) * ((1 + ℓ) * (t - s) ^ 2) := by ring
        _ ≤ (Cr * Cs ^ 2) * ((1 + ℓ) * (t - s)) ^ 2 :=
          mul_le_mul_of_nonneg_left hq (by positivity)
    have hR4 : R' ^ 4 = Cr ^ 2 * ((1 + ℓ) * (t - s)) ^ 2 := by
      have : R' ^ 4 = (R' ^ 2) ^ 2 := by ring
      rw [this, hR'2]
      ring
    have hpi : initialProductLaw (g 0) N = Measure.pi (fun _ : Fin N => vlasovMeasure g 0) := rfl
    have hcongr : (fun Z : Config N => (pairKernelAverage (O.P 0 t) Z - pairKernelAverage (O.P 0 s) Z) ^ 4)
        = fun Z => (pairKernelAverage (fun x y => O.P 0 t x y - O.P 0 s x y) Z) ^ 4 :=
      funext fun Z => by rw [sdsc_pkA_sub]
    rw [hpi, hcongr]
    refine le_trans (hsun N) ?_
    have hsum : R' ^ 4 + ((N : ℝ) ^ 2)⁻¹ * R' ^ 2 * L ^ 2
        ≤ Cr ^ 2 * ((1 + ℓ) * (t - s)) ^ 2 + Cr * Cs ^ 2 * ((1 + ℓ) * (t - s)) ^ 2 := by
      rw [hR4]
      linarith [hX]
    calc 8 * (R' ^ 4 + ((N : ℝ) ^ 2)⁻¹ * R' ^ 2 * L ^ 2)
        ≤ 8 * (Cr ^ 2 * ((1 + ℓ) * (t - s)) ^ 2 + Cr * Cs ^ 2 * ((1 + ℓ) * (t - s)) ^ 2) := by
          linarith [hsum]
      _ = 8 * (Cr ^ 2 + Cr * Cs ^ 2) * ((1 + ℓ) * (t - s)) ^ 2 := by ring
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact key s hs t ht hst
  · have hk := key t ht s hs hts
    have hfun : (fun Z : Config N =>
          (pairKernelAverage (O.P 0 t) Z - pairKernelAverage (O.P 0 s) Z) ^ 4)
        = fun Z => (pairKernelAverage (O.P 0 s) Z - pairKernelAverage (O.P 0 t) Z) ^ 4 :=
      funext fun Z => by ring
    have hab : |t - s| = s - t := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hts)
    rw [hfun, hab]
    exact hk

end RieszChaos.ProofsB
