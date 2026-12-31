module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs

/-! # zsp_4, step Mem (TARGET 2): square integrability of the kernel difference

For `s,t,u` in the profile time interval, the kernel `H = P s t - P s u` of the backward
operator is in `L²(μ0 × μ0)`, where `μ0 = vlasovMeasure (F N) 0`. This follows from the
pointwise bound `|P s v z w| ≤ C F(z)^{-1/8} F(w)^{-1/8}` in `ZsbRegular` (with `l = 1/16`) and
the finiteness of `∫ F^{-1/4} dμ0` in `ZspBasic.weight`. The constant may depend on `R`, `N`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsp4_memLp_H {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F)
    (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    (hF0 : ∀ N : ℕ, 1 ≤ N → ∀ z, 0 ≤ F N 0 z)
    (hFm : ∀ N : ℕ, 1 ≤ N → Measurable (F N 0))
    {R : ℝ} (hR : 0 < R) (N : ℕ) (hN : 1 ≤ N) {s t u : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hu : u ∈ profileTimeInterval T) :
    MemLp (Function.uncurry fun z w => (P R hR N hN).P s t z w - (P R hR N hN).P s u z w) 2
      ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) := by
  obtain ⟨hcont, hbd, -⟩ := hP
  obtain ⟨C, hC0, hC⟩ := hbd R hR (1 / 16) (by norm_num) (by norm_num)
  -- pointwise bound of each kernel `P s v`
  have hb1 : ∀ v ∈ profileTimeInterval T, ∀ z w : Phase,
      |(P R hR N hN).P s v z w| ≤
        C * (F N 0 z) ^ (-(1 / 8 : ℝ)) * (F N 0 w) ^ (-(1 / 8 : ℝ)) := by
    intro v hv z w
    have hC' := hC N hN s hs v hv
    dsimp only at hC'
    obtain ⟨-, -, hzw⟩ := hC'
    obtain ⟨-, -, hb2⟩ := hzw z w
    have hexp : -(2 * (1 / 16 : ℝ)) = -(1 / 8 : ℝ) := by norm_num
    rw [hexp] at hb2
    linarith [abs_nonneg ((P R hR N hN).P s v z w),
      norm_nonneg (fderiv ℝ (Function.uncurry ((P R hR N hN).P s v)) (z, w)),
      abs_nonneg (derivWithin (fun u => (P R hR N hN).P s u z w) (profileTimeInterval T) v),
      norm_nonneg (fderiv ℝ (fun p : Phase × Phase => derivWithin
        (fun u => (P R hR N hN).P s u p.1 p.2) (profileTimeInterval T) v) (z, w))]
  -- algebra of the exponents
  have hA2 : ∀ x : ℝ, 0 ≤ x → (x ^ (-(1 / 8 : ℝ))) ^ 2 = x ^ (-(1 / 4 : ℝ)) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  -- pointwise square bound of the difference kernel
  have hsq : ∀ z w : Phase,
      |(P R hR N hN).P s t z w - (P R hR N hN).P s u z w| ^ 2 ≤
        (4 * C ^ 2) * (F N 0 z ^ (-(1 / 4 : ℝ))) * (F N 0 w ^ (-(1 / 4 : ℝ))) := by
    intro z w
    have hH : |(P R hR N hN).P s t z w - (P R hR N hN).P s u z w| ≤
        2 * C * (F N 0 z ^ (-(1 / 8 : ℝ))) * (F N 0 w ^ (-(1 / 8 : ℝ))) := by
      calc |(P R hR N hN).P s t z w - (P R hR N hN).P s u z w|
          ≤ |(P R hR N hN).P s t z w| + |(P R hR N hN).P s u z w| := abs_sub _ _
        _ ≤ C * (F N 0 z) ^ (-(1 / 8 : ℝ)) * (F N 0 w) ^ (-(1 / 8 : ℝ)) +
              C * (F N 0 z) ^ (-(1 / 8 : ℝ)) * (F N 0 w) ^ (-(1 / 8 : ℝ)) :=
            add_le_add (hb1 t ht z w) (hb1 u hu z w)
        _ = 2 * C * (F N 0 z ^ (-(1 / 8 : ℝ))) * (F N 0 w ^ (-(1 / 8 : ℝ))) := by ring
    calc |(P R hR N hN).P s t z w - (P R hR N hN).P s u z w| ^ 2
        ≤ (2 * C * (F N 0 z ^ (-(1 / 8 : ℝ))) * (F N 0 w ^ (-(1 / 8 : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hH 2
      _ = (4 * C ^ 2) * ((F N 0 z ^ (-(1 / 8 : ℝ))) ^ 2) * ((F N 0 w ^ (-(1 / 8 : ℝ))) ^ 2) := by
          ring
      _ = (4 * C ^ 2) * (F N 0 z ^ (-(1 / 4 : ℝ))) * (F N 0 w ^ (-(1 / 4 : ℝ))) := by
          rw [hA2 _ (hF0 N hN z), hA2 _ (hF0 N hN w)]
  -- measurability of the kernel difference
  have hc : ∀ v ∈ profileTimeInterval T, Continuous fun p : Phase × Phase =>
      (P R hR N hN).P s v p.1 p.2 := by
    intro v hv
    have hmaps : ∀ p ∈ (univ : Set (Phase × Phase)), ((s, v), p) ∈
        (profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ (univ : Set (Phase × Phase)) :=
      fun p _ => ⟨⟨hs, hv⟩, trivial⟩
    have h1 := (hcont R hR N hN).comp
      (continuous_const.prodMk continuous_id).continuousOn hmaps
    exact continuousOn_univ.mp h1
  have hmeas : Measurable (Function.uncurry fun z w => (P R hR N hN).P s t z w - (P R hR N hN).P s u z w) :=
    ((hc t ht).sub (hc u hu)).measurable
  -- finiteness of the product integral
  have hw := (hb.weight (1 / 4 : ℝ) (by norm_num) (by norm_num))
  obtain ⟨c, hcfin, hcw⟩ := hw
  have hint : ∫⁻ z, ENNReal.ofReal (F N 0 z ^ (-(1 / 4 : ℝ)))
      ∂(vlasovMeasure (F N) 0) ≤ c := (hcw N hN 0 h0).1
  have hmz : Measurable fun z : Phase => ENNReal.ofReal (F N 0 z ^ (-(1 / 4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((hFm N hN).pow_const _)
  have hm2 : Measurable fun p : Phase × Phase =>
      ENNReal.ofReal (F N 0 p.1 ^ (-(1 / 4 : ℝ))) * ENNReal.ofReal (F N 0 p.2 ^ (-(1 / 4 : ℝ))) :=
    (hmz.comp measurable_fst).mul (hmz.comp measurable_snd)
  have hprodeq : ∫⁻ p : Phase × Phase,
      ENNReal.ofReal (F N 0 p.1 ^ (-(1 / 4 : ℝ))) * ENNReal.ofReal (F N 0 p.2 ^ (-(1 / 4 : ℝ)))
      ∂((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) =
      (∫⁻ z, ENNReal.ofReal (F N 0 z ^ (-(1 / 4 : ℝ))) ∂(vlasovMeasure (F N) 0)) *
        ∫⁻ z, ENNReal.ofReal (F N 0 z ^ (-(1 / 4 : ℝ))) ∂(vlasovMeasure (F N) 0) :=
    lintegral_prod_mul hmz.aemeasurable hmz.aemeasurable
  have hprod : ∫⁻ p : Phase × Phase,
      ENNReal.ofReal (4 * C ^ 2) * (ENNReal.ofReal (F N 0 p.1 ^ (-(1 / 4 : ℝ))) *
        ENNReal.ofReal (F N 0 p.2 ^ (-(1 / 4 : ℝ))))
      ∂((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0))
      ≤ ENNReal.ofReal (4 * C ^ 2) * (c * c) := by
    rw [lintegral_const_mul _ hm2, hprodeq]
    exact mul_le_mul le_rfl (mul_le_mul hint hint (zero_le) (zero_le)) (zero_le) (zero_le)
  have hfin : ∫⁻ p : Phase × Phase, ‖Function.uncurry
      (fun z w => (P R hR N hN).P s t z w - (P R hR N hN).P s u z w) p‖ₑ ^ (2 : ℝ)
      ∂((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) < ⊤ := by
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hprod
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hcfin hcfin)))
    refine lintegral_mono fun p => ?_
    show ‖(P R hR N hN).P s t p.1 p.2 - (P R hR N hN).P s u p.1 p.2‖ₑ ^ 2 ≤ _
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    have ha : 0 ≤ F N 0 p.1 ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (hF0 N hN _) _
    have hb' : 0 ≤ F N 0 p.2 ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (hF0 N hN _) _
    have h4 : (0 : ℝ) ≤ 4 * C ^ 2 := by positivity
    calc ENNReal.ofReal (|(P R hR N hN).P s t p.1 p.2 - (P R hR N hN).P s u p.1 p.2| ^ 2)
        ≤ ENNReal.ofReal (4 * C ^ 2 * F N 0 p.1 ^ (-(1 / 4 : ℝ)) * F N 0 p.2 ^ (-(1 / 4 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (hsq p.1 p.2)
      _ = ENNReal.ofReal (4 * C ^ 2) * (ENNReal.ofReal (F N 0 p.1 ^ (-(1 / 4 : ℝ))) *
            ENNReal.ofReal (F N 0 p.2 ^ (-(1 / 4 : ℝ)))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg h4 ha), ENNReal.ofReal_mul h4]
          ring
  exact (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hmeas.aestronglyMeasurable).2 (by simpa [ENNReal.toReal_ofNat] using hfin)

end RieszChaos.ProofsB
