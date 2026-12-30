module

public import RieszChaos.ProofsB.ZeroSub.ZskHS
public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.Zero.ZmoInt

/-! # Square integrability of the regular backward kernels in each row -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

theorem zsc_backward_hs (H : ZsbFamily α T f F (rieszField α f))
    {D : LinearisedData α T f} {χ : ℝ → ℝ} {P : ZsbArray D F χ} (hp : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry ((P R hR n hn).P s t)) ∧
      IsHilbertSchmidtKernel (vlasovMeasure (F n) 0) ((P R hR n hn).P s t) := by
  obtain ⟨C, hC, hb⟩ := hp.2.1 R hR (1/16) (by norm_num) (by norm_num)
  obtain ⟨hc, _, hpoint⟩ := hb n hn s hs t ht
  let K := (P R hR n hn).P s t
  let g := F n 0
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  have hg : Measurable g := H.meas n 0 h0
  have hgpos : ∀ z, 0 < g z := (H.trans n hn).positive 0 h0
  have hKg : Measurable (Function.uncurry K) := hc.continuous.measurable
  refine ⟨hKg, (zsk_hilbertSchmidtKernel_iff hg (fun z => (hgpos z).le) hKg).mpr ?_⟩
  have hl (p : Phase × Phase) :
      ‖zsbLift g K p‖ ≤ C * (g p.1 * g p.2) ^ (3/8 : ℝ) := by
    have h := (hpoint p.1 p.2).2.2
    have hbound : ‖K p.1 p.2‖ ≤ C * g p.1 ^ (-(2 * (1/16 : ℝ))) *
        g p.2 ^ (-(2 * (1/16 : ℝ))) := by
      rw [Real.norm_eq_abs]
      exact le_trans (le_add_of_nonneg_right (norm_nonneg _))
        ((le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (norm_nonneg _)).trans h))
    have h := zsk_absorb_endpoint_weights (hgpos p.1) (hgpos p.2) hbound
    convert h using 1 <;> norm_num [zsbLift]
  obtain ⟨A, hA, hd⟩ := H.decay 28
  let v (z : Phase) : ℝ := g z ^ (3 / 4 : ℝ)
  have hv : Integrable v := by
    have hi := (Zmo.zmo_int hg hgpos hA (hd n hn 0 h0) (q := 1/4)
      (by norm_num) (by norm_num)).1
    convert hi using 1 <;> norm_num [v]
  have hi : Integrable (fun p : Phase × Phase => (C^2) * (v p.1 * v p.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (hv.mul_prod hv).const_mul _
  have hnn (p : Phase × Phase) : 0 ≤ C^2 * (v p.1 * v p.2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (hgpos _).le _)
      (Real.rpow_nonneg (hgpos _).le _))
  refine lt_of_le_of_lt (b := ∫⁻ p : Phase × Phase, ENNReal.ofReal (C^2 * (v p.1 * v p.2)) ∂volume) ?_ ?_
  · apply lintegral_mono
    intro p
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (C * (g p.1 * g p.2) ^ (3/8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hl p) 2
      _ = C^2 * (v p.1 * v p.2) := by
        change _ = C^2 * (g p.1 ^ (3/4 : ℝ) * g p.2 ^ (3/4 : ℝ))
        rw [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg (hgpos _).le (hgpos _).le)]
        norm_num
        simp [Real.mul_rpow (hgpos _).le (hgpos _).le]
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]
    exact ENNReal.ofReal_lt_top


theorem zsc_backward_slice (H : ZsbFamily α T f F (rieszField α f))
    {D : LinearisedData α T f} {χ : ℝ → ℝ} {P : ZsbArray D F χ} (hp : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (z : Phase) : Integrable ((P R hR n hn).P s t z) (vlasovMeasure (F n) 0) := by
  obtain ⟨C, hC, hb⟩ := hp.2.1 R hR (1/16) (by norm_num) (by norm_num)
  obtain ⟨hc, _, hpoint⟩ := hb n hn s hs t ht
  let K := (P R hR n hn).P s t
  let g := F n 0
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  have hg : Measurable g := H.meas n 0 h0
  have hgpos : ∀ w, 0 < g w := (H.trans n hn).positive 0 h0
  have hmeas : Measurable (K z) := hc.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨A, hA, hd⟩ := H.decay 28
  have hi := ((Zmo.zmo_int hg hgpos hA (hd n hn 0 h0) (q := 1/8)
    (by norm_num) (by norm_num)).1).const_mul (C * g z ^ (-(1/8 : ℝ)))
  rw [vlasovMeasure, integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hi.mono' ((hg.ennreal_ofReal.ennreal_toReal.smul hmeas).aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, smul_eq_mul, ENNReal.toReal_ofReal (hgpos w).le,
    abs_mul, abs_of_nonneg (hgpos w).le]
  have hb' : |K z w| ≤ C * g z ^ (-(1/8 : ℝ)) * g w ^ (-(1/8 : ℝ)) := by
    convert le_trans (le_add_of_nonneg_right (norm_nonneg _))
      ((le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hpoint z w).2.2)) using 1
    exact congrArg (fun a : ℝ => C * g z ^ a * g w ^ a) (by norm_num)
  calc
    _ ≤ g w * (C * g z ^ (-(1/8 : ℝ)) * g w ^ (-(1/8 : ℝ))) :=
      mul_le_mul_of_nonneg_left hb' (hgpos w).le
    _ = _ := by
      change _ = (C * g z ^ (-(1/8 : ℝ))) * g w ^ (1 - 1/8 : ℝ)
      rw [sub_eq_add_neg, Real.rpow_add (hgpos w), Real.rpow_one]
      ring

#print axioms zsc_backward_hs
#print axioms zsc_backward_slice

end RieszChaos.ProofsB
