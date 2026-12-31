module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.SignCore.SglField
public import RieszChaos.ProofsB.MaxwellLayer.MxfA4

/-! # Part 1: positivity, the characteristic family and the field of a Maxwell profile

Positivity and the field bound follow from the characteristic flow. The polynomial profile
`mxt_profile` and the log-derivative bounds `mxt_log_poly` are in `MxtD`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The exponent `2` is an admissible Riesz exponent. -/
theorem mxt_isRieszExponent_two : IsRieszExponent 2 := ⟨by norm_num, by norm_num⟩

/-- The field of a Maxwell profile is uniformly bounded and Lipschitz in the phase variables. -/
theorem mxt_field_bl {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : UniformBoundedLipschitzField 2 T f :=
  sgl_field_boundedLipschitz mxt_isRieszExponent_two h.classical h.schwartz

/-- The initial value `f 0` is strictly positive. -/
theorem mxt_initial_pos {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (w : Phase) : 0 < f 0 w := by
  obtain ⟨x, v⟩ := w
  rw [h.initial x v]
  have hc : 0 < (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos h.hβ (mul_pos two_pos Real.pi_pos)) _
  exact mul_pos (mul_pos (h.density_pos x) hc) (Real.exp_pos _)

/-- Along a characteristic family, `f_t(Φ_{t,0} w) = f_0(w)` for a classical solution. -/
theorem mxt_liouville {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ) :
    ∀ t ∈ profileTimeInterval T, ∀ w : Phase, f t (Φ t 0 w) = f 0 w := by
  intro t ht w
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  -- the derivative along the characteristic vanishes on `[0, T+1]`
  have hderiv : ∀ τ ∈ profileTimeInterval T,
      HasDerivWithinAt (fun r : ℝ => f r (Φ r 0 w)) 0 (profileTimeInterval T) τ := by
    intro τ hτ
    have hc : HasDerivWithinAt (fun r : ℝ => ((r, Φ r 0 w) : ℝ × Phase))
        (((1 : ℝ), vlasovField α f τ (Φ τ 0 w)) : ℝ × Phase) (profileTimeInterval T) τ :=
      (hasDerivWithinAt_id τ _).prodMk (hΦ.deriv τ hτ 0 h0 w)
    have hmaps : MapsTo (fun r : ℝ => ((r, Φ r 0 w) : ℝ × Phase))
        (profileTimeInterval T) ((profileTimeInterval T) ×ˢ (univ : Set Phase)) :=
      fun r hr => ⟨hr, mem_univ _⟩
    have hF : HasFDerivWithinAt (fun p : ℝ × Phase => f p.1 p.2)
        (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
          ((profileTimeInterval T) ×ˢ (univ : Set Phase)) (τ, Φ τ 0 w))
        ((profileTimeInterval T) ×ˢ (univ : Set Phase)) (τ, Φ τ 0 w) :=
      ((hcl.contDiffOn.differentiableOn (by norm_num)) _
        ⟨hτ, mem_univ _⟩).hasFDerivWithinAt
    have hcomp := hF.comp_hasDerivWithinAt τ hc (hmaps)
    have hval := hcl.equation τ hτ (Φ τ 0 w)
    have hvec : (((1 : ℝ), vlasovField α f τ (Φ τ 0 w)) : ℝ × Phase) =
        (1, (velocity (Φ τ 0 w), rieszField α f τ (position (Φ τ 0 w)))) := rfl
    rw [hvec, hval] at hcomp
    exact hcomp
  have hcont : ContinuousOn (fun r : ℝ => f r (Φ r 0 w)) (Icc 0 (T + 1)) := by
    intro τ hτ
    exact (hderiv τ hτ).continuousWithinAt
  have hd : ∀ x ∈ Ico (0 : ℝ) (T + 1), HasDerivWithinAt (fun r : ℝ => f r (Φ r 0 w)) 0
      (Ici x) x := by
    intro x hx
    refine (hderiv x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) fun y hy => ⟨le_trans hx.1 hy.1, hy.2⟩
  have hconst := constant_of_has_deriv_right_zero hcont hd t ht
  have hh := hconst
  have h0' : f 0 (Φ 0 0 w) = f 0 w := by rw [hΦ.identity 0 h0 w]
  rw [← h0']
  exact hh

/-- The characteristic family of a Maxwell profile exists on `[0, T+1]`. -/
theorem mxt_flow {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily 2 T f Φ :=
  mxf_flow h

/-- Positivity of `f_t` on `[0, T+1]`: `f_t = f_0 ∘ Φ_{0,t}`. -/
theorem mxt_positive {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z := by
  obtain ⟨Φ, hΦ⟩ := mxt_flow h
  intro t ht z
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hL := mxt_liouville h.classical hΦ t ht (Φ 0 t z)
  have hcomp : Φ t 0 (Φ 0 t z) = z := by
    rw [hΦ.composition t ht 0 h0 t ht z, hΦ.identity t ht z]
  rw [hcomp] at hL
  rw [hL]
  exact mxt_initial_pos h _

/-- The smoothness of the density `ρ₀`, read off from `f_0(x, 0)`. -/
theorem mxt_rho_contDiff {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : ContDiff ℝ (⊤ : ℕ∞) ρ₀ := by
  have hc : 0 < (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos h.hβ (mul_pos two_pos Real.pi_pos)) _
  have hf0 : ContDiff ℝ (⊤ : ℕ∞) (f 0) :=
    h.schwartz.contDiff 0 ⟨le_rfl, by linarith [h.hT]⟩
  have hfun : ρ₀ = fun x : Pos => f 0 (x, 0) / ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ)) := by
    funext x
    rw [h.initial x 0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    field_simp
  rw [hfun]
  exact (hf0.comp (contDiff_id.prodMk contDiff_const)).div_const _

end ProofsB.Mxw

end RieszChaos
