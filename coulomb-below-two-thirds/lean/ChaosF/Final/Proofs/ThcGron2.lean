module

public import ChaosF.Gen.Defs

/-! # Thermal part, item (3): the explicit uniform Gronwall constant.

The statement `thc_gronwall` has `∃ D` after `σ` and `p`.  Here `D` is explicit:
`D_T := (K₁ + C₂ (1+γ) T) exp((C₂+1) T) + γ`, uniformly in `σ ∈ [0,T]`, `p ≥ 0`, `Ca ≥ 0`, `Λ`, `B`, `M` as in
`thc_gronwall`.  The proof of `thc_gronwall` (ThcGronwall.lean) is repeated with the explicit constant for `σ`, and
`D_σ ≤ D_T` by monotonicity. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology

/-- The explicit constant of the Gronwall bound on `[0, σ]`. -/
noncomputable def thc_gronD (K₁ C₂ γ T : ℝ) : ℝ := (K₁ + C₂ * (1 + γ) * T) * Real.exp ((C₂ + 1) * T) + γ

set_option maxHeartbeats 800000 in
/-- The Gronwall bound on `[0, σ]` with the explicit constant `D_σ`. -/
theorem thc_gronwall_sigma {σ p γ C₂ K₁ : ℝ} (hσ : 0 ≤ σ) (hp : 0 ≤ p) (hγ : 0 ≤ γ) (hC₂ : 0 ≤ C₂)
    (hK₁ : 0 ≤ K₁) (Ca : ℝ) (Λ B M : ℝ → ℝ) (hCa : 0 ≤ Ca) (hΛc : ContinuousOn Λ (Icc 0 σ))
    (hMc : ContinuousOn M (Icc 0 σ)) (hMdef : ∀ t, M t = Λ t + γ * B t)
    (hB : ∀ t ∈ Icc 0 σ, -p ≤ B t ∧ B t ≤ Ca * p)
    (hint : ∀ t ∈ Icc 0 σ, |M t| ≤ K₁ * p + C₂ * ∫ s in (0:ℝ)..t, (p + max (Λ s) 0)) :
    ∀ t ∈ Icc 0 σ, |M t| ≤ thc_gronD K₁ C₂ γ σ * p ∧ Λ t ≤ thc_gronD K₁ C₂ γ σ * p ∧
      |Λ t| ≤ (thc_gronD K₁ C₂ γ σ + γ * Ca) * p := by
  unfold thc_gronD
  have hK0 : 0 < C₂ + 1 := by linarith
  have hA : 0 ≤ K₁ + C₂ * (1 + γ) * σ := by
    have := mul_nonneg (mul_nonneg hC₂ (by linarith : (0:ℝ) ≤ 1 + γ)) hσ
    linarith
  have hsub : ∀ t ∈ Icc 0 σ, uIcc (0:ℝ) t ⊆ Icc 0 σ := fun t ht =>
    uIcc_subset_Icc (left_mem_Icc.2 hσ) ht
  -- pointwise bound on the positive part of Lambda
  have hpt : ∀ s ∈ Icc 0 σ, p + max (Λ s) 0 ≤ (1 + γ) * p + |M s| := by
    intro s hs
    have hBs := hB s hs
    have h1 : γ * (-p) ≤ γ * B s := mul_le_mul_of_nonneg_left hBs.1 hγ
    have hΛ : Λ s = M s - γ * B s := by linarith [hMdef s]
    have h2 : Λ s ≤ |M s| + γ * p := by
      rw [hΛ]; linarith [le_abs_self (M s)]
    have h3 : 0 ≤ |M s| + γ * p := by have := abs_nonneg (M s); nlinarith
    have h4 : max (Λ s) 0 ≤ |M s| + γ * p := max_le h2 h3
    linarith
  have hGint : ∀ t ∈ Icc 0 σ, IntervalIntegrable (fun s => |M s|) volume 0 t := fun t ht =>
    ((hMc.mono (hsub t ht)).abs).intervalIntegrable
  -- integrated comparison
  have hint2 : ∀ t ∈ Icc 0 σ, ∫ s in (0:ℝ)..t, (p + max (Λ s) 0) ≤
      (1 + γ) * p * t + ∫ s in (0:ℝ)..t, |M s| := by
    intro t ht
    have hΛi : IntervalIntegrable (fun s => p + max (Λ s) 0) volume 0 t :=
      (continuousOn_const.add ((hΛc.mono (hsub t ht)).sup (continuousOn_const (c := (0:ℝ))))).intervalIntegrable
    have hmono : ∫ s in (0:ℝ)..t, (p + max (Λ s) 0) ≤ ∫ s in (0:ℝ)..t, ((1 + γ) * p + |M s|) :=
      intervalIntegral.integral_mono_on ht.1 hΛi
        ((intervalIntegrable_const).add (hGint t ht))
        (fun s hs => hpt s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hGint t ht),
      intervalIntegral.integral_const] at hmono
    simp only [sub_zero, smul_eq_mul] at hmono
    linarith
  -- pointwise bound on |M| in terms of G
  have hbound : ∀ t ∈ Icc 0 σ, |M t| ≤ (K₁ + C₂ * (1 + γ) * σ) * p + C₂ * ∫ s in (0:ℝ)..t, |M s| := by
    intro t ht
    have h1 := hint t ht
    have h2 := mul_le_mul_of_nonneg_left (hint2 t ht) hC₂
    have h3 : C₂ * ((1 + γ) * p * t) ≤ C₂ * ((1 + γ) * p * σ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by linarith) hp)) hC₂
    have h4 : (K₁ + C₂ * (1 + γ) * σ) * p = K₁ * p + C₂ * ((1 + γ) * p * σ) := by ring
    rw [h4]
    have h5 : C₂ * (∫ s in (0:ℝ)..t, (p + max (Λ s) 0)) ≤ C₂ * ((1 + γ) * p * t + ∫ s in (0:ℝ)..t, |M s|) := h2
    linarith
  -- G is nonnegative and has derivative |M|
  have hG0 : ∀ t ∈ Icc 0 σ, 0 ≤ ∫ s in (0:ℝ)..t, |M s| := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 (fun s _ => abs_nonneg (M s))
  have hcontAbs : ContinuousOn (fun s => |M s|) (Ioo 0 σ) := (hMc.mono Ioo_subset_Icc_self).abs
  have hGd : ∀ x ∈ Ioo 0 σ, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, |M s|) (|M x|) x := by
    intro x hx
    have hxI : x ∈ Icc 0 σ := Ioo_subset_Icc_self hx
    exact intervalIntegral.integral_hasDerivAt_right (hGint x hxI)
      ((hcontAbs.stronglyMeasurableAtFilter isOpen_Ioo x hx)) (hcontAbs.continuousAt (isOpen_Ioo.mem_nhds hx))
  -- auxiliary function J with J' <= 0
  set K := C₂ + 1 with hKdef
  set A := (K₁ + C₂ * (1 + γ) * σ) * p with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hA hp
  have hJd : ∀ x ∈ Ioo 0 σ, HasDerivAt
      (fun t => K * (∫ s in (0:ℝ)..t, |M s|) * Real.exp (-K * t) - A * (1 - Real.exp (-K * t)))
      (-(K * Real.exp (-K * x) * (A + K * (∫ s in (0:ℝ)..x, |M s|) - |M x|))) x := by
    intro x hx
    have he : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * x) * (-K * 1)) x :=
      ((hasDerivAt_id' x).const_mul (-K)).exp
    have h1 : HasDerivAt (fun t => K * (∫ s in (0:ℝ)..t, |M s|) * Real.exp (-K * t))
        ((K * |M x|) * Real.exp (-K * x) + (K * (∫ s in (0:ℝ)..x, |M s|)) * (Real.exp (-K * x) * (-K * 1))) x :=
      ((hGd x hx).const_mul K).mul he
    have h2 : HasDerivAt (fun t => A * (1 - Real.exp (-K * t)))
        (A * (-(Real.exp (-K * x) * (-K * 1)))) x :=
      (he.const_sub 1).const_mul A
    exact (h1.sub h2).congr_deriv (by ring)
  have hGc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, |M s|) (Icc 0 σ) := by
    have hu : uIcc (0:ℝ) σ = Icc 0 σ := uIcc_of_le hσ
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := σ)
      (f := fun s => |M s|) (by rw [hu]; exact (hMc.abs).integrableOn_Icc)
    rw [hu] at this
    exact this
  have hJc : ContinuousOn
      (fun t => K * (∫ s in (0:ℝ)..t, |M s|) * Real.exp (-K * t) - A * (1 - Real.exp (-K * t)))
      (Icc 0 σ) := by
    have hexp : Continuous fun t : ℝ => Real.exp (-K * t) := by fun_prop
    refine ContinuousOn.sub (ContinuousOn.mul (continuousOn_const.mul hGc) hexp.continuousOn) ?_
    exact continuousOn_const.mul (continuousOn_const.sub hexp.continuousOn)
  have hJanti : AntitoneOn
      (fun t => K * (∫ s in (0:ℝ)..t, |M s|) * Real.exp (-K * t) - A * (1 - Real.exp (-K * t)))
      (Icc 0 σ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -(K * Real.exp (-K * x) * (A + K * (∫ s in (0:ℝ)..x, |M s|) - |M x|)))
      (convex_Icc 0 σ) hJc ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hJd x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxI : x ∈ Icc 0 σ := Ioo_subset_Icc_self hx
      have hm := hbound x hxI
      have hG := hG0 x hxI
      have hC : C₂ * (∫ s in (0:ℝ)..x, |M s|) ≤ K * (∫ s in (0:ℝ)..x, |M s|) := by
        rw [hKdef]; nlinarith
      have hE : 0 ≤ K * Real.exp (-K * x) := mul_nonneg hK0.le (Real.exp_pos _).le
      have hkey : 0 ≤ K * Real.exp (-K * x) * (A + K * (∫ s in (0:ℝ)..x, |M s|) - |M x|) := by
        apply mul_nonneg hE
        linarith
      linarith
  -- consequences
  have hMD : ∀ t ∈ Icc 0 σ, |M t| ≤ ((K₁ + C₂ * (1 + γ) * σ) * Real.exp (K * σ)) * p := by
    intro t ht
    have hJle := hJanti (left_mem_Icc.2 hσ) ht ht.1
    simp only [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, sub_self, sub_zero,
      zero_mul] at hJle
    have hEE : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
      rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_right hJle (Real.exp_pos (K * t)).le
    have e1 : (K * (∫ s in (0:ℝ)..t, |M s|) * Real.exp (-K * t) - A * (1 - Real.exp (-K * t))) * Real.exp (K * t)
        = K * (∫ s in (0:ℝ)..t, |M s|) - A * (Real.exp (K * t) - 1) := by
      linear_combination (K * (∫ s in (0:ℝ)..t, |M s|) + A) * hEE
    rw [e1, zero_mul] at hmul
    have hG := hG0 t ht
    have hC : C₂ * (∫ s in (0:ℝ)..t, |M s|) ≤ K * (∫ s in (0:ℝ)..t, |M s|) := by
      rw [hKdef]; nlinarith
    have hm := hbound t ht
    have hexple : Real.exp (K * t) ≤ Real.exp (K * σ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0.le)
    have hAE : A * Real.exp (K * t) ≤ A * Real.exp (K * σ) := mul_le_mul_of_nonneg_left hexple hA0
    have hDA : (K₁ + C₂ * (1 + γ) * σ) * Real.exp (K * σ) * p = A * Real.exp (K * σ) := by
      rw [hAdef]; ring
    have hAE' : A * Real.exp (K * t) = A + A * (Real.exp (K * t) - 1) := by ring
    nlinarith
  intro t ht
  have hM := hMD t ht
  have hBt := hB t ht
  have hΛe : Λ t = M t - γ * B t := by linarith [hMdef t]
  have hγp : γ * (-p) ≤ γ * B t := mul_le_mul_of_nonneg_left hBt.1 hγ
  have hγn : γ * (-p) = -(γ * p) := by ring
  have hΛle : Λ t ≤ |M t| + γ * p := by linarith [le_abs_self (M t)]
  have hBabs : |B t| ≤ p + Ca * p := abs_le.2 ⟨by linarith [hBt.1, mul_nonneg hCa hp],
    by linarith [hBt.2, mul_nonneg hCa hp]⟩
  have hΛabs : |Λ t| ≤ |M t| + γ * |B t| := by
    rw [hΛe]
    have := abs_sub (M t) (γ * B t)
    rw [abs_mul, abs_of_nonneg hγ] at this
    exact this
  have hγB : γ * |B t| ≤ γ * (p + Ca * p) := mul_le_mul_of_nonneg_left hBabs hγ
  have hDe : ((K₁ + C₂ * (1 + γ) * σ) * Real.exp (K * σ) + γ) * p
      = ((K₁ + C₂ * (1 + γ) * σ) * Real.exp (K * σ)) * p + γ * p := by ring
  have hDe2 : ((K₁ + C₂ * (1 + γ) * σ) * Real.exp (K * σ) + γ + γ * Ca) * p
      = ((K₁ + C₂ * (1 + γ) * σ) * Real.exp (K * σ)) * p + γ * (p + Ca * p) := by ring
  have hγp0 : 0 ≤ γ * p := mul_nonneg hγ hp
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith


set_option maxHeartbeats 800000 in
/-- Item (3): the explicit uniform Gronwall bound, for every `σ ∈ [0,T]`. -/
theorem thc_gronwall_uniform {T σ p γ C₂ K₁ : ℝ} (hT : 0 ≤ T) (hσ : σ ∈ Icc 0 T) (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hC₂ : 0 ≤ C₂) (hK₁ : 0 ≤ K₁) (Ca : ℝ) (Λ B M : ℝ → ℝ) (hCa : 0 ≤ Ca) (hΛc : ContinuousOn Λ (Icc 0 σ))
    (hMc : ContinuousOn M (Icc 0 σ)) (hMdef : ∀ t, M t = Λ t + γ * B t)
    (hB : ∀ t ∈ Icc 0 σ, -p ≤ B t ∧ B t ≤ Ca * p)
    (hint : ∀ t ∈ Icc 0 σ, |M t| ≤ K₁ * p + C₂ * ∫ s in (0:ℝ)..t, (p + max (Λ s) 0)) :
    ∀ t ∈ Icc 0 σ, |M t| ≤ thc_gronD K₁ C₂ γ T * p ∧ Λ t ≤ thc_gronD K₁ C₂ γ T * p ∧
      |Λ t| ≤ (thc_gronD K₁ C₂ γ T + γ * Ca) * p := by
  have hσ0 : 0 ≤ σ := hσ.1
  have hσT : σ ≤ T := hσ.2
  have hmono : thc_gronD K₁ C₂ γ σ ≤ thc_gronD K₁ C₂ γ T := by
    unfold thc_gronD
    have h1 : (K₁ + C₂ * (1 + γ) * σ) ≤ (K₁ + C₂ * (1 + γ) * T) := by
      have : C₂ * (1 + γ) ≥ 0 := mul_nonneg hC₂ (by linarith)
      nlinarith
    have h2 : Real.exp ((C₂ + 1) * σ) ≤ Real.exp ((C₂ + 1) * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσT (by linarith))
    have h3 : 0 ≤ K₁ + C₂ * (1 + γ) * σ := by
      have : 0 ≤ C₂ * (1 + γ) * σ := mul_nonneg (mul_nonneg hC₂ (by linarith)) hσ0
      linarith
    have h4 : (K₁ + C₂ * (1 + γ) * σ) * Real.exp ((C₂ + 1) * σ)
        ≤ (K₁ + C₂ * (1 + γ) * T) * Real.exp ((C₂ + 1) * T) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
    linarith
  intro t ht
  obtain ⟨a, b, c⟩ := thc_gronwall_sigma hσ0 hp hγ hC₂ hK₁ Ca Λ B M hCa hΛc hMc hMdef hB hint t ht
  have hp' : thc_gronD K₁ C₂ γ σ * p ≤ thc_gronD K₁ C₂ γ T * p := mul_le_mul_of_nonneg_right hmono hp
  refine ⟨by linarith, by linarith, ?_⟩
  have : γ * Ca * p ≥ 0 := by positivity
  nlinarith

end ChaosF
