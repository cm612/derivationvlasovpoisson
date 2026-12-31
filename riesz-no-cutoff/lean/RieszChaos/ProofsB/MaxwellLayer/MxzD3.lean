module

public import RieszChaos.ProofsB.MaxwellLayer.MxzF

/-! # The residual of the truncated energy at one time -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw


/-- The residual of the truncated energy at one time `s ∈ [0,T]` is integrable, and its `L¹` norm
is bounded by the sum of the bounds of its four terms: the velocity part against the potential,
the modulated velocity part against the potential, the contribution of `c`, and the symbol. -/
theorem mxz_resid_at {T : ℝ} {f : ℝ → Phase → ℝ} {β : ℝ} (hf : PolyProfile T f) (hβ : 0 < β)
    (hsplit : MxzSplit) (hfield : MxzSplitField) (hE : StepEnergy') (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) {N : ℕ} (hN : 1 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {τ u : ℝ} (hτ : 0 < τ) (hr : 0 < rad N τ)
    (hrτ : rad N τ ≤ τ) (Λ : ℝ → ℝ) (hΛ : ContDiff ℝ 1 Λ) {CΛ : ℝ} (hCΛ : 0 ≤ CΛ)
    (hΛb : ∀ x, |deriv Λ x| ≤ CΛ) (hΛ1 : ∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1)
    (c : Pos → Pos) (hc : Continuous c) (a : Phase → Pos) (ha : Continuous a) {k : ℕ} {M : ℝ}
    (hcb : ∀ x, ‖c x‖ ≤ M * (1 + ‖x‖) ^ k) (hab : ∀ z, ‖a z‖ ≤ M * japaneseBracket z ^ k)
    (P : ConfigObservable N) (hPT : TransportDifferentiable T S P) {s : ℝ}
    (hsT : s ∈ Icc (0 : ℝ) T)
    (hvel : ∀ z, velocityScore f s z = -β • velocity z + s • c (position z) + u • a z)
    (hu : 0 ≤ u) (hs0 : 0 ≤ s) {E1 E3 E4 E64 EB : ℝ}
    (hMI : Integrable (fun Z => particleTransportDerivative T S P s Z +
      B f s a (rieszKernel 2) Z) (productLaw f s N))
    (hE4 : ∫ Z, |particleTransportDerivative T S P s Z + B f s a (rieszKernel 2) Z|
      ∂productLaw f s N ≤ E4)
    (hV : Integrable (fun Z => B f s velocity
      (fun y => rieszKernel 2 y + gradient (Y χ τ (rad N τ)) y) Z) (productLaw f s N))
    (hE1 : ∫ Z, |B f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ (rad N τ)) y) Z|
      ∂productLaw f s N ≤ E1)
    (hC3 : Integrable (fun Z => B f s (fun z => c (position z)) (rieszKernel 2) Z)
      (productLaw f s N))
    (hE3 : ∫ Z, |B f s (fun z => c (position z)) (rieszKernel 2) Z| ∂productLaw f s N ≤ E3)
    (hW64 : Integrable (fun Z => Wclamp T f χ τ (rad N τ) N s Z ^ (2 * 64)) (productLaw f s N))
    (hE64 : ∫ Z, Wclamp T f χ τ (rad N τ) N s Z ^ (2 * 64) ∂productLaw f s N ≤ E64)
    (hB2 : Integrable (fun Z => B f s velocity (gradient (Y χ τ (rad N τ))) Z ^ 2)
      (productLaw f s N))
    (hEB : ∫ Z, B f s velocity (gradient (Y χ τ (rad N τ))) Z ^ 2 ∂productLaw f s N ≤ EB) :
    Integrable (varSupResidualAt T f S (mxzQ Λ β u (Wclamp T f χ τ (rad N τ) N) P) s)
      (productLaw f s N) ∧
    ∫ Z, |varSupResidualAt T f S (mxzQ Λ β u (Wclamp T f χ τ (rad N τ) N) P) s Z|
      ∂productLaw f s N ≤
      β * E1 + β * ((1 + CΛ) * (((N : ℝ) * E64 + EB / (N : ℝ)) / 2)) + s * E3 + u * E4 := by
  have hs' : s ∈ profileTimeInterval T := ⟨hsT.1, by linarith [hsT.2]⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have : IsProbabilityMeasure (productLaw f s N) := mxz_prob_prod hf hs' N
  have : IsProbabilityMeasure (vlasovMeasure f s) := mxz_prob hf hs'
  obtain ⟨hmeasW, _, _⟩ := hE hf χ hχ N S hS τ (rad N τ) hr hrτ
  have hBm : Measurable (fun Z : Config N => B f s velocity (gradient (Y χ τ (rad N τ))) Z) :=
    mxz_B_measurable (mxe_gradient_continuous hχ hτ hr hrτ)
  have h2 : Measurable (fun Z : Config N => ((s, Z) : ℝ × Config N)) :=
    measurable_const.prodMk measurable_id
  have hWm0 := hmeasW.comp h2
  have hWm : Measurable (fun Z : Config N => Wclamp T f χ τ (rad N τ) N s Z) := hWm0
  have hm : Measurable (fun Z : Config N => 1 - deriv Λ (Wclamp T f χ τ (rad N τ) N s Z)) :=
    measurable_const.sub ((hΛ.continuous_deriv (le_refl _)).measurable.comp hWm)
  have hbd : ∀ Z : Config N, |1 - deriv Λ (Wclamp T f χ τ (rad N τ) N s Z)| ≤
      (1 + CΛ) * |Wclamp T f χ τ (rad N τ) N s Z| ^ 64 :=
    fun Z => mxz_one_sub_deriv (Λ := Λ) (C := CΛ) (q := 64) hCΛ hΛ1 hΛb
      (Wclamp T f χ τ (rad N τ) N s Z)
  have hw := mxz_weighted_L1 (m := fun Z : Config N => 1 - deriv Λ (Wclamp T f χ τ (rad N τ) N s Z))
    (w := fun Z : Config N => Wclamp T f χ τ (rad N τ) N s Z)
    (B := fun Z : Config N => B f s velocity (gradient (Y χ τ (rad N τ))) Z)
    (K := 1 + CΛ) (q := 64) (N := (N : ℝ)) (by linarith) hN0 hm hBm hbd hW64 hB2
  have hid : ∀ᵐ Z ∂productLaw f s N,
      varSupResidualAt T f S (mxzQ Λ β u (Wclamp T f χ τ (rad N τ) N) P) s Z =
        (-β * B f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ (rad N τ)) y) Z +
          β * ((1 - deriv Λ (Wclamp T f χ τ (rad N τ) N s Z)) *
            B f s velocity (gradient (Y χ τ (rad N τ))) Z)) +
        s * B f s (fun z => c (position z)) (rieszKernel 2) Z +
        u * (particleTransportDerivative T S P s Z + B f s a (rieszKernel 2) Z) := by
    filter_upwards [mxz_ae_free hf hs' N] with Z hZ
    exact mxz_resid_pointwise hf hsplit hfield hE χ hχ S hS hr hrτ Λ hΛ c hc a ha hcb hab P hPT
      hsT hvel Z hZ
  have hX1 := hV.const_mul (-β)
  have hX2 := hw.1.const_mul β
  have hX3 := hC3.const_mul s
  have hX4 := hMI.const_mul u
  obtain ⟨hint, hbound⟩ := mxz_sum_L1 hX1 hX2 hX3 hX4 hid
  refine ⟨hint, ?_⟩
  have b1 : ∫ Z, |-β * B f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ (rad N τ)) y) Z|
      ∂productLaw f s N ≤ β * E1 := by
    have e : ∀ Z : Config N, |-β * B f s velocity
        (fun y => rieszKernel 2 y + gradient (Y χ τ (rad N τ)) y) Z| =
        β * |B f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ (rad N τ)) y) Z| := by
      intro Z
      rw [abs_mul, abs_neg, abs_of_pos hβ]
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE1 hβ.le
  have hmono : ((N : ℝ) * ∫ Z, Wclamp T f χ τ (rad N τ) N s Z ^ (2 * 64) ∂productLaw f s N +
      (∫ Z, B f s velocity (gradient (Y χ τ (rad N τ))) Z ^ 2 ∂productLaw f s N) / (N : ℝ)) / 2 ≤
      ((N : ℝ) * E64 + EB / (N : ℝ)) / 2 := by
    have h1 : (N : ℝ) * ∫ Z, Wclamp T f χ τ (rad N τ) N s Z ^ (2 * 64) ∂productLaw f s N ≤
        (N : ℝ) * E64 := mul_le_mul_of_nonneg_left hE64 hN0.le
    have h2 : (∫ Z, B f s velocity (gradient (Y χ τ (rad N τ))) Z ^ 2 ∂productLaw f s N) /
        (N : ℝ) ≤ EB / (N : ℝ) := div_le_div_of_nonneg_right hEB hN0.le
    linarith
  have b2 : ∫ Z, |β * ((1 - deriv Λ (Wclamp T f χ τ (rad N τ) N s Z)) *
      B f s velocity (gradient (Y χ τ (rad N τ))) Z)| ∂productLaw f s N ≤
      β * ((1 + CΛ) * (((N : ℝ) * E64 + EB / (N : ℝ)) / 2)) := by
    have e : ∀ Z : Config N, |β * ((1 - deriv Λ (Wclamp T f χ τ (rad N τ) N s Z)) *
        B f s velocity (gradient (Y χ τ (rad N τ))) Z)| = β * |(1 - deriv Λ
          (Wclamp T f χ τ (rad N τ) N s Z)) * B f s velocity (gradient (Y χ τ (rad N τ))) Z| := by
      intro Z
      rw [abs_mul, abs_of_pos hβ]
    simp_rw [e]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    exact hw.2.trans (mul_le_mul_of_nonneg_left hmono (by linarith))
  have b3 : ∫ Z, |s * B f s (fun z => c (position z)) (rieszKernel 2) Z| ∂productLaw f s N ≤
      s * E3 := by
    have e : ∀ Z : Config N, |s * B f s (fun z => c (position z)) (rieszKernel 2) Z| =
        s * |B f s (fun z => c (position z)) (rieszKernel 2) Z| := by
      intro Z
      rw [abs_mul, abs_of_nonneg hs0]
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE3 hs0
  have b4 : ∫ Z, |u * (particleTransportDerivative T S P s Z + B f s a (rieszKernel 2) Z)|
      ∂productLaw f s N ≤ u * E4 := by
    have e : ∀ Z : Config N, |u * (particleTransportDerivative T S P s Z +
        B f s a (rieszKernel 2) Z)| = u * |particleTransportDerivative T S P s Z +
          B f s a (rieszKernel 2) Z| := by
      intro Z
      rw [abs_mul, abs_of_nonneg hu]
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE4 hu
  linarith [hbound, b1, b2, b3, b4]

end RieszChaos.ProofsB.Mxw
