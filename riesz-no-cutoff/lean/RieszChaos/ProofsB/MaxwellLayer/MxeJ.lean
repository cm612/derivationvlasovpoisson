module

public import RieszChaos.ProofsB.MaxwellLayer.MxeI

/-! # Expansions of the energy correction and of the kernel average

For `t` in the interval the energy correction `W_t` is written with the one-variable means and the
double mean of `Y` along the characteristics, and `B(velocity, ∇Y)` with the same structure for the
kernel `ker velocity (∇Y)` against the time-`s` density. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- From `N · P = X` the pair average is `N⁻¹ · X`. -/
theorem mxe_pa_eq {N : ℕ} {P : ℝ} {X : ℝ} (h : (N : ℝ) * P = X) (h0 : N = 0 → P = 0) :
    P = (N : ℝ)⁻¹ * X := by
  rw [← h]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [h0 hN]
    simp
  · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- The kernel `ker velocity L` written with the inner product in the other order. -/
theorem mxe_ker_eq_inner (L : Pos → Pos) (z w : Phase) :
    ker velocity L z w = ⟪L (position z - position w), velocity z - velocity w⟫_ℝ := by
  unfold ker
  exact real_inner_comm _ _

/-- The energy correction at time `t` in the Lagrangian form along the frame. -/
theorem mxe_W_expansion {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {N : ℕ} {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (Z : Config N) :
    W f χ τ r N t Z = (N : ℝ)⁻¹ *
      ((∑ i : Fin N, ∑ j : Fin N, if i < j then Y χ τ r (position (Z i) - position (Z j)) else 0) -
        ((N : ℝ) - 1) * ∑ i : Fin N,
          ∫ z, Y χ τ r (position (Z i) - position (Φ t 0 z)) ∂(vlasovMeasure f 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) *
          ∫ p : Phase × Phase, Y χ τ r (position (Φ t 0 p.1) - position (Φ t 0 p.2))
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have := mxe_prob_zero h
  have hm : ∀ i : Fin N, ∫ w, Y χ τ r (position (Z i) - position w) ∂(vlasovMeasure f t) =
      ∫ z, Y χ τ r (position (Z i) - position (Φ t 0 z)) ∂(vlasovMeasure f 0) :=
    fun i => mxe_mean_eq hχ hτ hr hrτ hΦ ht (position (Z i))
  have hd := mxe_double_eq hχ hτ hr hrτ h hΦ ht
  unfold W
  refine mxe_pa_eq ?_ (fun hN => ?_)
  swap
  · subst hN
    simp [pairKernelAverage_of_le_one]
  rw [mxe_centred_expansion (vlasovMeasure f t)
    (fun z w => Y χ τ r (position z - position w))
    (fun z w => by
      show Y χ τ r (position z - position w) = Y χ τ r (position w - position z)
      rw [← neg_sub, mxe_Y_even])
    Z]
  simp only [hm, hd]

/-- The pair average `B(velocity, ∇Y)` in the expanded form. -/
theorem mxe_B_expansion {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) (f : ℝ → Phase → ℝ) (s : ℝ) {N : ℕ} (Z : Config N) :
    B (N := N) f s velocity (gradient (Y χ τ r)) Z = (N : ℝ)⁻¹ *
      ((∑ i : Fin N, ∑ j : Fin N,
          if i < j then ker velocity (gradient (Y χ τ r)) (Z i) (Z j) else 0) -
        ((N : ℝ) - 1) * ∑ i : Fin N,
          ∫ w, ker velocity (gradient (Y χ τ r)) (Z i) w ∂(vlasovMeasure f s) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) *
          ∫ z, (∫ w, ker velocity (gradient (Y χ τ r)) z w ∂(vlasovMeasure f s))
            ∂(vlasovMeasure f s)) := by
  unfold B
  refine mxe_pa_eq ?_ (fun hN => ?_)
  swap
  · subst hN
    simp [pairKernelAverage_of_le_one]
  exact mxe_centred_expansion (vlasovMeasure f s) (ker velocity (gradient (Y χ τ r)))
    (fun z w => mxe_ker_symm hχ hτ hr hrτ z w) Z

/-- Composition of a measurable pair kernel with a measurable map on each factor. -/
theorem mxe_meas_pair_comp {k : Phase → Phase → ℝ}
    (hk : Measurable (fun p : Phase × Phase => k p.1 p.2)) {F : Phase → Phase}
    (hF : Measurable F) : Measurable (fun p : Phase × Phase => k (F p.1) (F p.2)) :=
  hk.comp ((hF.comp measurable_fst).prodMk (hF.comp measurable_snd))

/-- The integrand of the double derivative is integrable against the product of initial
densities. -/
theorem mxe_double_integrable {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Integrable (fun p : Phase × Phase =>
      ker velocity (gradient (Y χ τ r)) (Φ s 0 p.1) (Φ s 0 p.2))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have := mxe_prob_zero h
  obtain ⟨Cg, hCg0, hCg⟩ := mxe_gradient_Y_bound hχ hτ hr hrτ
  obtain ⟨E, hE0, hE⟩ := mxe_vel_bound hΦ h
  have hv1 : Integrable (fun p : Phase × Phase => ‖velocity p.1‖)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (mxe_vel_integrable h).comp_fst _
  have hv2 : Integrable (fun p : Phase × Phase => ‖velocity p.2‖)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (mxe_vel_integrable h).comp_snd _
  have hK : Continuous (fun p : Phase × Phase => ker velocity (gradient (Y χ τ r)) p.1 p.2) :=
    mxe_ker_continuous hχ hτ hr hrτ
  have hmeas : Measurable (fun p : Phase × Phase =>
      ker velocity (gradient (Y χ τ r)) (Φ s 0 p.1) (Φ s 0 p.2)) :=
    mxe_meas_pair_comp hK.measurable (hΦ.pushes_measure s hs).measurable
  have hbdd : Integrable (fun p : Phase × Phase =>
      Cg * ((2 * E + ‖velocity p.1‖) + ‖velocity p.2‖))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    ((((integrable_const (2 * E)).add hv1).add hv2)).const_mul Cg
  refine hbdd.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (gradient (Y χ τ r)
    (position (Φ s 0 p.1) - position (Φ s 0 p.2)))
    (velocity (Φ s 0 p.1) - velocity (Φ s 0 p.2))
  have h2 := hCg (position (Φ s 0 p.1) - position (Φ s 0 p.2))
  have h3 := norm_sub_le (velocity (Φ s 0 p.1)) (velocity (Φ s 0 p.2))
  have h4 := hE s hs p.1
  have h5 := hE s hs p.2
  have h6 : ‖velocity (Φ s 0 p.1) - velocity (Φ s 0 p.2)‖ ≤
      ‖velocity p.1‖ + ‖velocity p.2‖ + 2 * E := by linarith
  have key : ‖⟪gradient (Y χ τ r) (position (Φ s 0 p.1) - position (Φ s 0 p.2)),
      velocity (Φ s 0 p.1) - velocity (Φ s 0 p.2)⟫_ℝ‖ ≤
      Cg * ((2 * E + ‖velocity p.1‖) + ‖velocity p.2‖) := by
    refine h1.trans ?_
    have := mul_le_mul h2 h6 (norm_nonneg _) hCg0
    linarith
  rw [mxe_ker_eq_inner]
  exact key

end ProofsB.Mxw
end RieszChaos
