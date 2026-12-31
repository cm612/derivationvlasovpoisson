module

public import RieszChaos.ProofsB.MaxwellLayer.MxeJ

/-! # The transport derivative of the energy correction

Along a collision-free particle flow the energy correction `W_t(S_{t-s} Z)` is differentiable
within the interval at `t = s`, and its derivative is the pair average `B_s(velocity, ∇Y)` of the
velocity kernel. The proof differentiates the three pieces of the Lagrangian expansion: the pair
sum of `Y` along the particles, the one-variable means along the characteristics, and the double
mean along the characteristics. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The transport derivative of the energy correction along a collision-free particle flow equals
the pair average `B_s(velocity, ∇Y)` (TeX 2200–2204). -/
theorem mxe_transport_hasDerivWithin {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z) :
    HasDerivWithinAt (fun t => W f χ τ r N t (S (t - s) Z))
      (B (N := N) f s velocity (gradient (Y χ τ r)) Z) (profileTimeInterval T) s := by
  have hI := mxe_convex_interval T
  have hprob := mxe_prob_zero h
  -- the pair sum of `Y` along the particles
  have hA : HasDerivWithinAt
      (fun t => ∑ i : Fin N, ∑ j : Fin N,
        if i < j then Y χ τ r (position (S (t - s) Z i) - position (S (t - s) Z j)) else 0)
      (∑ i : Fin N, ∑ j : Fin N, if i < j then
        ⟪gradient (Y χ τ r) (position (S (s - s) Z i) - position (S (s - s) Z j)),
          velocity (S (s - s) Z i) - velocity (S (s - s) Z j)⟫_ℝ else 0)
      (profileTimeInterval T) s := by
    refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact mxe_Y_pair_hasDerivWithin hχ hτ hr hrτ
        (a := fun u => position (S (u - s) Z i)) (b := fun u => position (S (u - s) Z j))
        (α := fun u => velocity (S (u - s) Z i)) (β := fun u => velocity (S (u - s) Z j))
        (mxe_flow_pos_hasDerivAt hS hZ s s i).hasDerivWithinAt
        (mxe_flow_pos_hasDerivAt hS hZ s s j).hasDerivWithinAt
    · simp only [if_neg hij]
      exact hasDerivWithinAt_const _ _ _
  have hG : ∀ i : Fin N, HasDerivWithinAt
      (fun t => ∫ z, Y χ τ r (position (S (t - s) Z i) - position (Φ t 0 z)) ∂(vlasovMeasure f 0))
      (∫ z, ⟪gradient (Y χ τ r) (position (S (s - s) Z i) - position (Φ s 0 z)),
        velocity (S (s - s) Z i) - velocity (Φ s 0 z)⟫_ℝ ∂(vlasovMeasure f 0))
      (profileTimeInterval T) s := by
    intro i
    obtain ⟨V, hV⟩ := mxe_flow_vel_bound (T := T) hS hZ s i
    exact mxe_mean_hasDerivWithin hχ hτ hr hrτ h hΦ
      (x := fun u => position (S (u - s) Z i)) (v := fun t => velocity (S (t - s) Z i))
      (fun t _ => (mxe_flow_pos_hasDerivAt hS hZ s t i).hasDerivWithinAt) ⟨V, hV⟩ hs
  have hGs : HasDerivWithinAt
      (fun t => ∑ i : Fin N, ∫ z, Y χ τ r (position (S (t - s) Z i) - position (Φ t 0 z))
        ∂(vlasovMeasure f 0))
      (∑ i : Fin N, ∫ z, ⟪gradient (Y χ τ r) (position (S (s - s) Z i) - position (Φ s 0 z)),
        velocity (S (s - s) Z i) - velocity (Φ s 0 z)⟫_ℝ ∂(vlasovMeasure f 0))
      (profileTimeInterval T) s :=
    HasDerivWithinAt.fun_sum fun i _ => hG i
  have hD := mxe_double_hasDerivWithin hχ hτ hr hrτ h hΦ hs
  have hkey := (((hA.sub (hGs.const_mul ((N : ℝ) - 1))).add
    (hD.const_mul ((∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0)))).const_mul
    ((N : ℝ)⁻¹))
  have hkc := mxe_ker_continuous hχ hτ hr hrτ
  have hfin : (N : ℝ)⁻¹ *
      ((∑ i : Fin N, ∑ j : Fin N, if i < j then
          ⟪gradient (Y χ τ r) (position (S (s - s) Z i) - position (S (s - s) Z j)),
            velocity (S (s - s) Z i) - velocity (S (s - s) Z j)⟫_ℝ else 0) -
        ((N : ℝ) - 1) * ∑ i : Fin N, ∫ z, ⟪gradient (Y χ τ r) (position (S (s - s) Z i) -
            position (Φ s 0 z)), velocity (S (s - s) Z i) - velocity (Φ s 0 z)⟫_ℝ
            ∂(vlasovMeasure f 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) *
          ∫ p : Phase × Phase, ⟪gradient (Y χ τ r) (position (Φ s 0 p.1) - position (Φ s 0 p.2)),
            velocity (Φ s 0 p.1) - velocity (Φ s 0 p.2)⟫_ℝ
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) =
      B (N := N) f s velocity (gradient (Y χ τ r)) Z := by
    rw [mxe_B_expansion hχ hτ hr hrτ f s Z]
    simp only [sub_self, hS.zero]
    have eA : (∑ i : Fin N, ∑ j : Fin N, if i < j then
          ⟪gradient (Y χ τ r) (position (Z i) - position (Z j)), velocity (Z i) - velocity (Z j)⟫_ℝ
          else 0) = ∑ i : Fin N, ∑ j : Fin N,
            if i < j then ker velocity (gradient (Y χ τ r)) (Z i) (Z j) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i < j
      · simp only [if_pos hij, mxe_ker_eq_inner]
      · simp only [if_neg hij]
    have eG : ∀ i : Fin N, (∫ z, ⟪gradient (Y χ τ r) (position (Z i) - position (Φ s 0 z)),
          velocity (Z i) - velocity (Φ s 0 z)⟫_ℝ ∂(vlasovMeasure f 0)) =
          ∫ w, ker velocity (gradient (Y χ τ r)) (Z i) w ∂(vlasovMeasure f s) := by
      intro i
      rw [mxe_pf_single (k := ker velocity (gradient (Y χ τ r))) hΦ hs hkc (Z i)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => (mxe_ker_eq_inner _ _ _).symm
    have eD : (∫ p : Phase × Phase, ⟪gradient (Y χ τ r) (position (Φ s 0 p.1) - position (Φ s 0 p.2)),
          velocity (Φ s 0 p.1) - velocity (Φ s 0 p.2)⟫_ℝ
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) =
        ∫ z, (∫ w, ker velocity (gradient (Y χ τ r)) z w ∂(vlasovMeasure f s))
          ∂(vlasovMeasure f s) := by
      rw [mxe_pf_double (k := ker velocity (gradient (Y χ τ r))) hΦ hs hkc
        (mxe_double_integrable hχ hτ hr hrτ h hΦ hs)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => (mxe_ker_eq_inner _ _ _).symm
    rw [eA, Finset.sum_congr rfl fun i _ => eG i, eD]
  have hW : HasDerivWithinAt (fun t => W f χ τ r N t (S (t - s) Z)) _ (profileTimeInterval T) s :=
    hkey.congr (fun t ht => mxe_W_expansion hχ hτ hr hrτ h hΦ ht (S (t - s) Z))
      (mxe_W_expansion hχ hτ hr hrτ h hΦ hs (S (s - s) Z))
  exact hW.congr_deriv hfin

end ProofsB.Mxw
end RieszChaos
