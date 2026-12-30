module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftUniform.T1aFrame
public import RieszChaos.ProofsB.SoftReverse.SdyKer

/-! # Two-trajectory Taylor estimate from a kernel frame (prefix `sdy_`)

For a frame `Φ` of the kernel `K` on `[0,T]` the difference of two trajectories started at time
`s` satisfies `x' = v`, `v' = E_r(x) - E_r(x')`.  The mean value inequality applied twice gives the
second order expansion of the relative position with constant `L * E`, where `L` is the Lipschitz
constant of the field and `E` the Lipschitz constant of the flow. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdy_fst_hasDerivWithinAt {f : ℝ → Phase} {f' : Phase} {S : Set ℝ} {r : ℝ}
    (h : HasDerivWithinAt f f' S r) :
    HasDerivWithinAt (fun u => position (f u)) (position f') S r :=
  ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt).comp_hasDerivWithinAt r h

lemma sdy_snd_hasDerivWithinAt {f : ℝ → Phase} {f' : Phase} {S : Set ℝ} {r : ℝ}
    (h : HasDerivWithinAt f f' S r) :
    HasDerivWithinAt (fun u => velocity (f u)) (velocity f') S r :=
  ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt).comp_hasDerivWithinAt r h

/-- **Two-trajectory Taylor estimate.** -/
theorem sdy_taylor_abstract {K : Pos → Pos} {T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) {L E : ℝ} (hL0 : 0 ≤ L) (hE0 : 0 ≤ E)
    (hL : ∀ t ∈ softTimeInterval T, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hE : ∀ u ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      dist (Φ u s z) (Φ u s z') ≤ E * dist z z') :
    ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖(position (Φ t s z) - position (Φ t s z')) - (position z - position z')
          - (t - s) • (velocity z - velocity z')‖ ≤ (L * E) * |t - s| ^ 2 * dist z z' := by
  intro t ht s hs z z'
  have hI : ∀ r ∈ uIcc s t, r ∈ softTimeInterval T := fun r hr =>
    uIcc_subset_Icc hs ht hr
  -- derivative of the relative position and of the relative velocity
  have hXd : ∀ r ∈ softTimeInterval T,
      HasDerivWithinAt (fun u => position (Φ u s z) - position (Φ u s z'))
        (velocity (Φ r s z) - velocity (Φ r s z')) (softTimeInterval T) r := by
    intro r hr
    exact (sdy_fst_hasDerivWithinAt (hframe.deriv r hr s hs z)).sub
      (sdy_fst_hasDerivWithinAt (hframe.deriv r hr s hs z'))
  have hVd : ∀ r ∈ softTimeInterval T,
      HasDerivWithinAt (fun u => velocity (Φ u s z) - velocity (Φ u s z'))
        (kernelRieszField K g r (position (Φ r s z)) -
          kernelRieszField K g r (position (Φ r s z'))) (softTimeInterval T) r := by
    intro r hr
    exact (sdy_snd_hasDerivWithinAt (hframe.deriv r hr s hs z)).sub
      (sdy_snd_hasDerivWithinAt (hframe.deriv r hr s hs z'))
  -- the derivative of the velocity difference is bounded by `L * (E * dist z z')`
  have hkE : ∀ r ∈ softTimeInterval T,
      ‖kernelRieszField K g r (position (Φ r s z)) -
          kernelRieszField K g r (position (Φ r s z'))‖ ≤ L * (E * dist z z') := by
    intro r hr
    exact (hL r hr _ _).trans (mul_le_mul_of_nonneg_left
      ((sdy_norm_position_sub_le _ _).trans (hE r hr s hs z z')) hL0)
  -- first integration: `‖V r - V s‖ ≤ C₁ ‖r - s‖`
  have hV : ∀ r ∈ uIcc s t,
      ‖(velocity (Φ r s z) - velocity (Φ r s z')) - (velocity (Φ s s z) - velocity (Φ s s z'))‖ ≤
        (L * (E * dist z z')) * ‖r - s‖ := by
    intro r hr
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => velocity (Φ u s z) - velocity (Φ u s z'))
      (f' := fun u => kernelRieszField K g u (position (Φ u s z)) -
          kernelRieszField K g u (position (Φ u s z')))
      (s := uIcc s t)
      (fun u hu => (hVd u (hI u hu)).mono (fun w hw => hI w hw))
      (fun u hu => hkE u (hI u hu))
      (convex_uIcc s t) (left_mem_uIcc) hr
  -- second integration of `h(r) = X r - (r - s) • (V s)`
  have hlin : ∀ r : ℝ, HasDerivAt (fun y : ℝ => (y - s) • (velocity z - velocity z'))
      (velocity z - velocity z') r := by
    intro r
    simpa using ((hasDerivAt_id r).sub_const s).smul_const (velocity z - velocity z')
  set hfun : ℝ → Pos := fun r =>
    (position (Φ r s z) - position (Φ r s z')) - (r - s) • (velocity z - velocity z') with hfun_def
  have hder : ∀ r ∈ uIcc s t, HasDerivWithinAt hfun
      ((velocity (Φ r s z) - velocity (Φ r s z')) - (velocity z - velocity z')) (uIcc s t) r := by
    intro r hr
    have h1 := (hXd r (hI r hr)).mono (fun w hw => hI w hw)
    have h2 := (hlin r).hasDerivWithinAt (s := uIcc s t)
    exact h1.sub h2
  have hbound : ∀ r ∈ uIcc s t,
      ‖(velocity (Φ r s z) - velocity (Φ r s z')) - (velocity z - velocity z')‖ ≤
        (L * (E * dist z z')) * |t - s| := by
    intro r hr
    have hr0 := hV r hr
    rw [hframe.identity s hs z, hframe.identity s hs z'] at hr0
    have hrs : |r - s| ≤ |t - s| := by
      rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - s),
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)]
        linarith
      · rw [abs_of_nonpos (by linarith : r - s ≤ 0), abs_of_nonpos (by linarith : t - s ≤ 0)]
        linarith
    have hnr : ‖r - s‖ = |r - s| := Real.norm_eq_abs _
    calc _ ≤ (L * (E * dist z z')) * ‖r - s‖ := hr0
      _ = (L * (E * dist z z')) * |r - s| := by rw [hnr]
      _ ≤ (L * (E * dist z z')) * |t - s| :=
        mul_le_mul_of_nonneg_left hrs (mul_nonneg hL0 (mul_nonneg hE0 dist_nonneg))
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_uIcc s t) (left_mem_uIcc) (right_mem_uIcc)
  have hs_eq : hfun s = position z - position z' := by
    simp only [hfun_def, hframe.identity s hs z, hframe.identity s hs z', sub_self, zero_smul,
      sub_zero]
  have ht_eq : hfun t = (position (Φ t s z) - position (Φ t s z')) -
      (t - s) • (velocity z - velocity z') := rfl
  have hmain : ‖(position (Φ t s z) - position (Φ t s z')) - (position z - position z')
          - (t - s) • (velocity z - velocity z')‖ = ‖hfun t - hfun s‖ := by
    rw [ht_eq, hs_eq]
    congr 1
    abel
  rw [hmain]
  calc ‖hfun t - hfun s‖ ≤ (L * (E * dist z z')) * |t - s| * ‖t - s‖ := hmv2
    _ = (L * E) * |t - s| ^ 2 * dist z z' := by rw [Real.norm_eq_abs]; ring

/-- The flow from `s` to `u` factors through time `0`. -/
lemma sdy_flow_eq_zero {K : Pos → Pos} {T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : sun_KernelSoftVlasovFrameOn K T g Φ)
    {u s : ℝ} (hu : u ∈ softTimeInterval T) (hs : s ∈ softTimeInterval T)
    (h0 : (0 : ℝ) ∈ softTimeInterval T) (z : Phase) :
    Φ u s z = Φ u 0 (Φ 0 s z) :=
  (hframe.composition u hu 0 h0 s hs z).symm

/-- Lipschitz constant of the flow for arbitrary times, from the constant on the
flows through time `0`. -/
lemma sdy_flow_lip_of_bounds {K : Pos → Pos} {T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) {E₀ : ℝ}
    (hE₀ : 0 ≤ E₀)
    (hf : ∀ t ∈ softTimeInterval T, ∀ z z' : Phase, dist (Φ t 0 z) (Φ t 0 z') ≤ E₀ * dist z z')
    (hb : ∀ t ∈ softTimeInterval T, ∀ z z' : Phase, dist (Φ 0 t z) (Φ 0 t z') ≤ E₀ * dist z z')
    (h0 : (0 : ℝ) ∈ softTimeInterval T) :
    ∀ u ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      dist (Φ u s z) (Φ u s z') ≤ (E₀ * E₀) * dist z z' := by
  intro u hu s hs z z'
  rw [sdy_flow_eq_zero hframe hu hs h0 z, sdy_flow_eq_zero hframe hu hs h0 z']
  calc dist (Φ u 0 (Φ 0 s z)) (Φ u 0 (Φ 0 s z'))
      ≤ E₀ * dist (Φ 0 s z) (Φ 0 s z') := hf u hu _ _
    _ ≤ E₀ * (E₀ * dist z z') := mul_le_mul_of_nonneg_left (hb s hs z z') hE₀
    _ = (E₀ * E₀) * dist z z' := by ring

end RieszChaos.ProofsB
