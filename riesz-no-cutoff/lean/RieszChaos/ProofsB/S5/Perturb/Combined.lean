module

public import RieszChaos.ProofsB.S5.Perturb.FreeReferenceScaled
public import RieszChaos.ProofsB.S5.Perturb.LocalGoodExplicit
public import RieszChaos.ProofsB.S5.Perturb.LocalSmall
public import RieszChaos.ProofsB.S5.Perturb.SectionBounds

/-!
# Combined perturbation statements (including the free reference)

* `freeReferenceDelta` is the explicit `O(h)` bound comparing the derivative
  of the independent Vlasov characteristic with free transport.
* `testedFamily_local_deriv_perturbation_all_of_good` extends the local
  perturbation estimate to the `t = 0` independent iterate using the
  free-reference comparison, giving a single bound for all `t ≤ n`.
* `tendsto_signH_zero` and `tendsto_freeReferenceDelta_zero` show the free
  reference bound itself is eventually small.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

/-- Explicit `O(h)` free-reference comparison constant. -/
noncomputable def freeReferenceDelta
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f) (h : ℝ) : ℝ :=
  let K := vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile
  2 * (K * Real.exp (1 + K)) * h

lemma freeReferenceDelta_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ freeReferenceDelta (α := α) (T := T) hf h := by
  have hK1 := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hf.toBaseProfile
  have hK0 : 0 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile :=
    le_trans zero_le_one hK1
  dsimp [freeReferenceDelta]
  positivity

lemma tendsto_signH_zero (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
  have hhpos : 0 < (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  unfold signH lengthScale
  have h := (tendsto_rpow_neg_atTop hhpos).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

lemma tendsto_freeReferenceDelta_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => freeReferenceDelta (α := α) (T := T) hf (signH row N))
      atTop (𝓝 0) := by
  let K := vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile
  have h := (tendsto_signH_zero row hrow).const_mul (2 * (K * Real.exp (1 + K)))
  have h' : (fun N : ℕ => 2 * (K * Real.exp (1 + K)) * signH row N) =
      fun N : ℕ => freeReferenceDelta (α := α) (T := T) hf (signH row N) := by
    funext N
    dsimp [freeReferenceDelta, K]
  simpa [h'] using h

set_option maxHeartbeats 400000 in
/-- The `t = 0` tested family is the independent path, so the free-reference
comparison gives its perturbation bound uniformly in the scaled phase. -/
lemma testedFamily_zero_perturbation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h)
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {i j start : Fin N}
    {n : ℕ} {Z : Config N} :
    ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b h
          (testedFamily α χ row Φ n s N i j start Z 0) r) z -
        freeScaledCLM h r‖ ≤ freeReferenceDelta (α := α) (T := T) hf h := by
  intro r hr z
  have hfun : testedFamily α χ row Φ n s N i j start Z 0 =
      fun r z => independentPath Φ s r z := by
    funext r z
    exact testedFamily_zero α χ row Φ n s N i j start Z r z
  have hmain := norm_fderiv_scaledPath_independent_sub_freeScaledCLM_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
    hb hhpos hh1 hbh r hr z
  simpa [hfun, freeReferenceDelta] using hmain

set_option maxHeartbeats 600000 in
/-- Combined local perturbation statement for **all** `t ≤ n`, including
`t = 0`. -/
theorem testedFamily_local_deriv_perturbation_all_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) (hn : 1 ≤ n)
    (hsmallcore : LocalSmallnessCore row N C
      (forceOrderOneMajorant α χ hχ row) (forceOrderOneMajorant α χ hχ row)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
        (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
          (C + 1) * predictionTarget row N 0) ∧
      (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
            scaledLocalDstar (α := α) (T := T) hf row N C
              (forceOrderOneMajorant α χ hχ row)) ∧
      (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
            freeScaledCLM (signH row N) q‖ ≤
            max (freeReferenceDelta (α := α) (T := T) hf (signH row N))
              (scaledLocalDelta (α := α) (T := T) hf row N C
                (forceOrderOneMajorant α χ hχ row))) := by
  obtain ⟨ρ, hρpos, hrowsum, hderiv, hpert1⟩ :=
    testedFamily_local_deriv_perturbation_explicit_of_good (flow := flow)
      (s := s) (C := C) (N := N) (Z := Z) hα hχ hf hrow hd hdα hN hs hT
      hC hgood n i j start other hstart hother hne hn hsmallcore
  refine ⟨ρ, hρpos, hrowsum, hderiv, ?_⟩
  intro t ht q hq z hz
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0
    have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
    have hhpos : 0 < signH row N := signH_pos'' row hN
    have hh1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
    have hbh : signBPrime row N ≤ signH row N :=
      le_trans (signBPrime_le_signB_le_signH row hrow hN).1
        (signBPrime_le_signB_le_signH row hrow hN).2
    have h0 := testedFamily_zero_perturbation (α := α) (T := T) (f := f)
      (Φ := flow.Φ) hf flow.characteristic hs hT hbpos hhpos hh1 hbh
      (χ := χ) (row := row) (N := N) (i := i) (j := j) (start := start)
      (n := n) (Z := Z) q hq z
    exact h0.trans (le_max_left _ _)
  · have h1 := hpert1 t htpos ht q hq z hz
    exact h1.trans (le_max_right _ _)

end RieszChaos.S5Perturb

namespace RieszChaos.S5Perturb
open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S5TwoPreimage

lemma eventually_scaledLocalDelta_le_twentieth
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      scaledLocalDelta (α := α) (T := T) hf row N C
        (forceOrderOneMajorant α χ hχ row) ≤ (1 / 20 : ℝ) :=
  eventually_scaledLocalDelta_le hα hχ hf row hrow hd hC
    (by norm_num : (0 : ℝ) < 1 / 20)

lemma eventually_signH_mul_scaledLocalDelta_le_u_twentieth
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {C : ℝ} (hC : 0 ≤ C)
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop,
      signH row N * scaledLocalDelta (α := α) (T := T) hf row N C
        (forceOrderOneMajorant α χ hχ row) ≤ u / 20 :=
  eventually_signH_mul_scaledLocalDelta_le hα hχ hf row hrow hd hC
    (by positivity : (0 : ℝ) < u / 20)

lemma eventually_freeReferenceDelta_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      freeReferenceDelta (α := α) (T := T) hf (signH row N) ≤ ε :=
  (tendsto_freeReferenceDelta_zero hf row hrow).eventually (Iic_mem_nhds hε)

set_option maxHeartbeats 400000 in
/-- **Exact `1/20` and `u/20` section bounds on the good scaled ball.**  This
is the scaling-adapter form of the local perturbation estimate: once the
explicit local `δ` satisfies `δ ≤ 1/20` and `h δ ≤ u/20`, the unscaled
sections of `fiberX` satisfy the exact `S5FiberInput` derivative shapes. -/
theorem fiberX_section_deriv_close_twentieth_of_good_local
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (hsmallcore : LocalSmallnessCore row N 1
      (forceOrderOneMajorant α χ hχ row) (forceOrderOneMajorant α χ hχ row))
    (n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N)
    {Z : Config N} {z₀ : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z₀)
    (hδ1 : scaledLocalDelta (α := α) (T := T) hf row N 1
      (forceOrderOneMajorant α χ hχ row) ≤ (1 / 20 : ℝ))
    (hδu : signH row N * scaledLocalDelta (α := α) (T := T) hf row N 1
      (forceOrderOneMajorant α χ hχ row) ≤ u / 20) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ w : Phase,
        fiberScaledDist (signBPrime row N) (signH row N) w z₀ < ρ →
          (‖fderiv ℝ (fun x' : Pos =>
              fiberX α χ row flow n s N i j u Z (x', velocity w))
              (position w) - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ)) ∧
          (‖fderiv ℝ (fun v' : Pos =>
              fiberX α χ row flow n s N i j u Z (position w, v'))
              (velocity w) -
              u • (1 : Pos →L[ℝ] Pos)‖ ≤ u / 20) := by
  obtain ⟨ρ, hρpos, hbound⟩ := fiberX_section_deriv_close_of_good_local
    (flow := flow) (s := s) (N := N) (i := i) (j := j) hij hN hs hT
    hα hχ hf hrow hd hdα hsmallcore n hn hu0 huh hz
  refine ⟨ρ, hρpos, ?_⟩
  intro w hw
  obtain ⟨hx, hv⟩ := hbound w hw
  constructor
  · exact hx.trans hδ1
  · exact hv.trans hδu

end RieszChaos.S5Perturb
