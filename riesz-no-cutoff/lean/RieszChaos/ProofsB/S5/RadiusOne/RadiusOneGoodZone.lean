module

public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneGood
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageScalingAdapter
public import RieszChaos.ProofsB.S7.S7Core

/-!
# The radius-one `good_zone`-compatible fibre neighbourhood

We package the radis-one propagation around every `fiberGood` point into the
minimal set satisfying the `good_zone` field of `S5FiberInput`:

```
fiberGoodZone := {z' | ∃ z, fiberGood z ∧ fiberScaledDist b' h z z' ≤ 1}.
```

On this set we record, eventually and uniformly in the time, configuration,
iteration count and indices:

* the good row-sum bound `≤ 2 * predictionTarget 0`;
* the scaled tested-path derivative norm bound by `m2Dstar`;
* differentiability of `fiberX` and of its coordinate sections everywhere
  (which in particular gives the `diff_x` and `diff_v` shapes on the zone).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos
open RieszChaos.ProofsB.S7

/-- The minimal `good_zone` set: all points at scaled distance at most one
from a fibre-good configuration. -/
noncomputable def fiberGoodZone
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) : Set Phase :=
  {z' | ∃ z : Phase,
    fiberGood α T f χ row flow n s N i j Z z ∧
    fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1}

/-- Symmetry of `fiberScaledDist` (local copy for this package). -/
lemma fiberScaledDist_symm_m2 (b h : ℝ) (z z' : Phase) :
    fiberScaledDist b h z z' = fiberScaledDist b h z' z := by
  unfold fiberScaledDist
  rw [norm_sub_rev (position z), norm_sub_rev (velocity z)]

/-- `fiberGoodZone` satisfies exact `good_zone` compatibility with threshold
`1`. -/
lemma fiberGoodZone_good_zone
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) :
    ∀ z z' : Phase,
      fiberGood α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 →
      z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z := by
  intro z z' hz hdist
  exact ⟨z, hz, hdist⟩

/-- Every good configuration belongs to `fiberGoodZone`. -/
lemma fiberGood_mem_fiberGoodZone
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) {z : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z) :
    z ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z :=
  ⟨z, hz, by rw [fiberScaledDist_self]; norm_num⟩

/-- Replacing the fibre configuration inside `testedFamily` at `start = j`
absorbs the update: `testedFamily` with `Function.update Z j z` is the same
family as `testedFamily` with `Z`. -/
lemma testedFamily_update_j
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) (z : Phase) (t : ℕ) (r : ℝ) (w : Phase) :
    testedFamily α χ row flow.Φ n s N i j j (Function.update Z j z) t r w =
      testedFamily α χ row flow.Φ n s N i j j Z t r w := by
  have hupd : Function.update (Function.update Z j z) j w = Function.update Z j w := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update, hk]
  simp only [testedFamily]
  rw [hupd]

/-- **Eventual derivative and row-sum propagation on `fiberGoodZone`.**  For
large `N`, uniformly over the time `s`, configuration `Z`, iteration count
`n`, distinct indices `i ≠ j`, and tested history `t ≤ n`, the scaled tested
path derivative is bounded by the explicit constant `m2Dstar` at every
scaled phase in the `good_zone` set, and the good row sum holds there. -/
theorem eventually_fiberGoodZone_radius_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ),
        (∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          (∑ k ∈ predictionIndexSet i j,
            predictionHAt row N (signB row N) flow.Φ s
              (unscalePhase (signBPrime row N) (signH row N)
                (scalePhase (signBPrime row N) (signH row N) z'))
              (unscalePhase (signBPrime row N) (signH row N)
                (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
            2 * predictionTarget row N 0) ∧
        (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
          ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
            ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z t) q)
              (scalePhase (signBPrime row N) (signH row N) z')‖ ≤
              m2Dstar (α := α) (T := T) (f := f) hf row N 1
                (forceOrderOneMajorant α χ hχ row)) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_testedFamily_local_deriv_bounds_of_good_radius_one
      (flow := flow) hα hχ hf hrow hd hdα] with N hNle hN
  intro s hs hT i j hij Z n
  constructor
  · intro z' hz'
    obtain ⟨z, hzgood, hdist⟩ := hz'
    let W : Config N := Function.update Z j z
    have hgoodW : PredictionGood 1 α T f χ flow s N W := hzgood
    have hWj : W j = z := by simp [W]
    have hgoodZone := hN s hs hT W hgoodW n i j j i
      (Or.inr rfl) (Or.inl rfl) hij.symm
    have hbpos : 0 < signBPrime row N := signBPrime_pos' row hNle
    have hhpos : 0 < signH row N := signH_pos'' row hNle
    have hsymm : fiberScaledDist (signBPrime row N) (signH row N) z' z ≤ 1 := by
      rwa [fiberScaledDist_symm_m2]
    have hmem : scalePhase (signBPrime row N) (signH row N) z' ∈
        Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (W j)) 1 := by
      rw [hWj]
      exact (RieszChaos.ProofsB.S5TwoPreimage.fiberScaledDist_le_one_iff_mem_closedBall
        (signBPrime row N) (signH row N) hbpos hhpos z' z).mp hsymm
    have hsum := hgoodZone.1 (scalePhase (signBPrime row N) (signH row N) z') hmem
    have hsum' : (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s z'
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        2 * predictionTarget row N 0 := by
      refine le_trans ?_ hsum
      refine Finset.sum_le_sum fun k hk => ?_
      have hkj : k ≠ j := (mem_predictionIndexSet.mp hk).2
      have hWk : W k = Z k := by
        dsimp [W]
        simp [hkj]
      have hzun : unscalePhase (signBPrime row N) (signH row N)
          (scalePhase (signBPrime row N) (signH row N) z') = z' :=
        unscalePhase_scalePhase hbpos.ne' hhpos.ne' z'
      rw [hWk, hzun]
    simpa [unscalePhase_scalePhase hbpos.ne' hhpos.ne'] using hsum'
  · intro t ht q hq z' hz'
    obtain ⟨z, hzgood, hdist⟩ := hz'
    let W : Config N := Function.update Z j z
    have hgoodW : PredictionGood 1 α T f χ flow s N W := hzgood
    have hWj : W j = z := by simp [W]
    have hgoodZone := hN s hs hT W hgoodW n i j j i
      (Or.inr rfl) (Or.inl rfl) hij.symm
    have hbpos : 0 < signBPrime row N := signBPrime_pos' row hNle
    have hhpos : 0 < signH row N := signH_pos'' row hNle
    have hsymm : fiberScaledDist (signBPrime row N) (signH row N) z' z ≤ 1 := by
      rwa [fiberScaledDist_symm_m2]
    have hmem : scalePhase (signBPrime row N) (signH row N) z' ∈
        Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (W j)) 1 := by
      rw [hWj]
      exact (RieszChaos.ProofsB.S5TwoPreimage.fiberScaledDist_le_one_iff_mem_closedBall
        (signBPrime row N) (signH row N) hbpos hhpos z' z).mp hsymm
    have hderiv := hgoodZone.2 t ht q hq
      (scalePhase (signBPrime row N) (signH row N) z') hmem
    have hfun : testedFamily α χ row flow.Φ n s N i j j W t =
        testedFamily α χ row flow.Φ n s N i j j Z t := by
      funext r w
      exact testedFamily_update_j (flow := flow) n s N i j Z z t r w
    rw [hfun] at hderiv
    exact hderiv

/-- The derivative bound on `fiberGoodZone` with an `N`-independent constant
`max m2IndependentDerivBound 4`. -/
theorem eventually_fiberGoodZone_deriv_bound_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ),
        ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
          ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
            ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z t) q)
              (scalePhase (signBPrime row N) (signH row N) z')‖ ≤
              max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 := by
  have hM : 0 ≤ forceOrderOneMajorant α χ hχ row :=
    forceOrderOneMajorant_nonneg hα hχ row hd
  filter_upwards [eventually_fiberGoodZone_radius_one
      (flow := flow) hα hχ hf hrow hd hdα,
    eventually_m2Dstar_le (α := α) (T := T) (f := f) hf row hrow
      (M := forceOrderOneMajorant α χ hχ row) hM]
    with N hzone hD
  intro s hs hT i j hij Z n t ht q hq z' hz'
  exact (hzone s hs hT i j hij Z n).2 t ht q hq z' hz' |>.trans hD

/-- Differentiability of `fiberX` at every phase, from the smoothness of the
tested iterates (with the canonical time input `u ∈ [0, h]`). -/
theorem fiberX_differentiableAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hij : i ≠ j) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N)
    (z : Phase) :
    DifferentiableAt ℝ (fiberX α χ row flow n s N i j u Z) z := by
  have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hhpos : 0 < signH row N := signH_pos'' row hN
  obtain ⟨H, _⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z (Or.inr rfl)
  let Γ : Phase → Phase := scaledPath (signBPrime row N) (signH row N)
    (testedFamily α χ row flow.Φ n s N i j j Z n) u
  have hcd : ContDiff ℝ (1 : ℕ∞) Γ := by
    simpa [Γ] using (H n).contDiff u hu
  have hΓdiff : DifferentiableAt ℝ Γ (scalePhase (signBPrime row N) (signH row N) z) :=
    hcd.differentiable (by simp) _
  have hEq : ∀ z' : Phase,
      fiberX α χ row flow n s N i j u Z z' =
        signBPrime row N • position
          (Γ (scalePhase (signBPrime row N) (signH row N) z')) := by
    intro z'
    simpa [Γ] using RieszChaos.ProofsB.S5TwoPreimage.fiberX_eq_scaledPosition_testedFamily
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      hij hN u Z z'
  have hFD := RieszChaos.ProofsB.S5TwoPreimage.hasFDerivAt_fiberX_of_scaledPath
    (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := u) (Z := Z)
    hEq hΓdiff.hasFDerivAt
  exact hFD.differentiableAt

/-- The `x`-section of `fiberX` is differentiable at every phase. -/
theorem fiberX_x_section_differentiableAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hij : i ≠ j) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N)
    (z : Phase) :
    DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z) := by
  have hFD := fiberX_differentiableAt (flow := flow) (s := s) (N := N) (i := i)
    (j := j) hα hχ hf hrow hd hdα hN hij hs hT n hu Z z
  have hmap : HasFDerivAt (fun x' : Pos => (x', velocity z))
      (ContinuousLinearMap.inl ℝ Pos Pos) (position z) :=
    hasFDerivAt_prodMk_left (position z) (velocity z)
  exact (hFD.hasFDerivAt.comp (position z) hmap).differentiableAt

/-- The `v`-section of `fiberX` is differentiable at every phase. -/
theorem fiberX_v_section_differentiableAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hij : i ≠ j) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N)
    (z : Phase) :
    DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z) := by
  have hFD := fiberX_differentiableAt (flow := flow) (s := s) (N := N) (i := i)
    (j := j) hα hχ hf hrow hd hdα hN hij hs hT n hu Z z
  have hmap : HasFDerivAt (fun v' : Pos => (position z, v'))
      (ContinuousLinearMap.inr ℝ Pos Pos) (velocity z) :=
    hasFDerivAt_prodMk_right (position z) (velocity z)
  exact (hFD.hasFDerivAt.comp (velocity z) hmap).differentiableAt

end RieszChaos.ProofsB.M2RadiusOne
