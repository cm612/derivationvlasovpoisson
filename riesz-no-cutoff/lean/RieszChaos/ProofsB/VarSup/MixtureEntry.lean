module

public import RieszChaos.Information.PosteriorMeasure
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

set_option maxHeartbeats 150000 in
/-- The doubled parameter box has unique derivatives at all its points. -/
theorem varSup_doubled_uniqueDiff {a : ℝ} (ha : 0 < a) (ell : ℕ) :
    UniqueDiffOn ℝ (doubledParameterBox a ell) := by
  apply uniqueDiffOn_convex
  · have he : doubledParameterBox a ell =
        ⋂ i : Fin ell, (EuclideanSpace.proj (𝕜:= ℝ) i) ⁻¹' Set.Icc (-(2 * a)) (2 * a) := by
      ext η
      simp only [doubledParameterBox, mem_ofPred_eq, mem_iInter, Set.mem_preimage, Set.mem_Icc, abs_le]
      rfl
    rw [he]
    exact convex_iInter fun i => (convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (𝕜:= ℝ) i).toLinearMap
  · have hb : Metric.ball (0 : ParameterSpace ell) (2 * a) ⊆ doubledParameterBox a ell := by
      intro η hη i
      have hh : ‖η‖ < 2 * a := by simpa [Metric.mem_ball, dist_zero_right] using hη
      exact ((show |η i| ≤ ‖η‖ from by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:= 2) η i).trans hh.le)
    exact ⟨0, interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self (by linarith))⟩

set_option maxHeartbeats 150000 in
/-- For mixture fraction `δ`, the remaining score mass is nonnegative
and costs at most `δ * (f + W)`. -/
theorem varSup_mixture_weight (δ f W : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hf : 0 ≤ f) (hW : 0 ≤ W)
    (hq : 0 < (1 - δ) * f + δ * W) :
    let q := (1 - δ) * f + δ * W
    let w := ((1 - δ) * f) / q
    0 ≤ f - w^2 * q ∧ f - w^2 * q ≤ δ * (f + W) := by
  dsimp only
  set A := (1 - δ) * f
  set B := δ * W
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hδ') hf
  have hB : 0 ≤ B := mul_nonneg hδ hW
  have hq' : 0 < A + B := hq
  have hw : A / (A + B) ≤ 1 := (div_le_one hq').mpr (le_add_of_nonneg_right hB)
  have hw₀ : 0 ≤ A / (A + B) := div_nonneg hA hq'.le
  have h0 : f - (A / (A + B))^2 * (A + B) = δ * f + (A / (A + B)) * B := by
    have he : f - A = δ * f := by dsimp [A]; ring
    calc
      _ = f - A / (A + B) * A := by field_simp
      _ = (f - A) + A / (A + B) * B := by field_simp; ring
      _ = _ := by rw [he]
  rw [h0]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ δ * f + B := add_le_add_right (mul_le_of_le_one_left hB hw) _
    _ = _ := by dsimp [B]; ring

set_option maxHeartbeats 150000 in
/-- Multiplying both scores by the mixture's chain - rule weight changes their
weighted Gram entry by at most twice the mixture fraction times a uniform
bound on the score product. -/
theorem varSup_mixture_entry (f W u v : Phase → ℝ) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hB : 0 ≤ B)
    (hf : Integrable f) (hW : Integrable W) (hf₁ : ∫ z, f z = 1)
    (hW₁ : ∫ z, W z = 1)
    (hpos : ∀ᵐ z : Phase, 0 ≤ f z ∧ 0 ≤ W z ∧ 0 < (1 - δ) * f z + δ * W z)
    (hbound : ∀ᵐ z : Phase, |u z * v z| ≤ B) :
    let q : Phase → ℝ := fun z => (1 - δ) * f z + δ * W z
    let w : Phase → ℝ := fun z => ((1 - δ) * f z) / q z
    Integrable (fun z => u z * v z * f z) →
    Integrable (fun z => u z * v z * w z^2 * q z) →
    |(∫ z, u z * v z * f z) - ∫ z, u z * v z * w z^2 * q z| ≤ 2 * δ * B := by
  dsimp only
  intro hu hv
  rw [← integral_sub hu hv]
  apply abs_integral_le_integral_abs.trans
  have hid : Integrable (fun z => (B * δ) * (f z + W z)) := (hf.add hW).const_mul _
  calc
    _ ≤ ∫ z, (B * δ) * (f z + W z) := by
      apply integral_mono_ae (hu.sub hv).abs hid
      filter_upwards [hpos, hbound] with z hz hbez
      let q := (1 - δ) * f z + δ * W z
      let w := ((1 - δ) * f z) / q
      have h := varSup_mixture_weight δ (f z) (W z) hδ hδ' hz.1 hz.2.1 hz.2.2
      change 0 ≤ f z - w^2 * q ∧ f z - w^2 * q ≤ δ * (f z + W z) at h
      change |u z * v z * f z - u z * v z * w^2 * q| ≤ _
      rw [show u z * v z * f z - u z * v z * w^2 * q = (u z * v z) * (f z - w^2 * q) by ring,
        abs_mul, abs_of_nonneg h.1]
      calc
        _ ≤ B * (f z - w^2 * q) := mul_le_mul_of_nonneg_right hbez h.1
        _ ≤ B * (δ * (f z + W z)) := mul_le_mul_of_nonneg_left h.2 hB
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, integral_add hf hW, hf₁, hW₁]; ring

set_option maxHeartbeats 150000 in
theorem varSup_fixed_mixture_score {ell : ℕ} (f : ParameterSpace ell → Phase → ℝ)
    (W : Phase → ℝ) (δ a : ℝ) (η : ParameterSpace ell) (z : Phase)
    (huniq : UniqueDiffWithinAt ℝ (doubledParameterBox a ell) η)
    (hf : 0 < f η z) (hq : 0 < (1 - δ) * f η z + δ * W z)
    (D : ParameterSpace ell →L[ℝ] ℝ)
    (hD : HasFDerivWithinAt (fun ξ => f ξ z) D (doubledParameterBox a ell) η) :
    let q (ξ : ParameterSpace ell) (z : Phase) := (1 - δ) * f ξ z + δ * W z
    ∀ i, fisherScore q a η z i = ((1 - δ) * f η z / q η z) * fisherScore f a η z i := by
  intro q i
  have hQ : HasFDerivWithinAt (fun ξ => q ξ z) ((1 - δ) • D) (doubledParameterBox a ell) η :=
    (hD.const_mul (1 - δ)).add_const (δ * W z)
  unfold fisherScore
  rw [(hQ.log hq.ne').fderivWithin huniq, (hD.log hf.ne').fderivWithin huniq]
  change (q η z)⁻¹ * ((1 - δ) * D (EuclideanSpace.single i (1:ℝ))) =
    ((1 - δ) * f η z / q η z) * ((f η z)⁻¹ * D (EuclideanSpace.single i (1:ℝ)))
  have hqn : q η z ≠ 0 := hq.ne'
  field_simp [hf.ne', hqn]

set_option maxHeartbeats 150000 in
/-- Adding a fixed reference density with weight `δ` changes each Fisher entry
by at most `2 * δ * B^2` when the original scores are bounded by `B`. -/
theorem varSup_mixture_fisher_entry {ell : ℕ} {a δ B : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hB : 0 ≤ B)
    (g : ParameterSpace ell → Phase → ℝ) (W : Phase → ℝ)
    (η : ParameterSpace ell) (hη : η ∈ doubledParameterBox a ell)
    (hf : ∀ z, 0 < g η z) (hW : ∀ z, 0 < W z) (hfi : Integrable (g η)) (hWi : Integrable W)
    (hf1 : ∫ z, g η z = 1) (hW1 : ∫ z, W z = 1)
    (hDiff : ∀ z, DifferentiableWithinAt ℝ (fun ξ => g ξ z) (doubledParameterBox a ell) η)
    (hscore : ∀ i z, |fisherScore g a η z i| ≤ B)
    (hgi : fisherEntryIntegrable g a)
    (hqi : fisherEntryIntegrable (fun ξ z => (1 - δ) * g ξ z + δ * W z) a) :
    ∀ i j, |fisherMatrix g a η i j-
       fisherMatrix (fun ξ z => (1 - δ) * g ξ z + δ * W z) a η i j| ≤ 2 * δ * B^2 := by
  intro i j
  let q := fun ξ z => (1 - δ) * g ξ z + δ * W z
  let w (z : Phase) := (1 - δ) * g η z / q η z
  have hq (z : Phase) : 0 < q η z := by
    unfold q
    by_cases hd : δ = 1
    · simp [hd, hW z]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hδ' hd)) (hf z))
        (mul_nonneg hδ (hW z).le)
  have huniq := varSup_doubled_uniqueDiff ha ell η hη
  have hScore (k : Fin ell) (z : Phase) :
      fisherScore q a η z k = w z * fisherScore g a η z k :=
    varSup_fixed_mixture_score g W δ a η z huniq (hf z) (hq z) _
      (hDiff z).hasFDerivWithinAt k
  have hInt : Integrable (fun z => fisherScore g a η z i * fisherScore g a η z j * (w z)^2 * q η z) := by
    refine (hqi η hη i j).congr (ae_of_all _ fun z => ?_)
    change fisherScore q a η z i * fisherScore q a η z j * q η z = _
    rw [hScore, hScore]
    ring
  have hbound := varSup_mixture_entry (g η) W (fun z => fisherScore g a η z i)
    (fun z => fisherScore g a η z j) δ (B^2) hδ hδ' (sq_nonneg _) hfi hWi hf1 hW1
    (ae_of_all _ fun z => ⟨(hf z).le, (hW z).le, hq z⟩)
    (ae_of_all _ fun z => by rw [abs_mul, sq]; exact mul_le_mul (hscore i z) (hscore j z) (abs_nonneg _) hB)
    (hgi η hη i j) hInt
  unfold fisherMatrix
  have he : (∫ z, fisherScore q a η z i * fisherScore q a η z j * q η z)=
    ∫ z, fisherScore g a η z i * fisherScore g a η z j * w z^2 * q η z := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only; rw [hScore, hScore]; ring
  change |(∫ z, fisherScore g a η z i * fisherScore g a η z j * g η z)-∫ z, fisherScore q a η z i * fisherScore q a η z j * q η z| ≤ _
  rw [he]
  exact hbound

end RieszChaos.ProofsB
