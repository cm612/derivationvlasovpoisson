module

public import RieszChaos.ProofsB.InfoGram.FixedMixtureScore
public import RieszChaos.ProofsB.InfoGram.MixtureEntry
public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable

/-! # Quantitative Fisher perturbation for the actual optional mixture -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 600000 in
/-- The original-N mixture price is O(m¹⁸/N) entry by entry. This
uses the actual closed-box score, not a proxy derivative or a
different reference population. -/
theorem infoGram_fixed_mixture_matrix_error {ell m N : ℕ} {a C : ℝ}
    (ha : 0 < a) (hN : 2 ≤ N) (hC : 0 ≤ C)
    (f : ParameterSpace ell→Phase→ℝ) (W : Phase→ℝ)
    (hD : paramLogDerivativeBound f a m C)
    (hP : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f η))
    (hW : IsPositiveProbabilityDensity W)
    (hIf : fisherEntryIntegrable f a) :
    let q (η : ParameterSpace ell) (z : Phase) := (1-(N:ℝ)⁻¹)*f η z+(N:ℝ)⁻¹*W z
    fisherEntryIntegrable q a →
    ∀ η∈doubledParameterBox a ell,∀ i j,
      |fisherMatrix q a η i j-fisherMatrix f a η i j| ≤ (2*C^2)*(m:ℝ)^18/N := by
  intro q hIq η hη i j
  let δ := (N:ℝ)⁻¹
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hδ : 0 ≤ δ := inv_nonneg.mpr hNp.le
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hδ'' : 0 < 1-δ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hu : UniqueDiffWithinAt ℝ (doubledParameterBox a ell) η := by
    have H : UniqueDiffOn ℝ (doubledParameterBox a ell) := by
      rw [doubled_box_eq_cube]
      exact cube_uniqueDiff 0 _ (by positivity)
    exact H η hη
  let w (z : Phase) := ((1-δ)*f η z)/q η z
  have hp (z : Phase) : 0 < f η z := (hP η hη).positive z
  have hq (z : Phase) : 0 < q η z :=
    add_pos_of_pos_of_nonneg (mul_pos hδ'' (hp z)) (mul_nonneg hδ (hW.positive z).le)
  have hS (z : Phase) (i : Fin ell) : fisherScore q a η z i=w z*fisherScore f a η z i := by
    have hlog := ((hD.1 z).differentiableOn (by norm_num) η hη).hasFDerivWithinAt
    have hExp := hlog.exp
    have he : EqOn (fun ξ=>Real.exp (Real.log (f ξ z))) (fun ξ=>f ξ z) (doubledParameterBox a ell) :=
      fun ξ hξ=>Real.exp_log ((hP ξ hξ).positive z)
    have hd := hExp.congr' (fun ξ hξ=>(he hξ).symm) hη
    exact infoGram_fixed_mixture_score f W δ a η z hu (hp z) (hq z) _ hd i
  have hrep (z : Phase) :
      fisherScore q a η z i*fisherScore q a η z j*q η z =
        fisherScore f a η z i*fisherScore f a η z j*w z^2*q η z := by
    rw [hS,hS]
    ring
  have hi : Integrable (fun z=>fisherScore f a η z i*fisherScore f a η z j*w z^2*q η z) :=
    (hIq η hη i j).congr (Filter.Eventually.of_forall hrep)
  have hb (z : Phase) (i : Fin ell) : |fisherScore f a η z i| ≤ C*(m:ℝ)^9 :=
    score_bound_on_box f a C m ha hD η hη i z
  have HB : ∀ᵐ z : Phase,|fisherScore f a η z i*fisherScore f a η z j| ≤ (C*(m:ℝ)^9)^2 :=
    Filter.Eventually.of_forall fun z=>by
      rw [abs_mul,pow_two]
      exact mul_le_mul (hb z i) (hb z j) (abs_nonneg _) (by positivity)
  have H := infoGram_mixture_entry (f η) W (fun z=>fisherScore f a η z i)
    (fun z=>fisherScore f a η z j) δ ((C*(m:ℝ)^9)^2) hδ hδ' (sq_nonneg _)
    (hP η hη).integrable hW.integrable (hP η hη).integral_eq_one hW.integral_eq_one
    (Filter.Eventually.of_forall fun z=>⟨(hp z).le,(hW.positive z).le,hq z⟩) HB
    (hIf η hη i j) hi
  change |(∫ z,fisherScore f a η z i*fisherScore f a η z j*f η z) -
      ∫ z,fisherScore f a η z i*fisherScore f a η z j*w z^2*q η z| ≤ _ at H
  unfold fisherMatrix
  simp_rw [hrep]
  rw [abs_sub_comm]
  exact H.trans_eq (by dsimp [δ]; rw [div_eq_mul_inv]; ring)

end RieszChaos.ProofsB
