module

public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import RieszChaos.ProofsB.VarSup.RapidMoment

/-! # Reference-law variation on a closed time interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

variable {T : ℝ} {f : ℝ → Phase → ℝ} {E : ℝ → Phase → Pos}

theorem varSup_reference_deriv
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (Icc 0 T ×ˢ univ))
    (he : ∀ t ∈ Icc 0 T, ∀ z, fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      (Icc 0 T ×ˢ univ) (t,z) (1,(velocity z,E t z)) = 0) (z : Phase)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (velocity z,E t z))) (Icc 0 T) t := by
  let L := fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (Icc 0 T ×ˢ univ) (t,z)
  have hl : HasFDerivWithinAt (fun p : ℝ × Phase => f p.1 p.2) L
      (Icc 0 T ×ˢ univ) (t,z) :=
    (hf.differentiableOn one_ne_zero (t,z) ⟨ht,mem_univ _⟩).hasFDerivWithinAt
  let G := (0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)
  have hg : HasFDerivAt (fun w : Phase => (t,w)) G z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hc := hl.comp z hg.hasFDerivWithinAt
    (show MapsTo (fun w : Phase => (t,w)) univ (Icc 0 T ×ˢ univ) from
      fun w _ => ⟨ht,mem_univ _⟩)
  have eq : fderiv ℝ (f t) z = L.comp G := by
    have h := hc.fderivWithin uniqueDiffWithinAt_univ
    rw [fderivWithin_univ] at h
    exact h
  have hd : HasDerivWithinAt (fun r : ℝ => (r,z)) (1,0) (Icc 0 T) t :=
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)).hasDerivWithinAt
  have hx : L (1,0) = -(fderiv ℝ (f t) z (velocity z,E t z)) := by
    rw [eq, eq_neg_iff_add_eq_zero]
    change L (1,0) + L (0,(velocity z,E t z)) = 0
    rw [← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using he t ht z
  rw [← hx]
  have hmap : MapsTo (fun r => (r,z)) (Icc 0 T) (Icc 0 T ×ˢ univ) :=
    fun _ hu => ⟨hu,mem_univ _⟩
  exact hl.comp_hasDerivWithinAt t hd hmap

theorem varSup_reference_dist
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (Icc 0 T ×ˢ univ))
    (he : ∀ t ∈ Icc 0 T, ∀ z, fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      (Icc 0 T ×ˢ univ) (t,z) (1,(velocity z,E t z)) = 0)
    (hi : ∀ t ∈ Icc 0 T, Integrable (f t))
    {B C : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ∀ z, ‖E t z‖ ≤ B)
    (hd : ∀ t ∈ Icc 0 T, ∀ z, japaneseBracket z ^ 10 * ‖iteratedFDeriv ℝ 1 (f t) z‖ ≤ C)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    (∫ z, |f t z - f s z|) ≤
      (C*(1+B)*(∫ z : Phase, (japaneseBracket z ^ 8)⁻¹)) * |t-s| := by
  let w (z : Phase) := (japaneseBracket z ^ 8)⁻¹
  have h (z : Phase) (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖-(fderiv ℝ (f r) z (velocity z,E r z))‖ ≤ C*(1+B)*w z := by
    have hd' := hd r hr z
    rw [norm_iteratedFDeriv_one] at hd'
    have hsq : 1 ≤ japaneseBracket z ^ 2 := one_le_pow₀ (one_le_japaneseBracket z)
    have hv : ‖velocity z‖ ≤ japaneseBracket z ^ 2 := by
      rw [japaneseBracket_sq, phaseNormSq_def]
      unfold velocity
      nlinarith [sq_nonneg (‖z.2‖ - 1), sq_nonneg ‖z.1‖]
    have hm : ‖(velocity z,E r z)‖ ≤ japaneseBracket z ^ 2 * (1+B) := by
      rw [Prod.norm_def]
      exact max_le (hv.trans (le_mul_of_one_le_right (by positivity) (by linarith)))
        ((hb r hr z).trans (by nlinarith))
    unfold w
    rw [norm_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) 8)).mpr
    calc
      _ ≤ (‖fderiv ℝ (f r) z‖ * (japaneseBracket z ^ 2 * (1+B))) * japaneseBracket z ^ 8 :=
        mul_le_mul_of_nonneg_right (((fderiv ℝ (f r) z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hm (norm_nonneg _))) (by positivity)
      _ = (japaneseBracket z ^ 10 * ‖fderiv ℝ (f r) z‖) * (1+B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd' (by positivity)
  have hp (z : Phase) : |f t z - f s z| ≤ C*(1+B)*w z * |t-s| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (varSup_reference_deriv hf he z) (h z) hs ht
  refine (integral_mono ((hi t ht).sub (hi s hs)).abs
    ((varSup_bracket_integrable.const_mul (C*(1+B))).mul_const |t-s|) hp).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]

end RieszChaos.ProofsB
