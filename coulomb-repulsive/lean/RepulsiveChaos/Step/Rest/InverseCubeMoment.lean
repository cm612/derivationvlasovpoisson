module
public import RepulsiveChaos.Step.Rest.LargeComponents
public import RepulsiveChaos.Step.Rest.WeightedDwell
public import RepulsiveChaos.Step.Exterior.Count
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

noncomputable def inverseCubeKernel (d : ℝ) (z z' : Phase) : ℝ :=
  d^3/(max d ‖z.1-z'.1‖)^3

theorem inverseCubeKernel_measurable (d : ℝ) :
    Measurable (Function.uncurry (inverseCubeKernel d)) := by
  unfold Function.uncurry inverseCubeKernel
  fun_prop

theorem inverseCubeKernel_mem (d : ℝ) (hd : 0<d) (z z' : Phase) :
    0 ≤ inverseCubeKernel d z z' ∧ inverseCubeKernel d z z'≤1 := by
  unfold inverseCubeKernel
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hd.le (le_max_left _ _) 3)⟩

/-- Pointwise dyadic majorant for the bounded normalized inverse-cube kernel;
the radius bins use open balls with doubled upper radius. -/
theorem inverseCubeKernel_dyadic (d : ℝ) (hd : 0<d) (J : ℕ) (hJ : 1≤(2:ℝ)^J*d)
    (z z' : Phase) :
    inverseCubeKernel d z z'≤d^3+∑ m∈Finset.range J,
      ((2:ℝ)^m)⁻¹^3 * ballInd ((2:ℝ)^(m+2)*d) z z' := by
  let r := ‖z.1-z'.1‖
  let W := fun m : ℕ => ((2:ℝ)^m)⁻¹^3
  have hW (m : ℕ) : 0≤W m := by unfold W;positivity
  have hn (m : ℕ) : 0≤W m*ballInd ((2:ℝ)^(m+2)*d) z z' :=
    mul_nonneg (hW m) (ballInd_mem _ _ _).1
  by_cases hf : (2:ℝ)^J*d≤max d r
  · have h := hJ.trans hf
    have hh : inverseCubeKernel d z z'≤d^3 := by
      unfold inverseCubeKernel
      apply div_le_self (by positivity)
      exact one_le_pow₀ h
    exact hh.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hn m))
  · push_neg at hf
    have hratio : 1≤max d r/d := (one_le_div hd).mpr (le_max_left _ _)
    obtain ⟨m,hm1,hm2⟩ := exists_nat_pow_near hratio (by norm_num : (1:ℝ)<2)
    have h1 := (le_div_iff₀ hd).mp hm1
    have h2 := (div_lt_iff₀ hd).mp hm2
    have hmJ : m<J := by
      by_contra! hn
      exact (not_le_of_gt hf) ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hd.le).trans h1)
    have hnear : r<(2:ℝ)^(m+2)*d := by
      refine ((le_max_right _ _).trans_lt h2).trans_le ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hd.le
    have hterm : inverseCubeKernel d z z'≤W m := by
      unfold inverseCubeKernel W
      calc d^3/(max d ‖z.1-z'.1‖)^3 ≤ d^3/((2:ℝ)^m*d)^3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) h1 3)
      _ = _ := by field_simp
    have hind : ballInd ((2:ℝ)^(m+2)*d) z z'=1 := if_pos hnear
    have hsum := Finset.single_le_sum (f:=fun m => W m*ballInd ((2:ℝ)^(m+2)*d) z z')
      (fun m _ => hn m) (Finset.mem_range.mpr hmJ)
    rw [hind,mul_one] at hsum
    exact hterm.trans (hsum.trans (le_add_of_nonneg_left (by positivity)))

/-- Conditional expectation of the normalized kernel; constants independent
of the fixed marked phase, hence no bound on its absolute velocity. -/
theorem inverseCubeKernel_mean {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) (t : ℝ) (ht : t∈Icc 0 T)
    (d : ℝ) (hd : 0<d) (J : ℕ) (hJ : 1≤(2:ℝ)^J*d) (z : Phase) :
    (∫ z',inverseCubeKernel d z z' ∂phaseLaw f t)≤
      d^3+64*(J:ℝ)*rhoBound Cd cd*ballVol*d^3 := by
  haveI := phaseLaw_isProb hf (stop_padded hf ht)
  let W := fun m : ℕ => ((2:ℝ)^m)⁻¹^3
  let B := fun m : ℕ => (2:ℝ)^(m+2)*d
  have hU : Integrable (inverseCubeKernel d z) (phaseLaw f t) :=
    Integrable.of_bound ((inverseCubeKernel_measurable d).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun z' => by rw [Real.norm_of_nonneg (inverseCubeKernel_mem d hd z z').1]; exact (inverseCubeKernel_mem d hd z z').2)
  have hBi (m : ℕ) : Integrable (ballInd (B m) z) (phaseLaw f t) :=
    Integrable.of_bound ((ballInd_measurable (B m)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun z' => by rw [Real.norm_of_nonneg (ballInd_mem _ _ _).1];exact (ballInd_mem _ _ _).2)
  have hI : Integrable (fun z' => d^3+∑ m∈Finset.range J,W m*ballInd (B m) z z') (phaseLaw f t) :=
    (integrable_const _).add (integrable_finsetSum _ fun m _ => (hBi m).const_mul _)
  have hbound := integral_mono hU hI (inverseCubeKernel_dyadic d hd J hJ z)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun m _ => (hBi m).const_mul _),
    integral_const,integral_finsetSum _ (fun m _ => (hBi m).const_mul _)] at hbound
  simp only [probReal_univ,one_smul,integral_const_mul] at hbound
  refine hbound.trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ m∈Finset.range J,W m*(rhoBound Cd cd*((B m)^3*ballVol)) := by
      exact Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (ballInd_mass hf (stop_padded hf ht) (by unfold B;positivity) z) (by unfold W;positivity)
    _ = _ := by
      have hterm (m : ℕ) : W m*(rhoBound Cd cd*((B m)^3*ballVol)) = 64*rhoBound Cd cd*ballVol*d^3 := by
        unfold W B
        rw [pow_add]
        norm_num
        field_simp
        ring
      simp_rw [hterm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

end RepulsiveChaos.StepRest
