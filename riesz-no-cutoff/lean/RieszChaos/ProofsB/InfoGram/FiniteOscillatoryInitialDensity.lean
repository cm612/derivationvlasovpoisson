module

public import RieszChaos.ProofsB.InfoData.PerturbInitial

/-! # The initial density envelope does not lose any frequency -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem fixed_finite_oscillatory_initial_density (M : ℕ) (C : ℕ→ℝ) :
    ∃ c F : ℝ,0<c ∧ 0<F ∧
      ∀ {m ell : ℕ} {a L : ℝ} {B : Phase→ℝ} {h : Fin ell→Phase→ℝ},
      W1PerturbInput M m ell a C B h → ∀ η∈doubledParameterBox a ell,∀ z,
        c*Real.exp (-japaneseBracket z)≤w1PerturbDatum L B h η z ∧
        w1PerturbDatum L B h η z≤F*Real.exp (-japaneseBracket z) := by
  let k (z : Phase) := Real.exp (-japaneseBracket z)
  let Z := ∫ z,k z
  let lo := Real.exp (-(1+3*C 0))
  let hi := Real.exp (1+3*C 0)
  have hl : 0<lo := Real.exp_pos _
  have hh : 0<hi := Real.exp_pos _
  have hk : Integrable k := w1_perturb_exp_integrable
  have hZ : 0<Z := integral_exp_pos hk
  refine ⟨lo/(hi*Z),hi/(lo*Z),by positivity,by positivity,?_⟩
  intro m ell a L B h H η hη z
  let W := w1PerturbWeight L B h η
  let WZ := ∫ z,W z
  have HB (z : Phase) : lo*k z≤W z ∧ W z≤hi*k z := w1_perturb_weight_bounds H η hη L z
  have hWc : Continuous W := by
    unfold W w1PerturbWeight
    have hvel : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
    exact Real.continuous_exp.comp
      (((continuous_neg.comp japaneseBracket_continuous).add
        (Real.continuous_sin.comp (continuous_const.mul hvel))).add H.background_reg.continuous |>.add
          (continuous_finsetSum _ (fun i _=>continuous_const.mul (H.bump_reg i).continuous)))
  have hWi : Integrable W := (hk.const_mul hi).mono' hWc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q=>by
      rw [Real.norm_of_nonneg (show 0≤W q from (Real.exp_pos _).le)]
      exact (HB q).2)
  have hloZ : lo*Z≤WZ := by rw [←integral_const_mul]; exact integral_mono (hk.const_mul _) hWi (fun q=>(HB q).1)
  have hhiZ : WZ≤hi*Z := by rw [←integral_const_mul]; exact integral_mono hWi (hk.const_mul _) (fun q=>(HB q).2)
  have hWZ : 0<WZ := (mul_pos hl hZ).trans_le hloZ
  change lo/(hi*Z)*k z ≤ W z/WZ ∧ W z/WZ ≤ hi/(lo*Z)*k z
  constructor
  · apply (le_div_iff₀ hWZ).mpr
    calc
      _ ≤ lo/(hi*Z)*k z*(hi*Z) := mul_le_mul_of_nonneg_left hhiZ (by positivity [Real.exp_pos (-japaneseBracket z)])
      _ = lo*k z := by field_simp
      _ ≤ _ := (HB z).1
  · apply (div_le_iff₀ hWZ).mpr
    calc
      _ ≤ hi*k z := (HB z).2
      _ = hi/(lo*Z)*k z*(lo*Z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hloZ (by positivity [Real.exp_pos (-japaneseBracket z)])

end RieszChaos.ProofsB
