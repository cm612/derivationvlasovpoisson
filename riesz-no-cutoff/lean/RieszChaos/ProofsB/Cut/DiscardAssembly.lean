module

public import RieszChaos.ProofsB.Cut.DiscardMean
public import RieszChaos.ProofsB.Cut.SourceScale
public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Finset

/-- The four one- and two-mark estimates required for the discard step.
The symbol, sampling law, and generating field may differ. -/
def cut_discard_inputs_at (D : CutTrial) : Prop := ∀ η : ℝ, 0 < η →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    let μ := vlasovMeasure (D.F N) s
    let J := fun x => ∫ w, cut_discard_outer D N s x w ∂μ
    let m := ∫ x, J x ∂μ
    let J₀ := fun x => J x - m
    let A := cut_discard_short D N s
    let B := cut_discard_slow D N s
    let K := C * (N : ℝ)^η
    let d := (D.row.d : ℝ)
    Measurable J₀ ∧ MemLp J₀ 2 μ ∧ (∫ z, J₀ z ∂μ = 0) ∧
    (∫ z, J₀ z ^ 2 ∂μ) ≤ (K * signRstar D.row N ^ (1+d))^2 ∧
    |m| ≤ K * signRstar D.row N ^ (2 : ℕ) ∧
    Measurable (Function.uncurry A) ∧ Integrable (Function.uncurry A) (μ.prod μ) ∧
    (∫ z : Phase × Phase, |A z.1 z.2| ∂(μ.prod μ)) ≤ K * signA D.row N ^ (1+d) ∧
    Measurable (Function.uncurry B) ∧ Integrable (Function.uncurry B) (μ.prod μ) ∧
    (∫ z : Phase × Phase, |B z.1 z.2| ∂(μ.prod μ)) ≤
      K * signRstar D.row N ^ (1+d) * signW D.row N ^ 4

def cut_discard_inputs : Prop := ∀ D : CutTrial, cut_discard_inputs_at D

def cut_discard_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => S11.transcostHscale D.row N * (N : ℝ)^(-(8 : ℝ)/1000))
    fun _ N s B =>
      let X := fun Z : Config N =>
        pairKernelAverage (cut_small D N s) Z - pairKernelAverage (cut_Q D N s) Z
      Integrable X (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s X ≤ B

theorem cut_discard_budget_eq (row : ScalesRow) (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    cut_budget row N = S11.transcostHscale row N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rcases hr with rfl | rfl
  · norm_num [cut_budget, cut_budget_exponent, S11.transcostHscale, scalesRowSubcritical]
  · simp only [cut_budget, cut_budget_exponent, S11.transcostHscale, signH,
      lengthScale, scalesRowCoulomb_d_eq_zero, Rat.cast_zero, ite_true]
    rw [← Real.rpow_mul hn.le]
    congr 1
    norm_num [scalesRowCoulomb, coulombOmega]

/-- Assemble the discard estimate from the split, the first moments of the
short and slow terms, and the variance of the fluctuating projection. -/
theorem cut_discard_at_of_inputs (D : CutTrial) (hinput : cut_discard_inputs_at D) :
    cut_discard_at D := by
  apply Filter.Eventually.of_forall
  intro n η hη
  obtain ⟨C,hC,H⟩ := hinput η hη
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs X
  let μ := vlasovMeasure (D.F N) s
  let ν := Measure.pi fun _ : Fin N => μ
  let A := cut_discard_short D N s
  let B := cut_discard_slow D N s
  let J := fun x => ∫ w, cut_discard_outer D N s x w ∂μ
  let m := ∫ x, J x ∂μ
  let J₀ := fun x => J x - m
  let K := C * (N : ℝ) ^ η
  let d := (D.row.d : ℝ)
  let R := signRstar D.row N
  let E := (N : ℝ) ^ (cut_budget_exponent D.row - 1 / 125)
  let P := fun Z : Config N => ∑ i, J₀ (Z i)
  let M := pairKernelAverage (N := N) (fun _ _ => m)
  let cf := (N : ℝ)⁻¹ * ((N : ℝ) - 1)
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  obtain ⟨hj,hj2,hj0,hjv,hm,ha,hai,hab,hb,hbi,hbb⟩ := H s hs
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hK : 0 ≤ K := by positivity
  have hR := signRstar_pos D.row hN
  have hcf : 0 ≤ cf := mul_nonneg (inv_nonneg.mpr hNp.le) (sub_nonneg.mpr hN1)
  have hcf1 : cf ≤ 1 := by
    dsimp [cf]
    rw [← div_eq_inv_mul, div_le_one hNp]
    linarith
  have hXA := cut_discard_pair_first hN ha hai
  have hXB := cut_discard_pair_first hN hb hbi
  have hXP := cut_discard_projection_L1 (N := N) hj hj2 hj0
    (show 0 ≤ K * R^(1+d) from mul_nonneg hK (Real.rpow_nonneg hR.le _)) hjv
  have hXM := cut_discard_pair_first (N := N) (μ := μ) (P := fun _ _ => m) hN measurable_const (integrable_const m)
  have heq : X = fun Z => pairKernelAverage A Z + pairKernelAverage B Z - cf * P Z - M Z := by
    funext Z
    exact cut_discard_observable D N s Z
  have hiP : Integrable (fun Z => cf * P Z) ν := hXP.1.const_mul cf
  have hX : Integrable X ν := by
    rw [heq]
    exact (((hXA.1.add hXB.1).sub hiP).sub hXM.1)
  have hpa : (∫ Z, |pairKernelAverage A Z| ∂ν) ≤ K * E := calc
    _ ≤ (N : ℝ) * (K * signA D.row N ^ (1+d)) :=
      hXA.2.trans (mul_le_mul_of_nonneg_left hab hNp.le)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cut_discard_powers D.row D.hrow hN).2.2 hK
  have hpb : (∫ Z, |pairKernelAverage B Z| ∂ν) ≤ K * E := calc
    _ ≤ (N : ℝ) * (K * R^(1+d) * signW D.row N ^ 4) :=
      hXB.2.trans (mul_le_mul_of_nonneg_left hbb hNp.le)
    _ = K * ((N : ℝ) * R^(1+d) * signW D.row N ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cut_discard_powers D.row D.hrow hN).2.1 hK
  have hpp : (∫ Z, |cf * P Z| ∂ν) ≤ K * E := by
    simp_rw [abs_mul, abs_of_nonneg hcf, integral_const_mul]
    calc
      _ ≤ cf * (Real.sqrt (N : ℝ) * (K * R^(1+d))) :=
        mul_le_mul_of_nonneg_left hXP.2 hcf
      _ ≤ Real.sqrt (N : ℝ) * (K * R^(1+d)) := mul_le_of_le_one_left
        (by positivity) hcf1
      _ = K * (Real.sqrt (N : ℝ) * R^(1+d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cut_discard_powers D.row D.hrow hN).1 hK
  have hpm : (∫ Z, |M Z| ∂ν) ≤ K * E := calc
    _ ≤ (N : ℝ) * |m| := by simpa using hXM.2
    _ ≤ (N : ℝ) * (K * R ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hm hNp.le
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cut_discard_constant_power D.row D.hrow hN) hK
  have hn : (∫ Z, |X Z| ∂ν) ≤ 4 * K * E := by
    calc
      _ ≤ ∫ Z, |pairKernelAverage A Z| + |pairKernelAverage B Z| + |cf * P Z| + |M Z| ∂ν := by
        apply integral_mono hX.abs (((hXA.1.abs.add hXB.1.abs).add hiP.abs).add hXM.1.abs)
        intro Z
        rw [heq]
        change |pairKernelAverage A Z + pairKernelAverage B Z - cf * P Z - M Z| ≤
          |pairKernelAverage A Z| + |pairKernelAverage B Z| + |cf * P Z| + |M Z|
        calc
          _ ≤ |pairKernelAverage A Z + pairKernelAverage B Z - cf * P Z| + |M Z| := abs_sub _ _
          _ ≤ |pairKernelAverage A Z + pairKernelAverage B Z| + |cf * P Z| + |M Z| :=
            add_le_add (abs_sub _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by
        have hadd (f g : Config N → ℝ) (hf : Integrable f ν) (hg : Integrable g ν) :
            (∫ z, f z + g z ∂ν) = (∫ z, f z ∂ν) + ∫ z, g z ∂ν :=
          integral_add hf hg
        rw [hadd (fun Z => |pairKernelAverage A Z| + |pairKernelAverage B Z| + |cf * P Z|)
            (fun Z => |M Z|) ((hXA.1.abs.add hXB.1.abs).add hiP.abs) hXM.1.abs,
          hadd (fun Z => |pairKernelAverage A Z| + |pairKernelAverage B Z|)
            (fun Z => |cf * P Z|) (hXA.1.abs.add hXB.1.abs) hiP.abs,
          hadd (fun Z => |pairKernelAverage A Z|) (fun Z => |pairKernelAverage B Z|)
            hXA.1.abs hXB.1.abs]
        linarith only [hpa, hpb, hpp, hpm]
  have hν : productLaw (D.F N) s N = ν := productLaw_eq_pi _ _ _
  refine ⟨hν ▸ hX, ?_⟩
  unfold configL1Norm
  rw [hν]
  refine hn.trans_eq ?_
  dsimp [K,E]
  rw [Real.rpow_sub hNp, ← cut_discard_budget_eq D.row D.hrow hN]
  unfold cut_budget
  rw [show -(8 : ℝ) / 1000 = -(1 / 125) by norm_num, Real.rpow_neg hNp.le]
  ring


theorem cut_discard_of_inputs (hinput : cut_discard_inputs) : cut_E8b :=
  fun D => cut_discard_at_of_inputs D (hinput D)

end RieszChaos.ProofsB
