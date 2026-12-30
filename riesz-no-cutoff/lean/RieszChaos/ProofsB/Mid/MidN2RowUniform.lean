module

public import RieszChaos.ProofsB.Mid.MidN2Adapter
public import RieszChaos.ProofsB.N2.N2RowBounds

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- The first absolute shell moment is geometrically summable even at
d=0 (the logarithm belongs to other moments). This removes the shell
count from the instantaneous centering bound. -/
theorem mid_shell_cube_sum_uniform {B d : ℝ} (hB : 0<B) (hd : 0≤d) (J : ℕ) :
    ∑ j∈Finset.range J, shellM B d j*(shellA B j)^3≤16*B^(1+d) := by
  have hterm (j : ℕ) : shellM B d j*(shellA B j)^3≤8*B^(1+d)*(1/2:ℝ)^j := by
    rw [shellM_mul_cube_eq hB j]
    have hpow : ((1/2:ℝ)^j)^(1+d)≤(1/2:ℝ)^j := by
      have hj0 : 0<(1/2:ℝ)^j := by positivity
      have hj1 : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have H := Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (show (1:ℝ)≤1+d by linarith)
      rwa [Real.rpow_one] at H
    unfold shellA
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num : (0:ℝ)≤2) hB.le]
    have he : (2:ℝ)^(2-d)*((2:ℝ)^(1+d)*B^(1+d))=8*B^(1+d) := by
      rw [←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2),show 2-d+(1+d)=(3:ℝ) by ring]
      norm_num
    rw [←mul_assoc,he]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  calc
    _ ≤ ∑ j∈Finset.range J,8*B^(1+d)*(1/2:ℝ)^j := Finset.sum_le_sum fun j _=>hterm j
    _ = 8*B^(1+d)*(∑ j∈Finset.range J,(1/2:ℝ)^j) := by rw [Finset.mul_sum]
    _ ≤ 8*B^(1+d)*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum
        (Finset.range J) (fun j _=>by positivity)
      rwa [tsum_geometric_two] at H
    _ = _ := by ring

/-- Actual raw absolute first row of N2, with a uniform constant
independent of inner cutoff c. This is the instantaneous N3 input. -/
theorem mid_N2_raw_row_uniform {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hdα : α≤2-d) (hd : 0≤d) (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤ C ∧ ∀ s∈profileTimeInterval T,∀ r∈profileTimeInterval T,
      ∀ B c ν : ℝ,0<c→c≤B→2*B≤1→0<ν→∀ z : Phase,
      ∫ w,‖N2.rawKernel α χ B c ν Φ r s z w‖ ∂(vlasovMeasure f s)≤ C*B^(1+d) := by
  obtain ⟨C,hC,H⟩ := N2.measure_laterBall_le h hframe
  refine ⟨16*C,by positivity,?_⟩
  intro s hs r hr B c ν hc hB h2B hν z
  have hB0 : 0<B := hc.trans_le hB
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := h.isProbabilityMeasure_vlasovMeasure hframe hs
  let μ := vlasovMeasure f s
  let E (j : ℕ) : Set Phase := {w|‖N2.relPos Φ r s z w‖≤ shellA B j}
  have hEm (j : ℕ) : MeasurableSet (E j) := N2.measurableSet_relPos_row hframe hr hs z (shellA B j)
  have hμ (j : ℕ) : μ.real (E j)≤ C*(shellA B j)^3 := by
    have H' := H s hs r hr (shellA B j) (shellA_pos hB0 j) z
    have he : E j={w : Phase|‖position (Φ r s w)-position (Φ r s z)‖≤ shellA B j} := by
      ext w
      simp only [E,N2.relPos,mem_setOf_eq,norm_sub_rev]
    rw [he]
    exact H'
  have hraw := N2.integrable_rawKernel_row hframe hr hs hχ hB0 hc hν hB (by linarith : 0<α) z
  let F (j : ℕ) (w : Phase) := shellM B d j*(E j).indicator (fun _=>(1:ℝ)) w
  have hFi (j : ℕ) : Integrable (F j) μ := by
    have hm : Measurable (F j) := measurable_const.mul (measurable_const.indicator (hEm j))
    refine Integrable.of_bound hm.aestronglyMeasurable (shellM B d j) (ae_of_all _ fun x=>?_)
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shellM_nonneg hB0 d j)]
    by_cases hE : x∈E j
    · simp [hE]
    · simp [hE,shellM_nonneg hB0 d j]
  have hmajor (w : Phase) : ‖N2.rawKernel α χ B c ν Φ r s z w‖≤∑ j∈Finset.range (shellJ B c),F j w := by
    refine (N2.norm_rawKernel_le_shellSum hχ hB0 hc hν hB hdα (by linarith : 0<α) h2B Φ r s z w).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j hj
    unfold F
    rw [indicator_relPos_pair_left Φ r s z (shellA B j) w]
  have hterm (j : ℕ) : (∫ w,F j w ∂μ)≤ C*(shellM B d j*(shellA B j)^3) := by
    have he : (fun w : Phase=>(E j).indicator (fun _=>(1:ℝ)) w)=(E j).indicator (1:Phase→ℝ) := by
      funext w; rfl
    unfold F
    rw [integral_const_mul,he,integral_indicator_one (hEm j)]
    exact (mul_le_mul_of_nonneg_left (hμ j) (shellM_nonneg hB0 d j)).trans_eq (by ring)
  calc
    _ ≤ ∫ w,∑ j∈Finset.range (shellJ B c),F j w ∂μ :=
      integral_mono hraw.norm (integrable_finsetSum _ (fun j _=>hFi j)) hmajor
    _ = ∑ j∈Finset.range (shellJ B c),∫ w,F j w ∂μ := integral_finsetSum _ (fun j _=>hFi j)
    _ ≤ ∑ j∈Finset.range (shellJ B c),C*(shellM B d j*(shellA B j)^3) := sum_le_sum (fun j _=>hterm j)
    _ = C*(∑ j∈Finset.range (shellJ B c),shellM B d j*(shellA B j)^3) := by rw [mul_sum]
    _ ≤ C*(16*B^(1+d)) := mul_le_mul_of_nonneg_left (mid_shell_cube_sum_uniform hB0 hd _) hC
    _ = _ := by ring

end RieszChaos.ProofsB
