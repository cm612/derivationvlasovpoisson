module

public import RieszChaos.ProofsB.Cut.NineProjection
public import RieszChaos.ProofsB.VarSup.ProcessOuterAbs
public import RieszChaos.ProofsB.IndEbA

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 680000 in
/-- The outer force estimate using a true-score integration-by-parts
transfer and uniform primitive and force rows under the sampling law. -/
theorem cut_outer_mix_force_of_rows {f : ℝ → Phase → ℝ} {s K : ℝ}
    (L : cut_nine_slice f s K) {N : ℕ} (hN : 2 ≤ N)
    (p : Phase → Phase → ℝ) (U : Phase → Phase → Pos)
    (hp : ∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j))
    (hU : ∀ x : Pos, ∀ k : Phase, Differentiable ℝ (fun v : Pos => U (x,v) k))
    (hpm : Measurable (Function.uncurry p)) (hUm : Measurable (Function.uncurry U))
    (hDpm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p (q.1.1,v) q.2) q.1.2))
    (hDUm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => U (q.1.1,v) q.2) q.1.2))
    {P₀ M P R G B : ℝ} (hP₀ : 0 ≤ P₀) (hM : 0 ≤ M) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hpb : ∀ i j, |p i j| ≤ P₀) (hUb : ∀ i k, ‖U i k‖ ≤ M)
    (hDpb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖ ≤ P₀)
    (hDUb : ∀ i k : Phase, ‖fderiv ℝ (fun v : Pos => U (i.1,v) k) i.2‖ ≤ M)
    (hprow : ∀ i, ∫ j, p i j^2 ∂vlasovMeasure f s ≤ P^2)
    (hWrow : ∀ k, ∫ i, |midVelocityTransfer f s (fun z => U z k) i| ∂vlasovMeasure f s ≤ R)
    (hG₂ : ∀ i : Phase, (∫⁻ j : Phase,
      ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖^2)
      ∂vlasovMeasure f s) ≤ ENNReal.ofReal (G^2))
    (hB₂ : ∀ i : Phase, (∫⁻ k : Phase, ENNReal.ofReal (‖U i k‖^2)
      ∂vlasovMeasure f s) ≤ ENNReal.ofReal (B^2))
    (hj : ∀ i k : Phase, ∫ j, fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2 (U i k)
      ∂vlasovMeasure f s = 0)
    (hk : ∀ i j : Phase, ∫ k, fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2 (U i k)
      ∂vlasovMeasure f s = 0) :
    let X (Z : Config N) := ((N:ℝ)⁻¹)^2*∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then fderiv ℝ (fun v : Pos => p ((Z i).1,v) (Z j))
        (Z i).2 (U (Z i) (Z k)) else 0
    Integrable X (productLaw f s N) ∧
      (∫ Z, |X Z| ∂productLaw f s N) ≤ 2*R*P+3*(N:ℝ)^(-(1/2:ℝ))*G*B := by
  intro X
  let μ := vlasovMeasure f s
  let : IsProbabilityMeasure μ := L.prob
  let d (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
  let m (i j k : Phase) := d i j (U i k)
  have hpj : Measurable (fun q : Phase × Phase × Phase => (q.1,q.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hpk : Measurable (fun q : Phase × Phase × Phase => (q.1,q.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hA : Continuous (fun q : (Pos →L[ℝ] ℝ) × Pos => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun q : Phase × Phase × Phase => m q.1 q.2.1 q.2.2) :=
    hA.measurable.comp ((hDpm.comp hpj).prodMk (hUm.comp hpk))
  have hmb (i j k : Phase) : |m i j k| ≤ P₀*M := by
    rw [← Real.norm_eq_abs]
    exact ((d i j).le_opNorm (U i k)).trans
      (mul_le_mul (hDpb i j) (hUb i k) (norm_nonneg _) hP₀)
  have hP₂ := cut_nine_vector_i_projection_of_rows L p U hp hU hpm hUm hDpm hDUm
    hP₀ hM hP hR hpb hUb hDpb hDUb hprow hWrow
  let ν := Measure.pi fun _ : Fin 3 => μ
  let Q (q : Fin 3 → Phase) := m (q 0) (q 1) (q 2)^2
  have hpoint (i j k : Phase) : ENNReal.ofReal (m i j k^2) ≤
      ENNReal.ofReal (‖d i j‖^2)*ENNReal.ofReal (‖U i k‖^2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (m i j k),← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((d i j).le_opNorm (U i k)) 2
  have hL : (∫⁻ q, ENNReal.ofReal (Q q) ∂ν) ≤ ENNReal.ofReal ((G*B)^2) := by
    rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg G)]
    refine (lintegral_mono (fun q : Fin 3 → Phase => hpoint (q 0) (q 1) (q 2))).trans ?_
    exact indeb_fin3_prod_bound μ (fun i j => ENNReal.ofReal (‖d i j‖^2))
      (fun i k => ENNReal.ofReal (‖U i k‖^2))
      (hDpm.norm.pow_const 2).ennreal_ofReal (hUm.norm.pow_const 2).ennreal_ofReal _ _ hG₂ hB₂
  have hQ : (∫ q, Q q ∂ν) ≤ (G*B)^2 := by
    by_cases hi : Integrable Q ν
    · exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (G*B))).1
        ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)).trans_le hL)
    · rw [integral_undef hi]
      exact sq_nonneg _
  have hFinal := varSup_outer_abs hN μ m (P₀*M) hm hmb hj hk
    (mul_nonneg hR hP) (mul_nonneg hG hB) hP₂ hQ
  exact ⟨hFinal.1,hFinal.2.trans_eq (by ring)⟩

end RieszChaos.ProofsB
