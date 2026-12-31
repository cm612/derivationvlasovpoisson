module

public import RieszChaos.ProofsB.Cut.AsmGateErrorNorm
public import RieszChaos.ProofsB.Cut.AsmTripleL1

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

set_option maxHeartbeats 700000 in
/-- The E4 and E5 inputs imply a first-norm bound for either exact gate
correction, with the required factor of the primitive time scale. -/
theorem cut_asm_gate_l1 (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) :
    let h := signH D.row N
    let m := signm D.row N
    let l := 20*m
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc l h)
    let K (i j : Fin N) (u : ℝ) (Z : Config N) :=
      |cut_raw D n N s i j u Z| *
        cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
    (B₄ B₅ : ℝ) → l ≤ h →
    (∀ i j : Fin N, i < j → Integrable (Function.uncurry (K i j)) (ν.prod μ)) →
    ((N:ℝ)*m)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in l..h, ∫ Z, K i j u Z ∂μ) ≤ B₄ →
    (∀ γ : ℝ → ℝ, Measurable γ → (∀ u, |γ u| ≤ 1) →
      Integrable (fun Z => (cut_triple D n N s γ (switchC D.χ D.row N) Z)^2) μ ∧
      configL1Norm (D.F N) s (cut_triple D n N s γ (switchC D.χ D.row N)) ≤ B₅) →
    ∀ β : ℝ → ℝ, Continuous β → (∀ u ∈ Ioc l h, |β u| ≤ 1) →
      configL1Norm (D.F N) s (cut_asm_gate_correction D n N s β) ≤
        m*(B₅+B₄/2) := by
  intro h m l μ ν K B₄ B₅ hlh hK h₄ h₅ β hβ hβ'
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  let γ := fun u => β u*cut_asm_eta_smooth D N u
  let γ' := (Ioc l h).indicator γ
  let Θ := switchC D.χ D.row N
  let P := cut_triple D n N s γ Θ
  let P' := cut_triple D n N s γ' Θ
  let E := cut_asm_gate_error D n N s γ
  have hm : 0 < m := swi_m_pos D.row hN
  have hγ : Continuous γ := hβ.mul
    (continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp (continuous_id.div_const _)))
  have hγ' (u : ℝ) (hu : u ∈ Ioc l h) : |γ u| ≤ 1 := by
    have hu₀ : 0 ≤ u := (mul_nonneg (show (0:ℝ) ≤ 20 by norm_num) hm.le).trans hu.1.le
    have hu₁ := div_nonneg hu₀ (mul_nonneg (show (0:ℝ) ≤ 20 by norm_num) hm.le)
    have hη := D.hχ.mem_Icc hu₁
    have hη' : |1-D.χ (u/(20*m))| ≤ 1 := abs_le.mpr ⟨by linarith [hη.2],by linarith [hη.1]⟩
    unfold γ cut_asm_eta_smooth
    rw [smoothExtend_eq_chi_of_nonneg D.hχ hu₁,abs_mul]
    exact (mul_le_mul_of_nonneg_right (hβ' u hu) (abs_nonneg _)).trans (by simpa using hη')
  have hγ'm : Measurable γ' := hγ.measurable.indicator measurableSet_Ioc
  have hγ'b (u : ℝ) : |γ' u| ≤ 1 := by
    by_cases hu : u ∈ Ioc l h
    · dsimp only [γ']; rw [indicator_of_mem hu]; exact hγ' u hu
    · dsimp only [γ']; rw [indicator_of_notMem hu,abs_zero]; norm_num
  have hPP : P = P' := by
    funext Z
    unfold P P' cut_triple
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hh : 20*signm D.row N ≤ signH D.row N := hlh
    simp_rw [intervalIntegral.integral_of_le hh]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    dsimp only [γ']; rw [indicator_of_mem hu]
  obtain ⟨hP₂,hP⟩ := h₅ γ' hγ'm hγ'b
  have hiP : Integrable (fun Z => |P Z|) μ := by
    rw [hPP]
    have hPma : AEStronglyMeasurable (fun Z => |P' Z|) μ := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.continuous_sqrt.comp_aestronglyMeasurable hP₂.aestronglyMeasurable
    refine ((integrable_const (1:ℝ)).add hP₂).mono' hPma (ae_of_all _ fun Z => ?_)
    simp only [Real.norm_eq_abs,abs_abs]
    change |P' Z| ≤ 1+P' Z^2
    nlinarith [sq_nonneg (|P' Z|-1),sq_abs (P' Z),sq_nonneg (P' Z)]
  obtain ⟨hiE,hE⟩ := cut_asm_gate_error_norm D hf n hN ha s hs γ hγ hlh hγ' hK
  have hE' : configL1Norm (D.F N) s E ≤ (m/2)*B₄ :=
    hE.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  have hEq (Z : Config N) : cut_asm_gate_correction D n N s β Z = m*P Z+E Z :=
    cut_asm_gate_linear D hf n hN ha hlh s Z β hβ
  unfold configL1Norm at hP hE' ⊢
  calc
    _ ≤ ∫ Z, m*|P Z|+|E Z| ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((hiP.const_mul m).add hiE.abs)
      exact ae_of_all _ fun Z => by
        change |cut_asm_gate_correction D n N s β Z| ≤ m*|P Z|+|E Z|
        rw [hEq]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul,abs_of_nonneg hm.le]
    _ = m*(∫ Z, |P Z| ∂μ)+(∫ Z, |E Z| ∂μ) := by
      calc
        _ = (∫ Z, m*|P Z| ∂μ)+(∫ Z, |E Z| ∂μ) := integral_add (hiP.const_mul m) hiE.abs
        _ = _ := by rw [integral_const_mul]
    _ ≤ m*B₅+(m/2)*B₄ := by
      rw [hPP]
      exact add_le_add (mul_le_mul_of_nonneg_left hP hm.le) hE'
    _ = _ := by ring

end RieszChaos.ProofsB
