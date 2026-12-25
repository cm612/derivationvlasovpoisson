module

public import RieszChaos.ProofsB.Mid.MidZChordIdentity
public import RieszChaos.ProofsB.Mid.MidChordBound
public import RieszChaos.ProofsB.Mid.MidTripleNormScale

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Integrate the actual Z chord over λ. The second moment estimate
for the true shifted derivative triple sum transfers to the correction
with exactly the same bound. Crude finite cutoffs only justify
measurability and integrability. -/
theorem mid_Z_chord_moment {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (p : Phase→Phase→ℝ) (A : Phase→Phase→Pos)
    (hp : ∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>p (x,v) j))
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2))
    (hAm : Measurable (Function.uncurry A))
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R)
    (hgb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤B)
    (hAb : ∀ i k,‖A i k‖≤B)
    (hrow : ∀ lam∈Icc (0:ℝ) 1,
      (∫ X : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
       fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(lam/(N:ℝ))•A (X i) (X k)) (A (X i) (X k))))^2
       ∂(Measure.pi fun _ : Fin N=>μ))≤R^2) :
    (∫ X : Config N,((N:ℝ)⁻¹*midTripleSum (fun i j k=>
        p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)))^2
        ∂(Measure.pi fun _ : Fin N=>μ))≤R^2 := by
  let ρ := Measure.pi fun _ : Fin N=>μ
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let W (l : ℝ) (X : Config N) (i j k : Fin N) :=
    fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(clamp01 1 l/(N:ℝ))•A (X i) (X k)) (A (X i) (X k))
  let F (l : ℝ) (X : Config N) := ((N:ℝ)^2)⁻¹*midTripleSum (W l X)
  have hXm (i : Fin N) : Measurable (fun q : ℝ×Config N=>q.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hAm' (i k : Fin N) : Measurable (fun q : ℝ×Config N=>A (q.2 i) (q.2 k)) := hAm.comp ((hXm i).prodMk (hXm k))
  have hWm (i j k : Fin N) : Measurable (fun q : ℝ×Config N=>W q.1 q.2 i j k) := by
    have hl : Measurable (fun q : ℝ×Config N=>clamp01 1 q.1/(N:ℝ)) :=
      ((continuous_clamp01 1).measurable.comp measurable_fst).div_const _
    have hshift : Measurable (fun q : ℝ×Config N=>((q.2 i).1,(q.2 i).2+(clamp01 1 q.1/(N:ℝ))•A (q.2 i) (q.2 k))) :=
      (hXm i).fst.prodMk ((hXm i).snd.add (hl.smul (hAm' i k)))
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp ((hgm.comp (hshift.prodMk (hXm j))).prodMk (hAm' i k))
  have hFm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F midTripleSum
    exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by
      split_ifs
      · exact hWm i j k
      · exact measurable_const))))
  have hWb (l : ℝ) (X : Config N) (i j k : Fin N) : |W l X i j k|≤B*B := by
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(clamp01 1 l/(N:ℝ))•A (X i) (X k))).le_opNorm (A (X i) (X k))).trans
      (mul_le_mul (hgb ((X i).1,(X i).2+(clamp01 1 l/(N:ℝ))•A (X i) (X k)) (X j)) (hAb _ _) (norm_nonneg _) hB)
  have hFb (l : ℝ) (X : Config N) : |F l X|≤((N:ℝ)^2)⁻¹*((N:ℝ)^3*(B*B)) := by
    unfold F midTripleSum
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((N:ℝ)^2)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have H (i : Fin N) : |∑ j : Fin N,∑ k : Fin N,if i≠j ∧ i≠k ∧ j≠k then W l X i j k else 0|≤(N:ℝ)^2*(B*B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have H' (j : Fin N) : |∑ k : Fin N,if i≠j ∧ i≠k ∧ j≠k then W l X i j k else 0|≤(N:ℝ)*(B*B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (show (∑ k : Fin N,|if i≠j ∧ i≠k ∧ j≠k then W l X i j k else 0|)≤∑ _ : Fin N,B*B from Finset.sum_le_sum (fun k _=>?_)).trans_eq ?_
        · split_ifs
          · exact hWb l X i j k
          · simp; positivity
        · simp [nsmul_eq_mul]
      refine (Finset.sum_le_sum (fun j _=>H' j)).trans_eq ?_
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    refine (Finset.sum_le_sum (fun i _=>H i)).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hFR (l : ℝ) : (∫ X,F l X^2 ∂ρ)≤R^2 := hrow (clamp01 1 l) (clamp01_mem zero_le_one l)
  have H := mid_unit_chord_row (ν:=ρ) F hFm (by positivity : 0≤((N:ℝ)^2)⁻¹*((N:ℝ)^3*(B*B))) hR hFb hFR
  have hEq (X : Config N) : (∫ l in (0:ℝ)..1,F l X)=
      (N:ℝ)⁻¹*midTripleSum (fun i j k=>p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)) := by
    rw [mid_Z_chord_identity hN p A hp X]
    apply intervalIntegral.integral_congr
    intro l hl
    rw [Set.uIcc_of_le zero_le_one] at hl
    have he : clamp01 1 l=l := by unfold clamp01; rw [min_eq_left hl.2,max_eq_right hl.1]
    unfold F W
    simp only [he]
  simp_rw [hEq] at H
  exact H

end RieszChaos.ProofsB
