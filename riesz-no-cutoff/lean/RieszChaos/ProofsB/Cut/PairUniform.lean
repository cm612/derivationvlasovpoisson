module

public import RieszChaos.ProofsB.Cut.PairDisjoint
public import RieszChaos.ProofsB.Cut.PairNorm

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped ENNReal

/-- Two distinct predictions sharing one vertex. -/
def cut_pair_tree : Prop := ∀ D : CutTrial,
  cut_uniform D (fun N => (signH D.row N * signRstar D.row N ^ (1 + (D.row.d:ℝ)))^2)
    fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
      ∀ i j k l : Fin N, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
      let p := cut_pair_term D n N s w
      (∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N) ≤ B

set_option maxHeartbeats 580000 in
theorem cut_pair_uniform (H : cut_signed_rows) (H1 : cut_E1) (Ht : cut_pair_tree) (D : CutTrial) :
    cut_uniform D (cut_pair_scale D.row) fun n N s B =>
    ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
    eLpNorm (fun Z => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      cut_pair_term D n N s w i j Z) 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal B := by
  unfold cut_uniform
  filter_upwards [H1 D,Ht D,cut_pair_disjoint_time H H1 D] with n he ht hd
  intro η hη
  have hη' : 0 < 2 * η := by positivity
  obtain ⟨A,hA,HA⟩ := he _ hη'
  obtain ⟨B,hB,HB⟩ := ht _ hη'
  obtain ⟨C,hC,HC⟩ := hd _ hη'
  refine ⟨2 * Real.sqrt (A+B+C),by positivity,?_⟩
  filter_upwards [HA,HB,HC,eventually_ge_atTop (1:ℕ)] with N ha hb hc hn
  intro s hs w hw hw'
  let K := (A+B+C)*(N:ℝ)^(2*η)
  let p := cut_pair_term D n N s w
  have hr : 0 < signRstar D.row N := lengthScale_pos _ hn
  have hh : 0 < signH D.row N := lengthScale_pos _ hn
  have hK : 0 ≤ K := by unfold K; positivity
  have hsq (i j : Fin N) (hij : i < j) :=
    cut_pair_repeat D n N s hn hs w hw hw' i j hij (ha s hs i j hij.ne)
  have hm (i j : Fin N) (hij : i < j) : MemLp (p i j) 2 (productLaw (D.F N) s N) :=
    (hsq i j hij).1
  have heq : 2 * Real.sqrt K = 2 * Real.sqrt (A+B+C) * (N:ℝ)^η := by
    unfold K
    rw [Real.sqrt_mul (by positivity), mul_comm 2 η, Real.rpow_mul (by positivity),
      Real.rpow_two, Real.sqrt_sq (by positivity), mul_assoc]
  rw [← heq]
  refine cut_pair_norm hn D.row _ p hK hm ⟨?_,?_,?_,?_⟩
  · intro i j k l hij hkl
    exact (hm i j hij).integrable_mul (hm k l hkl)
  · intro i j hij
    refine (hsq i j hij).2.trans ?_
    rw [mul_comm 2 (D.row.d:ℝ), Real.rpow_mul hr.le, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+B+C) (by positivity)) (by positivity)
  · intro i j k l hij hkl hne ho
    refine (hb s hs w hw hw' i j k l hij hkl hne ho).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ A+B+C) (by positivity)) (sq_nonneg _)
  · intro i j k l hij hkl hdis
    refine (le_abs_self _).trans ((hc s hs w hw hw' i j k l hij hkl hdis).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ A+B+C) (by positivity)) (sq_nonneg _)

end RieszChaos.ProofsB
