module
public import ChaosF.Section5.Proofs.CentralClipError
public import ChaosF.Section5.MidDefs
public import ChaosF.Section4.Proofs.PairKernelSecant

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_chic_range {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (x : Phase) :
    0≤chiC χ x ∧ chiC χ x≤1 := by
  unfold chiC
  exact ⟨mul_nonneg (hχ.range _).1 (hχ.range _).1,
    (mul_le_of_le_one_right (hχ.range _).1 (hχ.range _).2).trans (hχ.range _).2⟩

theorem central_chic_inner {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (x : Phase) (hx : ‖x‖≤1) :
    chiC χ x=1 := by
  unfold chiC
  rw [hχ.inner _ ((norm_fst_le x).trans hx),hχ.inner _ ((norm_snd_le x).trans hx),one_mul]

theorem central_chic_outer {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (x : Phase) (hx : 2≤‖x‖) :
    chiC χ x=0 := by
  rw [Prod.norm_def] at hx
  unfold chiC
  rcases le_max_iff.mp hx with h|h
  · rw [hχ.outer _ h,zero_mul]
  · rw [hχ.outer _ h,mul_zero]

theorem central_chic_sq_lip {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ L : ℝ,1≤L ∧ ∀ x y : Phase, |chiC χ x ^ 2-chiC χ y ^ 2|≤L*‖x-y‖ := by
  obtain ⟨D,hD,hLip⟩ := pair_radial_cutoff_lip hχ
  refine ⟨1+4*D,by linarith,?_⟩
  intro x y
  have hb₁ : |χ ‖x.1‖-χ ‖y.1‖|≤D*‖x-y‖ := by
    apply (hLip _ _).trans
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (norm_fst_le (x-y))) hD.le
  have hb₂ : |χ ‖x.2‖-χ ‖y.2‖|≤D*‖x-y‖ := by
    apply (hLip _ _).trans
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (norm_snd_le (x-y))) hD.le
  have hp : |chiC χ x-chiC χ y|≤2*D*‖x-y‖ := by
    unfold chiC
    rw [show χ ‖x.1‖*χ ‖x.2‖-χ ‖y.1‖*χ ‖y.2‖ =
      (χ ‖x.1‖-χ ‖y.1‖)*χ ‖x.2‖+χ ‖y.1‖*(χ ‖x.2‖-χ ‖y.2‖) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hχ.range ‖x.2‖).1,abs_of_nonneg (hχ.range ‖y.1‖).1]
    have h1 := mul_le_of_le_one_right (abs_nonneg (χ ‖x.1‖-χ ‖y.1‖)) (hχ.range ‖x.2‖).2
    have h2 := mul_le_of_le_one_left (abs_nonneg (χ ‖x.2‖-χ ‖y.2‖)) (hχ.range ‖y.1‖).2
    linarith only [h1,h2,hb₁,hb₂]
  have hx := central_chic_range hχ x
  have hy := central_chic_range hχ y
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx.1 hy.1),mul_comm]
  calc
    _ ≤ (2*D*‖x-y‖)*2 := mul_le_mul hp (by linarith [hx.2,hy.2]) (add_nonneg hx.1 hy.1) (by positivity)
    _ ≤ _ := by nlinarith only [norm_nonneg (x-y)]

end ChaosF.Proofs
