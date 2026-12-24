module
public import ChaosF.Section6.Proofs.DyadicRadii
public import ChaosF.Section6.Proofs.CoarsePhaseMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Dyadic domination of a regularized inverse power on a truncated ball.
The extra set S can encode a restriction on relative velocity. -/
theorem coarse_shell_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (S : Set Ω) (hS : MeasurableSet S)
    (R ρ M : ℝ) (hR : 0 < R) (hρ : R ≤ ρ) (hM : 0 ≤ M)
    (m : ℕ) (hm : m ≤ 3)
    (hball : ∀ r, R ≤ r → r ≤ ρ → μ (S ∩ {x | d x ≤ r}) ≤ ENNReal.ofReal (M*r^3)) :
    ∃ k : ℕ, (k:ℝ)+1 ≤ Real.logb 2 (ρ/R)+2 ∧
      (∫⁻ x, (S ∩ {x | d x ≤ ρ}).indicator (fun x => ENNReal.ofReal (((R+d x)^m)⁻¹)) x ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^m*M*∑ j ∈ Finset.range (k+1), (R*2^j)^(3-m)) := by
  classical
  obtain ⟨k,hk,hsc,hcover⟩ := dyadic_radii R ρ hR hρ
  refine ⟨k,hk,?_⟩
  let y := fun j : ℕ => R*(2:ℝ)^j
  let E := fun j : ℕ => S ∩ {x | d x ≤ min ρ (y j)}
  let W := fun j : ℕ => ENNReal.ofReal ((2/y j)^m)
  have hy (j : ℕ) : 0 < y j := mul_pos hR (by positivity)
  have hE (j : ℕ) : MeasurableSet (E j) := hS.inter (measurableSet_le hd measurable_const)
  have hpoint (x : Ω) :
      (S ∩ {x | d x ≤ ρ}).indicator (fun x => ENNReal.ofReal (((R+d x)^m)⁻¹)) x ≤
      ∑ j ∈ Finset.range (k+1), (E j).indicator (fun _ => W j) x := by
    by_cases hx : x ∈ S ∩ {x | d x ≤ ρ}
    · obtain ⟨j,hj,hj1,hj2⟩ := hcover (d x) (hd0 x) hx.2
      have he : x ∈ E j := ⟨hx.1,hj1⟩
      rw [indicator_of_mem hx]
      refine le_trans ?_ (Finset.single_le_sum (fun a _ => (zero_le : 0 ≤ (E a).indicator (fun _ => W a) x)) (Finset.mem_range.mpr (by omega : j < k+1)))
      rw [indicator_of_mem he]
      apply ENNReal.ofReal_le_ofReal
      have h₂ : y j ≤ 2*(R+d x) := hj2.trans (mul_le_mul_of_nonneg_left (max_le (by linarith [hd0 x]) (by linarith [hR])) (by norm_num))
      have hinv : (R+d x)⁻¹ ≤ 2/y j := by
        rw [inv_eq_one_div,div_le_div_iff₀ (by linarith [hd0 x]) (hy j)]
        linarith
      rw [←inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hd0 x])) hinv _
    · rw [indicator_of_notMem hx]
      exact zero_le
  calc
    _ ≤ ∫⁻ x, ∑ j ∈ Finset.range (k+1), (E j).indicator (fun _ => W j) x ∂μ := lintegral_mono hpoint
    _ = ∑ j ∈ Finset.range (k+1), ∫⁻ x, (E j).indicator (fun _ => W j) x ∂μ := by
      rw [lintegral_finsetSum' _ (fun j _ => (measurable_const.indicator (hE j)).aemeasurable)]
    _ ≤ ∑ j ∈ Finset.range (k+1), ENNReal.ofReal ((2:ℝ)^m*M*(y j)^(3-m)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      rw [lintegral_indicator (hE j),lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      have hb := hball (min ρ (y j)) (hsc j hjk).1 (min_le_left _ _)
      change W j * μ (E j) ≤ _
      calc
        _ ≤ W j * ENNReal.ofReal (M*(min ρ (y j))^3) := by gcongr
        _ ≤ W j * ENNReal.ofReal (M*(y j)^3) := by gcongr; exact (hR.trans_le (hsc j hjk).1).le; exact min_le_right _ _
        _ = _ := by
          unfold W
          rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ (2/y j)^m)]
          congr 1
          have hp : (y j)^3 = (y j)^m*(y j)^(3-m) := by rw [←pow_add]; congr 1; omega
          rw [hp,div_pow]
          field_simp [(hy j).ne']
    _ = _ := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
end ChaosF.Proofs
