module

public import RepulsiveChaos.Likelihood.Outer.MiddleKernel

/-! A05: integrating the inverse cube weighted by the co-moving visit time. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Dyadic integration of a visit-time bound. The radius is allowed to be
larger than the averaging interval (where the trivial length bound applies). -/
theorem outer_inverseCube_visit (R τ V : ℝ)
    (hR : 0 < R) (hτ : 0 < τ) (hV : 0 ≤ V)
    (d v : ℝ → ℝ) (hd : Measurable d) (hv : Measurable v)
    (hd0 : ∀ u, 0 ≤ d u) (hv0 : ∀ u, 0 ≤ v u)
    (hvisit : ∀ r, 0 < r → (∫ u in Icc 0 τ,
      if d u ≤ 2*r then min 1 (r+v u) else 0) ≤ V*r) :
    (∫ u in Icc 0 τ,
      if R ≤ d u ∧ d u ≤ 2*τ then min 1 (d u+v u)/(d u)^3 else 0) ≤ 4*V/R^2 := by
  let μ : Measure ℝ := volume.restrict (Icc 0 τ)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc, hτ.le]⟩
  let r : ℕ → ℝ := fun n => R*2^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrnext (n : ℕ) : r (n+1) = 2*r n := by dsimp [r]; rw [pow_succ]; ring
  have hpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      nlinarith
  obtain ⟨n,hn⟩ := exists_nat_gt (τ/R)
  have hnR : 2*τ ≤ 2*r n := by
    have h : τ ≤ R*((n:ℝ)+1) := by
      have := (div_lt_iff₀ hR).mp hn
      nlinarith
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hpow n) hR.le)) (by norm_num)
  let U : ℝ → ℝ := fun u =>
    if R ≤ d u ∧ d u ≤ 2*τ then min 1 (d u+v u)/(d u)^3 else 0
  let W : ℕ → ℝ → ℝ := fun j u => if d u ≤ 2*r j then min 1 (r j+v u) else 0
  have hWm (j : ℕ) : Measurable (W j) := Measurable.ite
    (measurableSet_le hd measurable_const) (measurable_const.min (measurable_const.add hv)) measurable_const
  have hW0 (j : ℕ) (u : ℝ) : 0 ≤ W j u := by
    dsimp [W]; split
    · exact le_min zero_le_one (add_nonneg (hr j).le (hv0 u))
    · norm_num
  have hW1 (j : ℕ) (u : ℝ) : W j u ≤ 1 := by
    dsimp [W]; split
    · exact min_le_left _ _
    · norm_num
  have hWi (j : ℕ) : Integrable (W j) μ :=
    Integrable.of_bound (hWm j).aestronglyMeasurable 1
      (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (hW0 j u)]; exact hW1 j u)
  have hUm : Measurable U := by
    refine Measurable.ite ((measurableSet_le measurable_const hd).inter
      (measurableSet_le hd measurable_const))
      ((measurable_const.min (hd.add hv)).div (hd.pow_const 3)) measurable_const
  have hU0 (u : ℝ) : 0 ≤ U u := by
    dsimp [U]; split
    · exact div_nonneg (le_min zero_le_one (add_nonneg (hd0 u) (hv0 u))) (pow_nonneg (hd0 u) _)
    · norm_num
  have hUbound (u : ℝ) : U u ≤ 1/R^3 := by
    dsimp [U]
    split
    · rename_i hdu
      have hdpos : 0 < d u := hR.trans_le hdu.1
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hR.le hdu.1 3))
    · positivity
  have hUi : Integrable U μ := Integrable.of_bound hUm.aestronglyMeasurable (1/R^3)
    (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (hU0 u)]; exact hUbound u)
  have hmajor (u : ℝ) : U u ≤ ∑ j ∈ Finset.range (n+1), 2/(r j)^3 * W j u := by
    by_cases hdu : R ≤ d u ∧ d u ≤ 2*τ
    · have hex : ∃ j : ℕ, d u ≤ 2*r j := ⟨n,hdu.2.trans hnR⟩
      let j := Nat.find hex
      have hj : j ≤ n := Nat.find_min' hex (hdu.2.trans hnR)
      have hjup : d u ≤ 2*r j := Nat.find_spec hex
      have hjlo : r j ≤ d u := by
        rcases j.eq_zero_or_pos with hz | hz
        · rw [hz]; simpa [r] using hdu.1
        · have hh : ¬ d u ≤ 2*r (j-1) := Nat.find_min hex (by omega)
          rw [← hrnext, Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
          exact le_of_lt (lt_of_not_ge hh)
      have hdpos : 0 < d u := hR.trans_le hdu.1
      have hmin : min 1 (d u+v u) ≤ 2*min 1 (r j+v u) := by
        by_cases hh : r j+v u ≤ 1
        · rw [min_eq_right hh]
          exact (min_le_right _ _).trans (by linarith [hv0 u])
        · rw [min_eq_left (le_of_not_ge hh)]
          exact (min_le_left _ _).trans (by norm_num)
      have hterm : U u ≤ 2/(r j)^3*W j u := by
        simp only [U,W,if_pos hdu,if_pos hjup]
        calc _ ≤ (2*min 1 (r j+v u))/(d u)^3 :=
            div_le_div_of_nonneg_right hmin (by positivity)
          _ ≤ (2*min 1 (r j+v u))/(r j)^3 :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (le_min zero_le_one (add_nonneg (hr j).le (hv0 u)))) (pow_pos (hr j) _)
              (pow_le_pow_left₀ (hr j).le hjlo 3)
          _ = _ := by ring
      exact hterm.trans (Finset.single_le_sum (f:=fun k => 2/(r k)^3*W k u) (fun k _ => mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (hr k).le _)) (hW0 k u))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    · rw [show U u = 0 by simp [U,hdu]]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (hr k).le _)) (hW0 k u)
  have hsumI : Integrable (fun u => ∑ j ∈ Finset.range (n+1), 2/(r j)^3*W j u) μ :=
    integrable_finsetSum _ fun j _ => (hWi j).const_mul _
  have hsum : ∑ j ∈ Finset.range (n+1), (2*V)/(r j)^2 ≤ 4*V/R^2 := by
    have hgeom : ∑ j ∈ Finset.range (n+1), (1/4:ℝ)^j ≤ 2 := by
      have hh := geom_sum_mul_of_le_one (x:=(1/4:ℝ)) (by norm_num) (n+1)
      have hnon : 0 ≤ (1/4:ℝ)^(n+1) := by positivity
      linarith
    have he (j : ℕ) : (2*V)/(r j)^2 = (2*V/R^2)*(1/4:ℝ)^j := by
      dsimp [r]
      rw [mul_pow,← pow_mul, Nat.mul_comm, pow_mul]
      have hp : (2:ℝ)^2 = 4 := by norm_num
      rw [hp, one_div, inv_pow]
      field_simp
    simp_rw [he, ← Finset.mul_sum]
    calc _ ≤ (2*V/R^2)*2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  calc _ ≤ ∫ u, ∑ j ∈ Finset.range (n+1), 2/(r j)^3*W j u ∂μ :=
      integral_mono hUi hsumI hmajor
    _ = ∑ j ∈ Finset.range (n+1), 2/(r j)^3 * ∫ u, W j u ∂μ := by
      rw [integral_finsetSum _ (fun j _ => (hWi j).const_mul _)]
      congr 1; funext j; rw [integral_const_mul]
    _ ≤ ∑ j ∈ Finset.range (n+1), (2*V)/(r j)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hh : (∫ u, W j u ∂μ) ≤ V*r j := hvisit (r j) (hr j)
      calc _ ≤ 2/(r j)^3*(V*r j) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by field_simp
    _ ≤ _ := hsum

end RepulsiveChaos
