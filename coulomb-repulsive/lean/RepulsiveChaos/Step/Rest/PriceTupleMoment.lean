module
public import RepulsiveChaos.Step.Rest.PricePairProbability
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Integrate out a leaf of a product of pair kernels. The other factor is
independent of that coordinate, and the leaf kernel has uniformly bounded
conditional mean. This one lemma covers the shared and disjoint cases. -/
theorem tuple_leaf_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j : Fin N) (hij : i≠j)
    (U : α → α → ℝ≥0∞) (hU : Measurable (Function.uncurry U))
    (G : (Fin N → α) → ℝ≥0∞) (hG : Measurable G)
    (hdep : ∀ Z z, G (Function.update Z j z)=G Z)
    (m : ℝ≥0∞) (hm : ∀ z, ∫⁻ y,U z y ∂μ≤m) :
    (∫⁻ Z,U (Z i) (Z j)*G Z ∂Measure.pi (fun _ : Fin N => μ))≤
      m*(∫⁻ Z,G Z ∂Measure.pi (fun _ : Fin N => μ)) := by
  let F := fun Z : Fin N → α => U (Z i) (Z j)*G Z
  have hpair : Measurable (fun Z : Fin N → α => (Z i,Z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hUm : Measurable (fun Z : Fin N → α => U (Z i) (Z j)) := hU.comp hpair
  have hFm : Measurable F := hUm.mul hG
  have hGM : Measurable (fun Z => m*G Z) := measurable_const.mul hG
  have hh :
      (∫⋯∫⁻_{j}, F ∂(fun _ : Fin N => μ)) ≤ ∫⋯∫⁻_{j}, (fun Z => m*G Z) ∂(fun _ : Fin N => μ) := by
    rw [lmarginal_singleton,lmarginal_singleton]
    intro Z
    have he (z : α) : F (Function.update Z j z)=U (Z i) z*G Z := by
      unfold F
      rw [Function.update_self,Function.update_of_ne hij,hdep]
    simp_rw [he,hdep,lintegral_const]
    have hmU : Measurable (U (Z i)) := hU.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hmU,measure_univ,mul_one]
    simpa using mul_le_mul_left (hm (Z i)) (G Z)
  have h := lintegral_le_of_lmarginal_le ({j} : Finset (Fin N)) hFm hGM hh
  rw [lintegral_const_mul _ hG] at h
  exact h

/-- Conversion from real bounded pair kernels to nonnegative integrals. -/
theorem pair_lintegral_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : α → α → ℝ) (hU : Measurable (Function.uncurry U))
    (hU0 : ∀ z z',0≤U z z' ∧ U z z'≤1) (m : ℝ)
    (hm : ∀ z, (∫ y,U z y ∂μ)≤m) :
    ∀ z, (∫⁻ y,ENNReal.ofReal (U z y) ∂μ)≤ENNReal.ofReal m := by
  intro z
  have hz : Measurable (U z) := hU.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (U z) μ :=
    Integrable.of_bound hz.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hU0 z y).1];exact (hU0 z y).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hU0 z y).1)]
  exact ENNReal.ofReal_le_ofReal (hm z)

/-- Generic two-edge expectation, sharing an endpoint. -/
theorem price_shared_pair_moment {α : Type*} [MeasurableSpace α] [Nonempty α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (U V : α → α → ℝ) (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V))
    (hU0 : ∀ z z',0≤U z z' ∧ U z z'≤1) (hV0 : ∀ z z',0≤V z z' ∧ V z z'≤1)
    (m n : ℝ) (hm : ∀ z, (∫ y,U z y ∂μ)≤m) (hn : ∀ z, (∫ y,V z y ∂μ)≤n) :
    (∫ Z,U (Z i) (Z j)*V (Z i) (Z k) ∂Measure.pi (fun _ : Fin N => μ))≤m*n := by
  let P := Measure.pi (fun _ : Fin N => μ)
  have hUm : Measurable (fun Z : Fin N → α => U (Z i) (Z j)) :=
    hU.comp (show Measurable (fun Z : Fin N → α => (Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hVm : Measurable (fun Z : Fin N → α => V (Z i) (Z k)) :=
    hV.comp (show Measurable (fun Z : Fin N → α => (Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hI : Integrable (fun Z : Fin N → α => U (Z i) (Z j)*V (Z i) (Z k)) P :=
    Integrable.of_bound (hUm.mul hVm).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hU0 _ _).1 (hV0 _ _).1)]
      exact mul_le_one₀ (hU0 _ _).2 (hV0 _ _).1 (hV0 _ _).2)
  have hm0 : 0≤m := (integral_nonneg fun y => (hU0 (Classical.choice (inferInstance : Nonempty α)) y).1).trans (hm _)
  have hn0 : 0≤n := (integral_nonneg fun y => (hV0 (Classical.choice (inferInstance : Nonempty α)) y).1).trans (hn _)
  have hleaf := tuple_leaf_bound μ i j hij (fun z y => ENNReal.ofReal (U z y))
    (hU.ennreal_ofReal) (fun Z => ENNReal.ofReal (V (Z i) (Z k))) hVm.ennreal_ofReal
    (fun Z z => by rw [Function.update_of_ne hij,Function.update_of_ne (Ne.symm hjk)])
    (ENNReal.ofReal m) (pair_lintegral_mean μ U hU hU0 m hm)
  have hleaf' := tuple_leaf_bound μ i k hik (fun z y => ENNReal.ofReal (V z y))
    hV.ennreal_ofReal (fun _ => 1) measurable_const (by simp)
    (ENNReal.ofReal n) (pair_lintegral_mean μ V hV hV0 n hn)
  simp only [mul_one,lintegral_const,measure_univ,one_mul] at hleaf'
  have hh := hleaf.trans (mul_le_mul_right hleaf' _)
  have he (Z : Fin N → α) : ENNReal.ofReal (U (Z i) (Z j))*ENNReal.ofReal (V (Z i) (Z k)) =
      ENNReal.ofReal (U (Z i) (Z j)*V (Z i) (Z k)) := (ENNReal.ofReal_mul (hU0 _ _).1).symm
  simp_rw [he] at hh
  rw [← ENNReal.ofReal_mul hm0,← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun Z => mul_nonneg (hU0 _ _).1 (hV0 _ _).1)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm0 hn0)).mp hh

/-- Three-edge tree moment: two disjoint observed pairs, together with the
initial-position proximity test joining their first endpoints. -/
theorem price_disjoint_pair_moment {α : Type*} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (i j k l : Fin N) (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (U V W : α → α → ℝ)
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (hU0 : ∀ z z',0≤U z z' ∧ U z z'≤1) (hV0 : ∀ z z',0≤V z z' ∧ V z z'≤1)
    (hW0 : ∀ z z',0≤W z z' ∧ W z z'≤1)
    (m n p : ℝ) (hm : ∀ z, (∫ y,U z y ∂μ)≤m) (hn : ∀ z, (∫ y,V z y ∂μ)≤n)
    (hp : ∀ z, (∫ y,W z y ∂μ)≤p) :
    (∫ Z,U (Z i) (Z j)*V (Z k) (Z l)*W (Z i) (Z k) ∂Measure.pi (fun _ : Fin N => μ))≤m*n*p := by
  let P := Measure.pi (fun _ : Fin N => μ)
  have hUm : Measurable (fun Z : Fin N → α => U (Z i) (Z j)) :=
    hU.comp (show Measurable (fun Z : Fin N → α => (Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hVm : Measurable (fun Z : Fin N → α => V (Z k) (Z l)) :=
    hV.comp (show Measurable (fun Z : Fin N → α => (Z k,Z l)) from (measurable_pi_apply k).prodMk (measurable_pi_apply l))
  have hWm : Measurable (fun Z : Fin N → α => W (Z i) (Z k)) :=
    hW.comp (show Measurable (fun Z : Fin N → α => (Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hI : Integrable (fun Z : Fin N → α => U (Z i) (Z j)*V (Z k) (Z l)*W (Z i) (Z k)) P :=
    Integrable.of_bound ((hUm.mul hVm).mul hWm).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hU0 _ _).1 (hV0 _ _).1) (hW0 _ _).1)]
      exact mul_le_one₀ (mul_le_one₀ (hU0 _ _).2 (hV0 _ _).1 (hV0 _ _).2) (hW0 _ _).1 (hW0 _ _).2)
  let z₀ := Classical.choice (inferInstance : Nonempty α)
  have hm0 : 0≤m := (integral_nonneg fun y => (hU0 z₀ y).1).trans (hm z₀)
  have hn0 : 0≤n := (integral_nonneg fun y => (hV0 z₀ y).1).trans (hn z₀)
  have hp0 : 0≤p := (integral_nonneg fun y => (hW0 z₀ y).1).trans (hp z₀)
  have hleaf := tuple_leaf_bound μ i j hij (fun z y => ENNReal.ofReal (U z y))
    hU.ennreal_ofReal (fun Z => ENNReal.ofReal (V (Z k) (Z l))*ENNReal.ofReal (W (Z i) (Z k)))
    (hVm.ennreal_ofReal.mul hWm.ennreal_ofReal)
    (fun Z z => by rw [Function.update_of_ne (Ne.symm hjk),Function.update_of_ne (Ne.symm hjl),Function.update_of_ne hij])
    (ENNReal.ofReal m) (pair_lintegral_mean μ U hU hU0 m hm)
  have hleaf' := tuple_leaf_bound μ k l hkl (fun z y => ENNReal.ofReal (V z y))
    hV.ennreal_ofReal (fun Z => ENNReal.ofReal (W (Z i) (Z k))) hWm.ennreal_ofReal
    (fun Z z => by rw [Function.update_of_ne hil,Function.update_of_ne hkl])
    (ENNReal.ofReal n) (pair_lintegral_mean μ V hV hV0 n hn)
  have hleaf'' := tuple_leaf_bound μ i k hik (fun z y => ENNReal.ofReal (W z y))
    hW.ennreal_ofReal (fun _ => 1) measurable_const (by simp)
    (ENNReal.ofReal p) (pair_lintegral_mean μ W hW hW0 p hp)
  simp only [mul_one,lintegral_const,measure_univ] at hleaf''
  have hh := hleaf.trans (mul_le_mul_right (hleaf'.trans (mul_le_mul_right hleaf'' _)) _)
  have he (Z : Fin N → α) : ENNReal.ofReal (U (Z i) (Z j))*(ENNReal.ofReal (V (Z k) (Z l))*ENNReal.ofReal (W (Z i) (Z k))) =
      ENNReal.ofReal (U (Z i) (Z j)*V (Z k) (Z l)*W (Z i) (Z k)) := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (hU0 _ _).1,← ENNReal.ofReal_mul (mul_nonneg (hU0 _ _).1 (hV0 _ _).1)]
  simp_rw [he] at hh
  rw [← mul_assoc,← ENNReal.ofReal_mul hm0,← ENNReal.ofReal_mul (mul_nonneg hm0 hn0),
    ← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun Z => mul_nonneg (mul_nonneg (hU0 _ _).1 (hV0 _ _).1) (hW0 _ _).1)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hm0 hn0) hp0)).mp hh

end RepulsiveChaos.StepRest
