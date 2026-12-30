module

public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Measures
public import RieszChaos.Proofs.BeMomentsPair

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Only identical ordered pairs contribute to the second moment of a
separately centred square-integrable kernel. -/
theorem varSup_process_pair_l2 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry K))
    (h2 : MemLp (Function.uncurry K) 2 (μ.prod μ))
    (hc : IsSeparatelyCentred μ K) (n : ℕ) :
    Integrable (fun z : Config n => (pairKernelAverage K z)^2) (productMeasure μ n) ∧
      (∫ z : Config n, (pairKernelAverage K z)^2 ∂productMeasure μ n) ≤
        ∫ p, (K p.1 p.2)^2 ∂μ.prod μ := by
  let Q := productMeasure μ n
  let d := ∫ p, (K p.1 p.2)^2 ∂μ.prod μ
  let X (i j : Fin n) (z : Config n) := K (z i) (z j)
  have hmeas (i j : Fin n) : Measurable (X i j) := measurable_pair_eval hm i j
  have hLp {i j : Fin n} (hij : i ≠ j) : MemLp (X i j) 2 Q :=
    h2.comp_measurePreserving ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),
      Proofs.be_map_pair hij⟩
  have hint {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) :
      Integrable (fun z => X i j z * X u v z) Q := (hLp hij).integrable_mul (hLp huv)
  have hfirst {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) (hiu : i ≠ u) (hiv : i ≠ v) :
      (∫ z, X u v z * X i j z ∂Q) = 0 := by
    refine Proofs.be_integral_zero_of_update i (hmeas u v) (hmeas i j)
      (fun z x => ?_) (fun z => ?_) (hint huv hij)
    · simp [X, Function.update_of_ne hiu.symm, Function.update_of_ne hiv.symm]
    · simpa [X, Function.update_of_ne hij.symm] using hc.2 (z j)
  have hsecond {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) (hju : j ≠ u) (hjv : j ≠ v) :
      (∫ z, X u v z * X i j z ∂Q) = 0 := by
    refine Proofs.be_integral_zero_of_update j (hmeas u v) (hmeas i j)
      (fun z x => ?_) (fun z => ?_) (hint huv hij)
    · simp [X, Function.update_of_ne hju.symm, Function.update_of_ne hjv.symm]
    · simpa [X, Function.update_of_ne hij] using hc.1 (z i)
  let pairs : Finset (Fin n × Fin n) := {p ∈ Finset.univ ×ˢ Finset.univ | p.1 < p.2}
  have hlt {p : Fin n × Fin n} (hp : p ∈ pairs) : p.1 < p.2 :=
    (Finset.mem_filter.mp hp).2
  have hterm (p q : Fin n × Fin n) (hp : p ∈ pairs) (hq : q ∈ pairs) :
      (∫ z, X p.1 p.2 z * X q.1 q.2 z ∂Q) = if q = p then d else 0 := by
    have hp' := hlt hp
    have hq' := hlt hq
    rcases p with ⟨i,j⟩
    rcases q with ⟨u,v⟩
    by_cases he : (u,v) = (i,j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [ite_eq_left rfl]
      simpa only [X, Q, d, productMeasure, ← pow_two] using
        (Proofs.be_integral_pair hp'.ne (G := fun p => (K p.1 p.2)^2) (hm.pow_const 2))
    · rw [ite_eq_right he]
      rw [show (fun z => X i j z * X u v z) = fun z => X u v z * X i j z by
        funext z; exact mul_comm _ _]
      by_cases hiu : i = u
      · subst u
        exact hsecond hp'.ne hq'.ne (ne_of_gt hp') (fun hjv => he (Prod.ext rfl hjv.symm))
      · by_cases hiv : i = v
        · subst v
          exact hsecond hp'.ne hq'.ne (ne_of_gt (hq'.trans hp')) (ne_of_gt hp')
        · exact hfirst hp'.ne hq'.ne hiu hiv
  have hsq (z : Config n) : (pairKernelAverage K z)^2 =
      ((n : ℝ)^2)⁻¹ * ∑ p ∈ pairs, ∑ q ∈ pairs, X p.1 p.2 z * X q.1 q.2 z := by
    have hsum : (∑ i : Fin n, ∑ j : Fin n, if i < j then K (z i) (z j) else 0) =
        ∑ p ∈ pairs, X p.1 p.2 z := by
      simp only [pairs, Finset.sum_filter, Finset.sum_product, X]
    rw [pairKernelAverage, hsum, mul_pow, inv_pow, pow_two (∑ p ∈ pairs, X p.1 p.2 z),
      Finset.sum_mul_sum]
  have hterm_int (p q : Fin n × Fin n) (hp : p ∈ pairs) (hq : q ∈ pairs) :
      Integrable (fun z => X p.1 p.2 z * X q.1 q.2 z) Q :=
    hint (hlt hp).ne (hlt hq).ne
  have hinner (p : Fin n × Fin n) (hp : p ∈ pairs) :
      Integrable (fun z => ∑ q ∈ pairs, X p.1 p.2 z * X q.1 q.2 z) Q :=
    integrable_finsetSum pairs (hterm_int p · hp)
  refine ⟨?_, ?_⟩
  · simp only [hsq]
    exact (integrable_finsetSum pairs hinner).const_mul _
  · have hInt : (∫ z : Config n, (pairKernelAverage K z)^2 ∂Q) =
        ((n : ℝ)^2)⁻¹ * (pairs.card : ℝ) * d := by
      simp only [hsq, integral_const_mul]
      rw [integral_finsetSum _ hinner]
      have he : (∑ p ∈ pairs, ∫ z, ∑ q ∈ pairs, X p.1 p.2 z * X q.1 q.2 z ∂Q) =
          ∑ p ∈ pairs, d := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [integral_finsetSum _ (hterm_int p · hp)]
        simp only [Finset.sum_congr rfl (fun q hq => hterm p q hp hq), Finset.sum_ite_eq', hp, ite_true]
      rw [he, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard : (pairs.card : ℝ) ≤ (n : ℝ)^2 := by
      have h : pairs.card ≤ n*n := by
        have hle := Finset.card_le_card
          (Finset.filter_subset (fun p : Fin n × Fin n => p.1 < p.2) (Finset.univ ×ˢ Finset.univ))
        simpa only [pairs, Finset.card_product, Finset.card_univ, Fintype.card_fin] using hle
      rw [pow_two]
      exact_mod_cast h
    have hd : 0 ≤ d := integral_nonneg fun p => sq_nonneg _
    have hcoef : ((n : ℝ)^2)⁻¹ * (pairs.card : ℝ) ≤ 1 := by
      by_cases hzero : n = 0
      · simp [hzero]
      · have hn : (n : ℝ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hzero)
        calc
          _ ≤ ((n : ℝ)^2)⁻¹ * (n : ℝ)^2 := mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = 1 := inv_mul_cancel₀ hn
    rw [hInt]
    exact (mul_le_mul_of_nonneg_right hcoef hd).trans_eq (one_mul d)

end RieszChaos.ProofsB
