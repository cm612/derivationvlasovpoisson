module

public import ChaosF.Section7.Proofs.SignedRootTupleTest

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set ChaosF.Proofs
open scoped ENNReal

/-- A simultaneous disjoint-tuple estimate for any finite collection of
prescribed root tests. The tuple weights remain adaptive, controlled
only by the incidence bound on the realized marks. -/
theorem signed_tuple_tests {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} (parent : Fin m → Fin (m+1))
    (hparent : ∀ i, (parent i).val < i.val+1) (f : Fin m → α → α → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (B M : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hcap : ∀ i x y, 0 ≤ f i x y ∧ f i x y ≤ B i)
    (hmean : ∀ i x, ∫⁻ y, ENNReal.ofReal (f i x y) ∂μ ≤ ENNReal.ofReal (M i))
    {ι : Type*} (tests : Finset ι) (V : ι → Set α) (hV : ∀ i, MeasurableSet (V i))
    (N n : ℕ) (hn : 1 ≤ n) :
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      ν Gᶜ ≤ (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ j ∈ tests, ∀ w : (Fin (m+1) → Fin N) → ℝ,
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ J : ℝ, 0 ≤ J →
        (∀ i, ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => i ∈ Finset.univ.image t),
          w t * coarseTupleValue (signedTreeTest parent f (V j)) t Z ≤ J) →
        (∑ t, w t * coarseTupleValue (signedTreeTest parent f (V j)) t Z) ≤
          2*Real.exp 1*((N:ℝ)^(m+1)*((μ (V j)).toReal*∏ i, M i))+2*(n:ℝ)*(m+1)*J := by
  classical
  have hPB : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => hB i
  have hPM (j : ι) : 0 ≤ (μ (V j)).toReal*∏ i, M i :=
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => hM i)
  have hTest (j : ι) := coarse_tuple_test μ N (m+1) n (by omega) hn
    (signedTreeTest parent f (V j)) (signed_tree_test_meas parent f hf (hV j))
    (∏ i, B i) hPB (signed_tree_test_cap parent f B hB hcap (V j))
    ((μ (V j)).toReal*∏ i, M i) (hPM j)
    (signed_tree_test_mean μ parent hparent f hf B M hB hM hcap hmean (hV j))
  choose E hEm hEP hEgood using hTest
  let G := ⋂ j ∈ tests, E j
  have hcomp : Gᶜ = ⋃ j ∈ tests, (E j)ᶜ := by ext Z; simp [G]
  refine ⟨G,Finset.measurableSet_biInter tests fun j _ => hEm j,?_ ,?_⟩
  · rw [hcomp]
    calc
      _ ≤ ∑ j ∈ tests, (Measure.pi fun _ : Fin N => μ) (E j)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ tests, ENNReal.ofReal (Real.exp (-(n:ℝ))) := Finset.sum_le_sum fun j _ => hEP j
      _ = _ := by simp [nsmul_eq_mul]
  · intro Z hZ j hj w hw J hJ hinc
    have hz : Z ∈ E j := mem_iInter.mp (mem_iInter.mp hZ j) hj
    simpa only [Nat.cast_succ] using hEgood j Z hz w hw J hJ hinc

end ChaosF.S7
