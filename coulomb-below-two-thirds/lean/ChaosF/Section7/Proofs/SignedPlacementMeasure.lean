module

public import ChaosF.Section7.Proofs.SignedTupleTests
public import ChaosF.Section7.Proofs.SignedPlacementTrim
public import ChaosF.Section7.Proofs.SignedTestCatalogue

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs Classical
open scoped ENNReal

/-- Charge a tuple to the single label of its root. -/
noncomputable def signedPlacement {α : Type*} {N m : ℕ}
    (parent : Fin m → Fin (m+1)) (f : Fin m → α → α → ℝ)
    (w : (Fin (m+1) → Fin N) → ℝ) (Z : Fin N → α) (i : Fin N) : ℝ :=
  ∑ t, if t 0 = i then w t*coarseTupleValue (signedTreeTest parent f univ) t Z else 0

theorem signed_tuple_mask_identity {α : Type*} {N m : ℕ} (parent : Fin m → Fin (m+1))
    (f : Fin m → α → α → ℝ) (V : Set α) (Z : Fin N → α)
    (t : Fin (m+1) → Fin N) :
    coarseTupleValue (signedTreeTest parent f V) t Z =
      if Z (t 0) ∈ V then coarseTupleValue (signedTreeTest parent f univ) t Z else 0 := by
  classical
  unfold coarseTupleValue signedTreeTest
  by_cases ht : Function.Injective t <;> by_cases hv : Z (t 0) ∈ V <;> simp [ht,hv]

theorem signed_placement_mask_sum {α : Type*} {N m : ℕ} (parent : Fin m → Fin (m+1))
    (f : Fin m → α → α → ℝ) (V : Set α) (Z : Fin N → α)
    (w : (Fin (m+1) → Fin N) → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i => Z i ∈ V), signedPlacement parent f w Z i) =
      ∑ t, w t * coarseTupleValue (signedTreeTest parent f V) t Z := by
  classical
  unfold signedPlacement
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [signed_tuple_mask_identity parent f V Z t]
  simp only [Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : Z (t 0) ∈ V <;> simp [h]

/-- A simultaneous bound for all small unions of prescribed placement
tests, followed by deterministic weight trimming. This is a bound on
the remaining placement weights, not a deletion of source marks. -/
theorem signed_placement_test_trim {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} (parent : Fin m → Fin (m+1))
    (hparent : ∀ i, (parent i).val < i.val+1) (f : Fin m → α → α → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (B M : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hcap : ∀ i x y, 0 ≤ f i x y ∧ f i x y ≤ B i)
    (hmean : ∀ i x, ∫⁻ y, ENNReal.ofReal (f i x y) ∂μ ≤ ENNReal.ofReal (M i))
    {ι : Type*} (tests : Finset ι) (V : ι → Set α) (hV : ∀ i, MeasurableSet (V i))
    (v : ℝ) (hv : 0 ≤ v) (hprob : ∀ i∈tests, μ.real (V i) ≤ v)
    (N n p : ℕ) (hn : 1 ≤ n) (hp : 0 < p) :
    let ν := Measure.pi fun _ : Fin N => μ
    let E := (tests.powerset.filter fun Q => Q.card ≤ p)
    let A := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ i, M i)*v
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      ν Gᶜ ≤ (E.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ w : (Fin (m+1) → Fin N) → ℝ,
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ J : ℝ, 0 < J →
        (∀ i, ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => i ∈ Finset.univ.image t),
          w t*coarseTupleValue (signedTreeTest parent f univ) t Z ≤ J) →
        let π := signedPlacement parent f w Z
        let hit := fun j => Finset.univ.filter fun i => Z i ∈ V j
        let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
        ∃ Q ⊆ tests, Q.card < p ∧ (∑ i ∈ Q.biUnion hit, π i) ≤ 2*(p:ℝ)*D ∧
          ∀ j∈tests, ∑ i ∈ hit j \ Q.biUnion hit, π i ≤ 2*(A+D) := by
  classical
  let ν := Measure.pi fun _ : Fin N => μ
  let E := tests.powerset.filter fun Q => Q.card ≤ p
  let W := fun Q : Finset ι => ⋃ j ∈ Q, V j
  let A := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ i, M i)*v
  have hWm (Q : Finset ι) : MeasurableSet (W Q) :=
    Finset.measurableSet_biUnion Q (fun j _ => hV j)
  have hW (Q : Finset ι) (hQ : Q⊆tests) : μ.real (W Q) ≤ (Q.card:ℝ)*v :=
    (measureReal_biUnion_finset_le Q V).trans ((Finset.sum_le_sum fun j hj => hprob j (hQ hj)).trans_eq
      (by simp [nsmul_eq_mul]))
  obtain ⟨G,hG,hGP,hGt⟩ := signed_tuple_tests μ parent hparent f hf B M hB hM hcap hmean E W hWm N n hn
  refine ⟨G,hG,hGP,?_⟩
  intro Z hZ w hw J hJ hinc
  let π := signedPlacement parent f w Z
  let hit := fun j => Finset.univ.filter fun i => Z i ∈ V j
  let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 ≤ A := by
    have := Finset.prod_nonneg (fun i (_ : i∈Finset.univ) => hM i)
    unfold A
    positivity
  refine signed_placement_trim tests hit π p hp A D hA hD ?_
  intro Q hQ hcard
  have hEQ : Q ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ,hcard⟩
  have hincW (i : Fin N) : ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => i ∈ Finset.univ.image t),
      w t*coarseTupleValue (signedTreeTest parent f (W Q)) t Z ≤ J := by
    refine (Finset.sum_le_sum (fun t _ => ?_)).trans (hinc i)
    rw [signed_tuple_mask_identity]
    apply mul_le_mul_of_nonneg_left _ (hw t).1
    split_ifs
    · exact le_rfl
    · unfold coarseTupleValue
      split_ifs
      · exact (signed_tree_test_cap parent f B hB hcap _ _).1
      · exact le_rfl
  have hT := hGt Z hZ Q hEQ w hw J hJ.le hincW
  have hhit : Q.biUnion hit = Finset.univ.filter (fun i => Z i ∈ W Q) := by
    ext i
    simp [W,hit,Finset.mem_biUnion]
  rw [hhit,signed_placement_mask_sum parent f (W Q) Z w]
  refine hT.trans ?_
  have hprod : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => hM i
  have hle : 2*Real.exp 1*((N:ℝ)^(m+1)*((μ (W Q)).toReal*∏ i, M i)) ≤
      (Q.card:ℝ)*A := by
    have hbound : (μ (W Q)).toReal ≤ (Q.card:ℝ)*v := hW Q hQ
    unfold A
    calc
      _ ≤ 2*Real.exp 1*((N:ℝ)^(m+1)*(((Q.card:ℝ)*v)*∏ i, M i)) := by gcongr
      _ = _ := by ring
  refine add_le_add hle (le_of_eq ?_)
  unfold D
  field_simp [hp'.ne']

end ChaosF.S7
