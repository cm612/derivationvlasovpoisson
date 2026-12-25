module

public import ChaosF.Section7.Proofs.OutSmallBallTail
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section7.Proofs.TupleTrim

/-! A high-confidence deletion set meeting every hit tuple. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset
open scoped ENNReal

private lemma out_gap_cover_remaining {N d : ℕ} (hd : 0 < d)
    (U : Set (Fin d → Phase)) (Z : Config N) (D : Finset (Fin N)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (k : ℕ) (M : Fin k → Fin d → Fin N), Function.Injective (Function.uncurry M) →
      (∀ e, (Z ∘ M e) ∈ U ∧ ∀ i, M e i ∉ D) → (k : ℝ) ≤ K) :
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ d * K ∧
      ∀ M : Fin d → Fin N, Function.Injective M → Z ∘ M ∈ U → ∃ j, M j ∈ D ∪ O := by
  classical
  let T : Finset (Fin d → Fin N) := univ.filter fun M =>
    Function.Injective M ∧ Z ∘ M ∈ U ∧ ∀ i, M i ∉ D
  have hcap (A : Finset (Fin d → Fin N)) (hA : A ⊆ T)
      (hdis : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → ∀ i j, t i ≠ u j) : A.card ≤ ⌊K⌋₊ := by
    let M (i : Fin A.card) := (A.equivFin.symm i).val
    have hM (e : Fin A.card) : M e ∈ A := (A.equivFin.symm e).property
    have ht (e : Fin A.card) := (Finset.mem_filter.mp (hA (hM e))).2
    have hi : Function.Injective M := fun _ _ h => A.equivFin.symm.injective (Subtype.ext h)
    apply Nat.le_floor
    refine h A.card M ?_ (fun e => (ht e).2)
    rintro ⟨e, i⟩ ⟨f, j⟩ heq
    have hef : e = f := by
      by_contra hne
      exact hdis _ (hM e) _ (hM f) (fun h => hne (hi h)) i j heq
    subst f
    have hij : i = j := (ht e).1 heq
    subst j
    rfl
  obtain ⟨⟨O, hO, hhit⟩, _⟩ := tuple_trim_proof d ⌊K⌋₊ T hd hcap
  refine ⟨O, (by exact_mod_cast hO : (O.card : ℝ) ≤ d * (⌊K⌋₊ : ℝ)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hK) (Nat.cast_nonneg _)), ?_⟩
  intro M hM hU
  by_cases hD : ∃ j, M j ∈ D
  · obtain ⟨j, hj⟩ := hD
    exact ⟨j, mem_union_left _ hj⟩
  · have hMD : ∀ j, M j ∉ D := fun j hj => hD ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hhit M (mem_filter.mpr ⟨mem_univ _, hM, hU, hMD⟩)
    exact ⟨j, mem_union_right _ hj⟩

theorem out_gap_cover (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (m d : ℕ) (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ F : ℝ, 1 ≤ F →
      ∀ μ : Measure Phase, ∀ [IsProbabilityMeasure μ], ∀ U : Set (Fin d → Phase), MeasurableSet U →
        (N : ℝ≥0∞)^d * (Measure.pi fun _ : Fin d => μ) U ≤
          ENNReal.ofReal (C * logScale N ^ m * F * likelihoodScale N) →
        ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
          ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ B * logScale N ^ (m + 1) * F * likelihoodScale N ∧
            ∀ M : Fin d → Fin N, Function.Injective M → Z ∘ M ∈ U → ∃ j, M j ∈ D := by
  classical
  obtain ⟨B, hB, N₀, htest⟩ := arr_batch_test a C ha hC m 0 d
  refine ⟨((d : ℝ) + 1) * B, by positivity, N₀, ?_⟩
  intro N hN₀ hN F hF μ _ U hU hmean
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hL : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  let V := F * likelihoodScale N
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hF hp
  let ν := Measure.pi (fun _ : Fin N => μ)
  let Q (Z : Config N) (_ : Unit) (M : Fin d → Fin N) := Z ∘ M ∈ U
  have hUtail (A : Finset Unit) (hA : A ⊆ {()}) (t : ℕ) :
      ν {Z | ∃ M : Fin t → Fin d → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ x ∈ A, Q Z x (M e)} ≤ ENNReal.ofReal ((C * logScale N ^ m * (A.card : ℝ) * V)^t / t.factorial) := by
    by_cases hAn : A.Nonempty
    · have hcard : A.card = 1 := by
        have hu : A.card ≤ 1 := (Finset.card_le_card hA).trans_eq (card_singleton _)
        exact le_antisymm hu (card_pos.mpr hAn)
      have hmean' : (N : ℝ≥0∞)^d * (Measure.pi fun _ : Fin d => μ) U ≤
          ENNReal.ofReal (C * logScale N ^ m * V) := by simpa only [V, mul_assoc] using hmean
      rw [hcard, Nat.cast_one, mul_one]
      refine (measure_mono ?_).trans (out_small_tail hd μ U hU _ (mul_nonneg (mul_nonneg hC.le (pow_nonneg hL _)) (zero_le_one.trans hV)) hmean' t)
      rintro Z ⟨M, hM, hQ⟩
      exact ⟨M, hM, fun e => by
        obtain ⟨_, _, he⟩ := hQ e
        exact he⟩
    · have hA₀ : A = ∅ := not_nonempty_iff_eq_empty.mp hAn
      cases t with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
        rw [← measure_univ (μ := ν)]
        exact measure_mono (Set.subset_univ _)
      | succ t =>
        have he : {Z | ∃ M : Fin (t + 1) → Fin d → Fin N, Function.Injective (Function.uncurry M) ∧
            ∀ e, ∃ x ∈ A, Q Z x (M e)} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro Z ⟨M, hM, hQ⟩
          obtain ⟨x, hx, _⟩ := hQ 0
          simp [hA₀] at hx
        rw [he, measure_empty]
        exact bot_le
  obtain ⟨G, hG, hZ⟩ := htest N hN₀ hN V hV Unit {()} (by simp) ν Q hUtail
  refine ⟨G, hG, fun Z hZG => ?_⟩
  obtain ⟨D, hD, hkeep⟩ := hZ Z hZG
  let K := B * logScale N ^ (m + 1) * V
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hB.le (pow_nonneg hL _)) (zero_le_one.trans hV)
  obtain ⟨O, hO, hhit⟩ := out_gap_cover_remaining hd U Z D hK (hkeep () (mem_singleton_self _))
  refine ⟨D ∪ O, ?_, hhit⟩
  have hD' : (D.card : ℝ) ≤ K := hD.trans
    (mul_le_mul_of_nonneg_right hF (by unfold likelihoodScale; positivity) |> fun h =>
      mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h)
        (mul_nonneg hB.le (pow_nonneg hL _)))
  calc
    _ ≤ (D.card : ℝ) + O.card := by exact_mod_cast card_union_le D O
    _ ≤ K + d * K := add_le_add hD' hO
    _ = _ := by dsimp [K, V]; ring

end ChaosF.Proofs
