module

public import RieszChaos.Estimates.SignDefs

/-! # Elementary facts about the objects of `lem:sign`

Kept apart from the statement of the lemma, so that its proof can use them. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos

/-- When `N ≥ 1` and `lval > 0`, `predictionQ` is the explicit curl of
`eq:curl`. -/
lemma predictionQ_eq {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (hN : 1 ≤ N) (hl : 0 < lval) :
    predictionQ α χ row N lval =
      fun Y W : Pos =>
        (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) (Y, W) := by
  funext Y W
  simp [predictionQ, hN, hl]

/-- **Open existence node (measurable Vlasov characteristics).** Under the
profile hypotheses of `lemma_sign`, the Vlasov characteristic family has a
jointly measurable representative. The recursion itself does not choose this
flow; it is universally quantified over every such representative. -/
theorem exists_independentVlasovFlow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) :
    Nonempty (IndependentVlasovFlow α T f) := by
  obtain ⟨Φ, hchar, hcont⟩ := ProofsB.exists_vlasovCharacteristicFamily_of_strongProfile hα hf
  exact ⟨⟨Φ, hchar, hcont.measurable⟩⟩

/-- Non-vacuity of the measurable characteristic data at the zero profile:
free transport is jointly measurable. -/
theorem exists_independentVlasovFlow_zero (α T : ℝ) :
    Nonempty (IndependentVlasovFlow α T (fun _ _ => (0 : ℝ))) := by
  refine ⟨{ Φ := freeCharacteristic
            characteristic := freeCharacteristic_isVlasovCharacteristicFamily α T
            measurable := ?_ }⟩
  have h1 : Measurable (fun p : (ℝ × ℝ) × Phase => p.1.1 - p.1.2) :=
    (measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)
  have h2 : Measurable (fun p : (ℝ × ℝ) × Phase => velocity p.2) :=
    measurable_snd.comp measurable_snd
  have h3 : Measurable (fun p : (ℝ × ℝ) × Phase => (velocity p.2, (0 : Pos))) :=
    h2.prodMk measurable_const
  have h4 : Measurable (fun p : (ℝ × ℝ) × Phase =>
      (p.1.1 - p.1.2) • (velocity p.2, (0 : Pos))) :=
    h1.smul h3
  have h5 : Measurable (fun p : (ℝ × ℝ) × Phase =>
      p.2 + (p.1.1 - p.1.2) • (velocity p.2, (0 : Pos))) :=
    measurable_snd.add h4
  simpa [freeCharacteristic] using h5

/-- Measurability of the explicit predicted path using the packaged
independent Vlasov flow. -/
lemma predictedPath_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictedPath α χ row flow.Φ n s N i j k p.1 p.2) :=
  measurable_predictedPath hχ row flow.measurable n s N i j k


/-- The concrete family of `r` pairwise-disjoint triple blocks using labels
`3e, 3e+1, 3e+2`, with the zero multiplier (which is measurable and trivially
satisfies `StarBound` against the switch indicator). -/
noncomputable def signBlocksTriples {r : ℕ} (N : ℕ) (hN : 3 * r ≤ N) :
    Fin r → SignBlock N :=
  fun e =>
    SignBlock.triple
      (⟨3 * (e : ℕ), by have := e.isLt; omega⟩ : Fin N)
      (⟨3 * (e : ℕ) + 1, by have := e.isLt; omega⟩ : Fin N)
      (⟨3 * (e : ℕ) + 2, by have := e.isLt; omega⟩ : Fin N)
      (by intro h; have hv : 3 * (e : ℕ) = 3 * (e : ℕ) + 1 := congrArg Fin.val h; omega)
      (by intro h; have hv : 3 * (e : ℕ) = 3 * (e : ℕ) + 2 := congrArg Fin.val h; omega)
      (by intro h; have hv : 3 * (e : ℕ) + 1 = 3 * (e : ℕ) + 2 := congrArg Fin.val h; omega)
      (fun _ _ => 0)

lemma signBlocksTriples_valid {r : ℕ} (N : ℕ) (hN : 3 * r ≤ N) :
    ∀ e, SignBlock.valid (signBlocksTriples N hN e) := by
  intro e
  simp only [signBlocksTriples, SignBlock.valid]
  exact measurable_const

lemma signBlocksTriples_disjoint {r : ℕ} (N : ℕ) (hN : 3 * r ≤ N) :
    SignBlocksDisjoint (signBlocksTriples N hN) := by
  intro e1 e2 hne
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb habel
  simp only [signBlocksTriples, SignBlock.indices, Finset.mem_insert,
    Finset.mem_singleton] at ha hb
  have hv : (a : ℕ) = (b : ℕ) := congrArg Fin.val habel
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rw [ha, hb] at hv <;> simp at hv <;> omega

theorem exists_signBlocksTriplesFamily (row : ScalesRow) (r : ℕ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
      SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks ∧
        ∀ (N : ℕ) (hN : n₀ ≤ N), signTripleCount (blocks N hN) = r := by
  let n₀₀ := max 3 (3 * r)
  refine ⟨n₀₀, le_max_left _ _, ?_⟩
  let blocks : (N : ℕ) → n₀₀ ≤ N → Fin r → SignBlock N :=
    fun N hN => signBlocksTriples N (le_trans (le_max_right 3 (3 * r)) hN)
  refine ⟨blocks, ?_, ?_, ?_⟩
  · constructor
    · intro N hN e
      exact signBlocksTriples_valid N _ e
    · intro e η hη
      refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
      intro N hN₀ zi zk
      simp [blocks, signBlocksTriples, SignBlock.multiplier, SignBlock.isTriple]
  · intro N hN
    exact signBlocksTriples_disjoint N _
  · intro N hN
    simp [blocks, signBlocksTriples, signTripleCount, SignBlock.isTriple]

end RieszChaos
