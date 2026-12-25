module

public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: few partners in a short window, counting part (prefix `dpl_`)

The partners `S` of a recipient in a short window are covered by cell tests (`VisitTest`s of width `B`,
speed `U`, length `ℓ`, restarted at the marks of the recipient). Each cell test is visited by at most
`C logScale⁴ (1 + N · mean)` labels, by the first field `visits` of `SampleTests` (`VisitOK`). The number of cells
meeting the window `[s₀, s₀ + W]` and `[0, 2 sc eH N]` is at most `W/ℓ + 2` and `2 sc eH N/ℓ + 2`.
The geometric statement that every partner visits one of its cells is a hypothesis of the counting lemma
(`dpl_short_count`, argument `hcell`); see the report for what remains. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

/-- A finite family covers `S`: `S` is at most the sum of the parts `S ∩ P k`. -/
lemma dpl_cover_card {ι κ : Type*} (S : Finset ι) (T : Finset κ) (P : κ → ι → Prop)
    (h : ∀ i ∈ S, ∃ k ∈ T, P k i) :
    (S.card : ℝ) ≤ ∑ k ∈ T, ((S.filter fun i => P k i).card : ℝ) := by
  classical
  have hsub : S ⊆ T.biUnion fun k => S.filter fun i => P k i := by
    intro i hi
    obtain ⟨k, hk, hik⟩ := h i hi
    exact mem_biUnion.2 ⟨k, hk, mem_filter.2 ⟨hi, hik⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := card_biUnion_le (s := T) (t := fun k => S.filter fun i => P k i)
  rw [← Nat.cast_sum]
  exact_mod_cast h1.trans h2

/-- The visits of one test: the labels outside `O` which visit it are at most `C logScale⁴ (1 + N · mean)`
(first field of `VisitOK`). -/
lemma dpl_visit_le (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) (m : ℕ) (K C : ℝ)
    (hV : VisitOK φ t₀ Z O m K C) (τ : VisitTest) (hτ : τ.Ok φ t₀ N m) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, i ∉ O ∧ ∃ u, τ.Hit φ t₀ K u (Z i)) :
    (S.card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * τ.mean) := by
  have hsub : S ⊆ live O fun j => ∃ u, τ.Hit φ t₀ K u (Z j) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hS i hi
    exact mem_filter.2 ⟨mem_univ _, h1, h2⟩
  have h1 : (S.card : ℝ) ≤ ((live O fun j => ∃ u, τ.Hit φ t₀ K u (Z j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact h1.trans (hV.1 τ hτ)

/-- The integer cells `k` with `kℓ ≤ x ≤ kℓ + ℓ` for some `x ∈ [s₀, s₀ + W] ∩ [0, ∞)` number at most `W/ℓ + 2`. -/
lemma dpl_cell_count (s₀ W ℓ : ℝ) (hℓ : 0 < ℓ) (hW : 0 ≤ W) :
    ((Finset.Icc ⌊max (s₀ / ℓ) 0⌋₊ ⌊max ((s₀ + W) / ℓ) 0⌋₊).card : ℝ) ≤ W / ℓ + 2 := by
  have e : (s₀ + W) / ℓ = s₀ / ℓ + W / ℓ := add_div s₀ W ℓ
  have hWℓ : 0 ≤ W / ℓ := div_nonneg hW hℓ.le
  have hmono : s₀ / ℓ ≤ (s₀ + W) / ℓ := by
    rw [e]; linarith
  have hab : ⌊max (s₀ / ℓ) 0⌋₊ ≤ ⌊max ((s₀ + W) / ℓ) 0⌋₊ :=
    Nat.floor_mono (max_le_max hmono le_rfl)
  have hy : 0 ≤ max ((s₀ + W) / ℓ) 0 := le_max_right _ _
  have hx : 0 ≤ max (s₀ / ℓ) 0 := le_max_right _ _
  have hup : ((⌊max ((s₀ + W) / ℓ) 0⌋₊ : ℕ) : ℝ) ≤ max ((s₀ + W) / ℓ) 0 := Nat.floor_le hy
  have hlo : max (s₀ / ℓ) 0 < ((⌊max (s₀ / ℓ) 0⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have key : max ((s₀ + W) / ℓ) 0 ≤ max (s₀ / ℓ) 0 + W / ℓ :=
    max_le (by linarith [le_max_left (s₀ / ℓ) 0]) (by linarith [le_max_right (s₀ / ℓ) 0])
  rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  linarith

/-- **Counting skeleton of `dp_short`.** The partners `S` of a recipient, each visiting one of the cell tests
`tests k` (`k ∈ T`) with common length `ℓ`, width `B` and speed `U`, are at most `|T|` times the bound of one test. -/
theorem dpl_short_count (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) (m : ℕ)
    (K C : ℝ) (hV : VisitOK φ t₀ Z O m K C) (S : Finset (Fin N)) (T : Finset ℕ) (tests : ℕ → VisitTest)
    (ℓ B U : ℝ) (hT : ∀ k ∈ T, (tests k).Ok φ t₀ N m)
    (hlen : ∀ k, (tests k).len = ℓ) (hB : ∀ k, (tests k).B = B) (hU : ∀ k, (tests k).U = U)
    (hSO : ∀ i ∈ S, i ∉ O) (hcell : ∀ i ∈ S, ∃ k ∈ T, ∃ u, (tests k).Hit φ t₀ K u (Z i)) :
    (S.card : ℝ) ≤ (T.card : ℝ) * (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) := by
  have hmean : ∀ k, (tests k).mean = ℓ * B ^ 2 * U * min 1 (U ^ 3) := fun k => by
    unfold VisitTest.mean
    rw [hlen k, hB k, hU k]
  calc (S.card : ℝ) ≤ ∑ k ∈ T, ((S.filter fun i => ∃ u, (tests k).Hit φ t₀ K u (Z i)).card : ℝ) :=
        dpl_cover_card S T (fun k i => ∃ u, (tests k).Hit φ t₀ K u (Z i)) hcell
    _ ≤ ∑ _k ∈ T, (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h := dpl_visit_le φ t₀ Z O m K C hV (tests k) (hT k hk)
          (S.filter fun i => ∃ u, (tests k).Hit φ t₀ K u (Z i))
          (fun i hi => ⟨hSO i (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩)
        rwa [hmean k] at h
    _ = (T.card : ℝ) * (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) := by
        rw [sum_const, nsmul_eq_mul]

/-- The number of cells of the window `[s₀, s₀ + W]` and of `[0, c]`, both: at most `min(W/ℓ, c/ℓ) + 2`. -/
lemma dpl_cells_both (s₀ W c ℓ : ℝ) (hℓ : 0 < ℓ) (hW : 0 ≤ W) (hc : 0 ≤ c) :
    ((Finset.Icc ⌊max (s₀ / ℓ) 0⌋₊ ⌊max ((s₀ + W) / ℓ) 0⌋₊ ∩
        Finset.Icc ⌊max (0 / ℓ) 0⌋₊ ⌊max (c / ℓ) 0⌋₊).card : ℝ) ≤ min (W / ℓ) (c / ℓ) + 2 := by
  have h1 := dpl_cell_count s₀ W ℓ hℓ hW
  have h2 := dpl_cell_count 0 c ℓ hℓ hc
  have hc' : (0 : ℝ) + c = c := zero_add c
  rw [hc'] at h2
  have hcard : ((Finset.Icc ⌊max (s₀ / ℓ) 0⌋₊ ⌊max ((s₀ + W) / ℓ) 0⌋₊ ∩
        Finset.Icc ⌊max (0 / ℓ) 0⌋₊ ⌊max (c / ℓ) 0⌋₊).card : ℝ) ≤
      min ((Finset.Icc ⌊max (s₀ / ℓ) 0⌋₊ ⌊max ((s₀ + W) / ℓ) 0⌋₊).card : ℝ)
        ((Finset.Icc ⌊max (0 / ℓ) 0⌋₊ ⌊max (c / ℓ) 0⌋₊).card : ℝ) := by
    apply le_min
    · exact_mod_cast Finset.card_le_card inter_subset_left
    · exact_mod_cast Finset.card_le_card inter_subset_right
  exact hcard.trans (le_trans (min_le_min h1 h2) (by rw [min_add_add_right]))

end ChaosF.Proofs

end
