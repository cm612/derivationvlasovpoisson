module
public import ChaosF.Section7.Proofs.HatTestsPairJets
public import ChaosF.Section7.Proofs.HatMatrixLocalMajorants

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Only the existence of a coarse survivor containing these two
labels is needed. Different disjoint pairs may use different survivor
witnesses; their translated probability is still a joint bound. -/
def hatMatrixCoarseGuard {N : ℕ} (F : Pred) (L : Restart N) (A C : ℝ) (i j : Fin N) (Zh : Config N) : Prop :=
  ∃ S : Finset (Fin N),F.Coarse L.I.a Zh A C S ∧ i∈S ∧ j∈S

theorem hat_matrix_coarse_guard_meas {N : ℕ} (F : Pred) (L : Restart N) (A C : ℝ)
    (hCo : ∀ S : Finset (Fin N),MeasurableSet {Zh : Config N|F.Coarse L.I.a Zh A C S})
    (i j : Fin N) :
    MeasurableSet {Zh : Config N|hatMatrixCoarseGuard F L A C i j Zh} := by
  have he : {Zh : Config N|hatMatrixCoarseGuard F L A C i j Zh}=
      ⋃ S : Finset (Fin N),{Zh : Config N|F.Coarse L.I.a Zh A C S ∧ i∈S ∧ j∈S} := by
    ext Zh
    simp [hatMatrixCoarseGuard]
  rw [he]
  apply MeasurableSet.iUnion
  intro S
  by_cases h : i∈S ∧ j∈S
  · simpa [h] using hCo S
  · have he : {Zh : Config N|F.Coarse L.I.a Zh A C S ∧ i∈S ∧ j∈S}=∅ := by ext Zh; simp [h]
    rw [he]
    exact MeasurableSet.empty

theorem hat_matrix_guard_in_list {N : ℕ} (F : Pred) (L : Restart N) (Zh : Config N)
    (A C : ℝ) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A C S)
    (i j : Fin N) (hi : i∈S) (hj : j∈S) :
    hatMatrixCoarseGuard F L A C i j Zh := ⟨S,hS,hi,hj⟩

/-- Pair-local coarse guard supplies the actual uniform jets, with
the original OutRestart and the cutoff profile, for every offset
rather than merely almost every offset. -/
theorem hat_matrix_guard_jets (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf A C : ℝ) (hA : 20≤A) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      ∀ (Zh : Config N) (i j : Fin N),i≠j→hatMatrixCoarseGuard F L A (C*logScale N^m) i j Zh→
        scBf N/4≤spd F L false Zh i j→
        (∃ ξ₀ : Fin N→Pos,(∀ k,‖ξ₀ k‖≤1) ∧ F.mult L.I.a (shift Zh ξ₀) i j≠0)→
        ∀ ξ : Fin N→Pos,(∀ k,‖ξ k‖≤1)→∀ t∈Icc L.I.b L.T',
          ‖Qhat F L χ Zh (shift Zh ξ) i j t‖≤scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖≤spd F L false Zh i j := by
  obtain ⟨N₀,H⟩ := hat_tests_pair_jets P hP χ hχ Bs T pad Cf cf A hA C m Cl ml
  refine ⟨N₀,?_⟩
  intro F N L hN hF hOut Zh i j hij hg hfast hgate ξ hξ t ht
  obtain ⟨S,hS,hi,hj⟩ := hg
  exact H F N L hN hF hOut Zh S hS i hi j hj hij hfast hgate ξ hξ t ht

end ChaosF.Proofs
