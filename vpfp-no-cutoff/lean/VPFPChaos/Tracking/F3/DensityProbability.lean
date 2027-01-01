module

public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.F3.DensityCluster

/-!
# Block F3: union-bound reduction of the density-failure probability

The paper's density-failure estimate reduces the event `‖M_{s,t}‖_∞ > C` to the
existence of a set of `j ~ C_* N a^3` labels whose fresh positions are pairwise within
`a`, and then takes a union bound over the `choose n j` subsets.  This file performs the
combinatorial/measure-theoretic union bound for the repaired `trkF3All` event, reducing
the density-failure clause to bounds on the prescribed-label cluster events.

Main declaration: `trkF3_densityBad_measure_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- Fresh position of label `i` for the product sample `q = (ω, w')`. -/
noncomputable def trkF3_prodFresh (G : trkF2_FlowMap) {n : ℕ}
    (Z : Config n × Noise n → ℝ → Config n)
    (q : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos))) (s t : ℝ) (i : Fin n) : Pos :=
  ((G s t ((Z q.1) s i) (q.2 i)) t).1

/-- **Union-bound reduction for the density-failure probability.**

If every prescribed `j`-label cluster event (`‖Y_i - Y_k‖ ≤ a` for all `i,k ∈ S`) has
probability at most `q`, and `j ≤ C N a^3 / M`, then the density-failure event (on
`{s < τ}`) has probability at most `choose n j * q`. -/
theorem trkF3_densityBad_measure_le
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {M : ℝ} (hM : 0 < M)
    (hMb : ∀ y : Pos, |φ y| ≤ M) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : n ≤ N)
    {T C0 m κ ν b M0 C : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {G : trkF2_FlowMap}
    {Z : Config n × Noise n → ℝ → Config n} (hC : 0 < C)
    {s t : ℝ} {j : ℕ}
    (hj : (j : ℝ) ≤ C * (N : ℝ) * a ^ 3 / M)
    {q : ℝ≥0∞}
    (hS : ∀ S' : Finset (Fin n), S'.card = j →
      ((sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W))
        {q' : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos)) |
          s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
          ∀ i ∈ S', ∀ k ∈ S',
            ‖trkF3_prodFresh G Z q' s t i - trkF3_prodFresh G Z q' s t k‖ ≤ a} ≤ q) :
    ((sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W))
      {q' : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos)) |
        s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
        trkF3_densityBad φ a N C G (Z q'.1) s t q'.2}
      ≤ (Nat.choose n j : ℝ≥0∞) * q := by
  classical
  let μ : Measure ((Config n × Noise n) × (Fin n → C(ℝ≥0, Pos))) :=
    (sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W)
  let Bad : Set ((Config n × Noise n) × (Fin n → C(ℝ≥0, Pos))) :=
    {q' | s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
      trkF3_densityBad φ a N C G (Z q'.1) s t q'.2}
  let Cluster : Finset (Fin n) → Set ((Config n × Noise n) × (Fin n → C(ℝ≥0, Pos))) :=
    fun S' => {q' | s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
      ∀ i ∈ S', ∀ k ∈ S',
        ‖trkF3_prodFresh G Z q' s t i - trkF3_prodFresh G Z q' s t k‖ ≤ a}
  -- Pointwise inclusion into a union over `j`-subsets.
  have hcover : Bad ⊆ ⋃ S' ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), Cluster S' := by
    intro q' hq'
    rcases hq' with ⟨hτ, hbad⟩
    obtain ⟨x, S, hjS, hball, hpair⟩ :=
      trkF3_densityBad_cluster_card hφ hM hMb ha hN hn G (Z q'.1) s t q'.2 hC hbad hj
    obtain ⟨S', hS'S, hcard⟩ := Finset.exists_subset_card_eq hjS
    refine Set.mem_biUnion (x := S') (y := q') ?_ ?_
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S', hcard⟩
    · refine ⟨hτ, fun i hi k hk => ?_⟩
      exact hpair i (hS'S hi) k (hS'S hk)
  -- Subadditivity over the finite family.
  have hmeasure_le :
      μ Bad ≤ ∑ S' ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), μ (Cluster S') := by
    have hbi := measure_biUnion_finset_le (μ := μ)
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))) Cluster
    exact (measure_mono hcover).trans hbi
  -- Each term is bounded by `q`.
  have hsum_le :
      ∑ S' ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), μ (Cluster S') ≤
        ∑ _S' ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), q := by
    refine Finset.sum_le_sum fun S' hS' => ?_
    have hcard : S'.card = j := (Finset.mem_powersetCard.mp hS').2
    exact hS S' hcard
  have hcard_pow : (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card =
      Nat.choose n j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_const :
      ∑ _S' ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), q =
        (Nat.choose n j : ℝ≥0∞) * q := by
    rw [Finset.sum_const, hcard_pow, nsmul_eq_mul]
  exact (hmeasure_le.trans hsum_le).trans (le_of_eq hsum_const)

end VPFPChaos.Tracking.F3
