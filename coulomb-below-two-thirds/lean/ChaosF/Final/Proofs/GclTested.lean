module
public import ChaosF.Final.Proofs.GclTrans
public import ChaosF.Section4.Proofs.TestedProb

/-! # GCL part (2): the tested probability for `BaseData` environments (copy of `tested_prob_proof`).

The environment `E` enters through the separate hypotheses `BaseData E.T pad Cf cf E.f`, `Cutoff E.ζ`, `BetaRange E.β`
in place of `E.Good`.  The only input of `E.Good` used by the proof is its density data (`likelihood_transfer` is replaced by
`gcl_likelihood_transfer`, which uses the density clauses only) and its cutoff. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Asymptotics
open ChaosF.BarrierProofs
open scoped ENNReal Topology

/-- **gcl_tested_prob**: the `BaseData` version of `tested_prob_proof`. -/
theorem gcl_tested_prob (pad Cf cf B a : ℝ) (hB : 0 < B) (ha : B + 1 ≤ a) (mt : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, BaseData E.T pad Cf cf E.f → Cutoff E.ζ → BetaRange E.β →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : (ℝ → Config N) → ℝ → Prop, Tested E a mt Q →
      productLaw E.f 0 N {Z₀ | ∃ te ∈ obsMesh E.T N, te ≤ General.stopTime (E.K N) E.f E.T (B * likelihoodScale N) Z₀ ∧
          ¬ Q (fun t => particleFlow E.ζ E.β t Z₀) te} ≤
        ENNReal.ofReal (Real.exp (-(a - B - 1 / 2) * likelihoodScale N)) := by
  classical
  obtain ⟨N₀, hpoly⟩ := polynomial_paid_by_confidence mt (1 / 2) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro E hD hcut _hβ N hN₀ hN Q hQ
  have hn : 1 ≤ N := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  let K := E.K N
  let p := likelihoodScale N
  let μ := productLaw E.f 0 N
  let σ := General.stopTime (N := N) K E.f E.T (B * p)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn0 _
  have hK : General.FlowKernel K := tested_core_flowKernel E.ζ hcut hε
  have hflow := bf_flow_general K hK N hn
  have hgoodm : MeasurableSet (General.goodInitial (N := N) K) := hflow.1
  have hgoodvol : volume (General.goodInitial (N := N) K)ᶜ = 0 := hflow.2.1
  have hmem0 : (0 : ℝ) ∈ paddedWindow E.T pad :=
    ⟨by linarith [hD.pad_pos], by linarith [hD.pad_pos, hD.T_pos]⟩
  have hm0 : Measurable (E.f 0) := (gcl_tr_slice_cont hD hmem0).measurable
  have hμgood : μ (General.goodInitial (N := N) K)ᶜ = 0 := by
    have hμ : μ ≪ (volume : Measure (Config N)) := by
      rw [show μ = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (E.f 0 (Z i)))
        from CoulombCutoff.initialLaw_eq_withDensity hm0]
      exact withDensity_absolutelyContinuous _ _
    exact hμ hgoodvol
  obtain ⟨T, G, hcard, hG, himpl⟩ := hQ
  let Bad := fun s : ℝ => {Z : Config N | s ≤ σ Z ∧ General.flow K s Z ∈ (G s)ᶜ}
  have hBad (s : ℝ) (hs : s ∈ T) : μ (Bad s) ≤ ENNReal.ofReal (Real.exp (-(a - B) * p)) := by
    have hh := gcl_likelihood_transfer hD hcut (ε := E.ε N) hε (mul_pos hB hp) hn (hG s hs).1 (G s)ᶜ
    refine hh.trans ?_
    calc
      _ ≤ ENNReal.ofReal (Real.exp (B * p)) * ENNReal.ofReal (Real.exp (-a * p)) := by
        gcongr
        simpa only [one_mul] using (hG s hs).2.2
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have hcover :
      {Z₀ : Config N | ∃ te ∈ obsMesh E.T N, te ≤ σ Z₀ ∧ ¬ Q (fun t => particleFlow E.ζ E.β t Z₀) te} ⊆
        (General.goodInitial K)ᶜ ∪ ⋃ s ∈ T, Bad s := by
    intro Z hZ
    by_cases hz : Z ∈ General.goodInitial K
    · right
      rcases hZ with ⟨te, hte, hstop, hbad⟩
      have hsol : E.Solution (fun t => particleFlow E.ζ E.β t Z) := by
        have hh := (bf_chosen_entire hz).2
        exact hh
      by_contra hnot
      apply hbad
      refine himpl te hte _ hsol ?_
      intro s hs hst
      by_contra hfail
      apply hnot
      exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, ⟨hst.trans hstop, hfail⟩⟩⟩
    · exact Or.inl hz
  calc
    _ ≤ μ ((General.goodInitial K)ᶜ ∪ ⋃ s ∈ T, Bad s) := measure_mono hcover
    _ ≤ μ (General.goodInitial K)ᶜ + μ (⋃ s ∈ T, Bad s) := measure_union_le _ _
    _ = _ := by rw [hμgood, zero_add]
    _ ≤ ∑ s ∈ T, μ (Bad s) := measure_biUnion_finset_le T Bad
    _ ≤ ∑ _s ∈ T, ENNReal.ofReal (Real.exp (-(a - B) * p)) := Finset.sum_le_sum hBad
    _ = ENNReal.ofReal ((T.card : ℝ) * Real.exp (-(a - B) * p)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (p / 2) * Real.exp (-(a - B) * p)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
      have hh := hpoly N hN₀
      rw [show (1 / 2 : ℝ) * likelihoodScale N = p / 2 by dsimp [p]; ring] at hh
      exact hcard.trans hh
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end ChaosF.Proofs
