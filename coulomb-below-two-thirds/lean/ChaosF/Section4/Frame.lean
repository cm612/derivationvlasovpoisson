module

public import ChaosF.Section4.Proofs.FrameOmitFinal
public import ChaosF.Section9.OmittedNodes
public import ChaosF.Section9.Proofs.MacC
public import ChaosF.Section9.LongNodes
public import ChaosF.Section5.MidNodes
public import ChaosF.Section5.Proofs.MidFrameRoot
public import ChaosF.Section4.Proofs.FrameFineFinal
public import ChaosF.Section4.Proofs.FrameFineLocalFromNodes
public import ChaosF.Section6.RestartNodes
public import ChaosF.Section4.Proofs.FrameStepFinal
public import ChaosF.Section3.Mixed
public import ChaosF.Section4.Proofs.RunFinal
public import ChaosF.Section4.Proofs.FrameNearWork
public import ChaosF.Section4.Proofs.FrameStopRemoved
public import ChaosF.Section4.Proofs.FrameSmoothScale
public import ChaosF.Section4.Proofs.FrameOuterWork
public import ChaosF.Section4.Proofs.FrameOuterTest
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section4.Proofs.ContactCountFinal
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.TestedProb
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.StepDefs
public import ChaosF.Section4.StepNodes

/-! # Part F, Sections 4 to 9: the assembly (nodes F-H1 to F-H12)

The chain is: `run_exists` (Section 3), `contact_lists` and `contact_count` (Section 4), `step_comparison` (Section 4), `mid_step` (Section 5), `fine_work` (Sections 6 to 8),
`macro_score`, `omitted_work` (Section 9), `near_work` = `main`, `outer_work` = `outer`, `stop_removed`.
Constants: `Λ` is always `C L^m`; the constants of the lists are chosen before those (`C'`, `m'`) of the sublists for which the estimates are used, so that lists can be intersected.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

/-! ## Tested events -/

/-- Two tested statements hold together (with one more power of `N` tests). -/
theorem Tested.and {N : ℕ} (hN : 2 ≤ N) {E : Env} {a a' : ℝ} (ha : a + 1 ≤ a') {mt mt' : ℕ} {Q Q' : (ℝ → Config N) → ℝ → Prop} (h : Tested E a' mt Q) (h' : Tested E a' mt' Q')
    (hp : 1 ≤ likelihoodScale N) : Tested E a (max mt mt' + 1) (fun Z te => Q Z te ∧ Q' Z te) :=
  ChaosF.Proofs.tested_and_proof hN ha h h' hp

/-- A tested statement holds for the Newton flow at all observation times up to the stop, outside a small probability. -/
theorem Tested.prob (pad Cf cf B a : ℝ) (hB : 0 < B) (ha : B + 1 ≤ a) (mt : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : (ℝ → Config N) → ℝ → Prop, Tested E a mt Q →
      productLaw E.f 0 N {Z₀ | ∃ te ∈ obsMesh E.T N, te ≤ General.stopTime (E.K N) E.f E.T (B * likelihoodScale N) Z₀ ∧ ¬ Q (fun t => particleFlow E.ζ E.β t Z₀) te} ≤
        ENNReal.ofReal (Real.exp (-(a - B - 1 / 2) * likelihoodScale N)) :=
  ChaosF.Proofs.tested_prob_proof pad Cf cf B a hB ha mt

/-- The lengths of the partition. -/
theorem partition_lengths (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ nOuter T N ∧ 1 ≤ nInner T N ∧ 1 ≤ nAvg T N ∧
      blockLen T N ∈ Icc (scBigH N / 2) (scBigH N) ∧ outerLen T N ∈ Icc (sch1 N / 2) (sch1 N) ∧ innerLen T N ∈ Icc (scH N / 2) (scH N) ∧ avgLen T N ∈ Icc (scTau N / 2) (scTau N) ∧
      blockLen T N = nOuter T N * outerLen T N ∧ outerLen T N = nInner T N * innerLen T N :=
  ChaosF.Proofs.partition_lengths_proof T hT

/-- The smooth force `\widetilde K_ρ` exists for large `N` (when `ε ≤ ρ/2`), with uniform constants. -/
theorem smoothed_exists (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∃ (Bs : ℕ → ℝ) (N₀ : ℕ), ∀ β, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∃ Kt : Pos → Pos, IsSmoothed Bs (coreForce ζ (coreRadius β N)) (scRho N) Kt :=
  ChaosF.Proofs.frame_smoothed_exists_proof ζ hζ

/-! ## Section 3 on all blocks -/

/-- **Section 3**: on all blocks there are omitted sets and histories with the conclusions of Section 3. -/
theorem run_exists (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ r : RunConst, r.Pos ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∃ R : Run N, R.Valid E Z te pad Cf cf r :=
  ChaosF.Proofs.run_exists_of ζ hζ T pad Cf cf a ha (fun m₀ m₁ => S3.block_conclusion ζ hζ T pad Cf cf m₀ m₁)

/-! ## Section 4 -/

/-- **Lemma `C:contact`** (L3166-3350), with the sharpened number of omissions (L3466-3474): 1. the position errors of all regular labels and the regular components;
2. the physical components meeting `𝓤`; 3. the retained list. -/
theorem contact_lists (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let I := R.inner E Z te j
        let Λ := C * logScale N ^ m
        (∀ i, i ∉ I.J → ∀ u ∈ Icc I.a I.b, ∀ back, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ Step.regErr C N ∧
          ‖(Z u i).1 - ((Z (I.from' back) i).1 + (u - I.from' back) • (Z (I.from' back) i).2)‖ ≤ Step.regErr C N) ∧
        (∃ Ex : Finset (Fin N), (Ex.card : ℝ) ≤ Λ * likelihoodScale N ∧ ∀ i, i ∉ I.J → i ∉ Ex →
          (I.regComp Z i).card ≤ m₁ ∧ ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2) ∧
        ((I.touched Z).card : ℝ) ≤ Λ * pPlus (scH N) N ∧
        ∃ S : Finset (Fin N), I.IsContactList E Z (Step.regErr C N) Λ m₁ S :=
  ChaosF.Proofs.contact_lists_proof T pad Cf cf a ha r hr Work.signed_scalar_unif

/-- **`ag:count`** (L3352-3464): the number of labels of the physical components meeting `𝓤`, summed over the inner steps of a block. -/
theorem contact_count (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ l < nSteps (blockLen T N) te,
        ∑ j ∈ (Finset.range (nSteps (innerLen T N) te)).filter (fun j => j / (nOuter T N * nInner T N) = l), (((R.inner E Z te j).touched Z).card : ℝ) ≤
          C * logScale N ^ m * (likelihoodScale N * (1 + scBigH N / hc' N)) :=
  ChaosF.Proofs.contact_count_proof T pad Cf cf a ha r hr Work.signed_scalar_unif Work.fixed_bounds_unif

/-- **Lemma `S:step`** (L3498-4169), in both directions. -/
theorem step_comparison (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let I := R.inner E Z te j
        ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ back,
          (∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * logScale N ^ m * scH N) ∧
          ∑ i ∈ S, I.err E Z back i ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) ∧
          ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
            |I.work E (nearK E χ N) S' Z - I.work E (nearK E χ N) S' (I.ref E Z back)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  Proofs.frame_step_comparison_proof χ hχ T pad Cf cf a ha r hr contact_lists S4.inner_lists S4.force_difference_sum S4.work_to_signed S4.signed_to_triple S4.triple_sum_test

/-! ## Section 5 -/

/-- **Section 5**: the averaged force.  The sums `𝒫_t` over a canonical list, defined by the configuration at `t` alone, are small, and on each inner step the reference work of `K^mid` is
`𝒫_a - 𝒫_b` up to `≪ p h`.  (The exchange of
`O_L(p_+)` labels costs `ŝ² + τ R₁ ≪ h/μ_+` per label, `ŝ² = q/ρ`, L4259-4284.) -/
theorem mid_step (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∃ canon : ℝ → Config N → Finset (Fin N),
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          let Pr := fun t => pairSum (canon t (Z t)) (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) (Z t)
          |Pr 0| ≤ (N : ℝ) ^ (-c) * likelihoodScale N ∧ |Pr te| ≤ (N : ℝ) ^ (-c) * likelihoodScale N ∧
          ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
            ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
              |I.work E (midK χ Kt N) S' (I.ref E Z false) - (Pr I.a - Pr I.b)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  Proofs.frame_mid_step_proof χ hχ Bs T pad Cf cf a ha r hr S5.canon_lists S5.mid_endpoint S5.mid_transport contact_lists

/-! ## Sections 6 to 8 -/

/-- **Lemma `new:sum`** (Sections 6 to 8, L5333-9907): on each averaging interval the reference works of the fine force on the inner steps sum to `≪ p τ`. -/
theorem fine_work (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          ∃ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C * logScale N ^ m) m₁ (S j)) ∧
            ∀ S' : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, S' j ⊆ S j ∧ (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S' j)) →
              ∀ g : ℕ, |∑ j ∈ (Finset.range (nSteps (innerLen T N) te)).filter (fun j => j / (nAvg T N * nInner T N) = g),
                (R.inner E Z te j).work E (fineK E Kt N) (S' j) ((R.inner E Z te j).ref E Z false)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) :=
  Proofs.frame_fine_work_of_restarts Bs T pad Cf cf a ha r hr (Proofs.frame_fine_local_of_nodes S6.marker_outer S6.marker_inner S6.outer_restart S6.inner_restart S6.current_step S6.initial_sum) contact_count

/-! ## Section 9 -/

/-- **`macro:score`** (L9911-11178): on intervals of length about `N^{-0.160558}` the score work inside the fixed sets of the blocks is `≪ p` times the length. -/
theorem macro_score (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∀ g : ℕ, |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / ⌈powScale (-160558) N / blockLen T N⌉₊ = g), R.scoreWork E Z te l| ≤
          (N : ℝ) ^ (-c) * (likelihoodScale N * powScale (-160558) N) :=
  Proofs.mac_macro_score S9.ready_tested S9.exists_long_history S9.long_conclusion S9.long_score S9.long_compare ζ hζ T pad Cf cf a ha r hr

/-- **Work on the omitted labels** (L11180-11272): the pairs with an endpoint outside the lists contribute `≪ p`; and `eq:omittedabs`. -/
theorem omitted_work (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∃ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C * logScale N ^ m) m₁ (S j)) ∧
          ∀ S' : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, S' j ⊆ S j ∧ (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S' j)) →
            |(∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)) - ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (R.inner E Z te j).work E (nearK E χ N) (S' j) Z| ≤
              (N : ℝ) ^ (-c) * likelihoodScale N ∧
            ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
              ∫ u in I.a..I.b, ∑ i ∈ (S' j)ᶜ, ∑ i' ∈ (S' j)ᶜ.filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < I.d ∧ ¬ (i ∈ I.J ∧ i' ∈ I.J)),
                charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖ * min 1 (‖(Z u i).1 - (Z u i').1‖ + ‖(Z u i).2 - (Z u i').2‖)) ≤ (N : ℝ) ^ (-c) * likelihoodScale N :=
  Proofs.frame_omitted_work_proof contact_lists S9.near_projections S9.far_rows
    S9.mixed_pairs S9.regular_pairs S9.inner_pairs ζ hζ χ hχ T pad Cf cf a ha r hr

/-- **`main`** (L11274-11310): `|∫_0^t Q_u(K^R) du| ≪ p`. -/
theorem near_work (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => |∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)| ≤ (N : ℝ) ^ (-c) * likelihoodScale N :=
  ChaosF.Proofs.frame_near_work_proof
    (fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha)
    (fun χ hχ T pad Cf cf a ha r hr => step_comparison χ hχ T pad Cf cf a ha r hr)
    (fun χ hχ Bs T pad Cf cf a ha r hr => mid_step χ hχ Bs T pad Cf cf a ha r hr)
    (fun Bs T pad Cf cf a ha r hr => fine_work Bs T pad Cf cf a ha r hr)
    (fun ζ hζ χ hχ T pad Cf cf a ha r hr => omitted_work ζ hζ χ hχ T pad Cf cf a ha r hr)
    ζ hζ χ hχ T pad Cf cf a ha

/-- **The force above `R`, at a fixed time** (L4173-4180): `|Q_t(K_ε - K^R)| ≤ C a p` with confidence `a ≥ 1`, `C` independent of `a`. -/
theorem outer_test (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      productLaw E.f t N {Z | C * a * likelihoodScale N < |scoreSumS E.s E.f (fun x => E.K N x - nearK E χ N x) t Z|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) :=
  ChaosF.Proofs.frame_outer_test_proof χ hχ T pad Cf cf

/-- **`outer`** (L4180-4187): the time integral, with a constant independent of `B` in front of the last integral. -/
theorem outer_work (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw E.f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (E.K N) E.f T (B * likelihoodScale N) Z₀),
          (N : ℝ) ^ (-c) * likelihoodScale N + C * (∫ u in (0 : ℝ)..t, (likelihoodScale N + max 0 (likelihood E.ζ E.β E.f u Z₀))) <
            |∫ u in (0 : ℝ)..t, scoreSumS E.s E.f (fun x => E.K N x - nearK E χ N x) u (particleFlow E.ζ E.β u Z₀)|} ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N)) :=
  ChaosF.Proofs.frame_outer_work_proof χ hχ T pad Cf cf

/-- **Removal of the stop** (L11312-11326): the second claim of the main theorem for large `N`. -/
theorem stop_removed (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf : ℝ) (hT : 0 < T) (hpad : 0 < pad) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw f 0 N (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N)) :=
  ChaosF.Proofs.frame_stop_removed_proof
    (fun ζ hζ χ hχ T pad Cf cf a ha => near_work ζ hζ χ hχ T pad Cf cf a ha)
    (fun χ hχ T pad Cf cf => outer_work χ hχ T pad Cf cf) ζ hζ β hβ T pad Cf cf hT hpad

end ChaosF
