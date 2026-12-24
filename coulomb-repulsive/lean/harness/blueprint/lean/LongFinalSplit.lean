import RepulsiveChaos.Long.Affine

/-!
# Split of `long_passage_bound` (paper, end of the subsection "The change of gradient")

Route.  Trim the frames (`trim_frame_budget_select`; error `C ℓ k² ≤ C ℓ J²`, `k ≤ J` by `stressJReal_ge_k`), remove the passages which are not clean
(`long_discard_budget`), take a family of centres (`finite_centre_chains`) with `ObservationLower` (`long_chord_lower`, constant `c`), bound the clean passages by
`passage_affine_bound` + `passage_direction_bound`, regroup the centres (each centre belongs to one passage, LF3) and sum: angle costs by `long_angle_bound`,
affine costs by LF2.  LF1 is the paper's bound `U n_G ≲ √(k/ℓ)`: `ℓ U² n_G ≤ C η` (`group_mass_facts`) and `U ≥ ½ √(η/(kℓ))` (`tent_height_facts`).
-/

namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (LF1) `ℓ U n_G ≤ C √(ℓ k)`.  From `group_mass_facts` (second clause: `ℓ U² n_G ≤ C η`) and the lower bound `½ √(η/(k ℓ)) ≤ U` at the centre which defines the group
(`tent_height_facts`, `heightIndex`; the lower bound of `U` is inside the proof of `group_unit_ge_one`, `Long/Affine/Kappa.lean`): divide by `U`: `ℓ U n_G ≤ C η/U ≤ 2 C √(η k ℓ)`, `η ≤ 1`. -/
theorem group_unit_card_bound (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ell p H * heightUnit K.scale * (groupLabels p a H s fam K).card ≤ C * Real.sqrt (ell p H * p.k) := by
  sorry

/-- (LF2) Sum of the affine costs of all the centres.  Regroup the centres by `K = centreKey` (`Finset.sum_fiberwise_of_maps_to`), exchange with the sum over the frames;
inside a group each label is anchor or companion of at most `4 n_G` centres (`group_incidence_assembly`), so
`∑_{q ∈ K} (cost anchor + cost companion) ≤ 4 n_G groupCost K` (costs `≥ 0`, `groupChi ≥ 0` by `groupChi_nonneg_w`); LF1 for `ℓ U n_G`; then `∑_K = ∑_j ∑_{K.scale = j}`,
`group_cost_sum` (`≤ C L J` per scale) and `scale_count` (`≤ C L` scales): total `≤ C L² √(ℓ k) J ≤ C L² √ℓ J^{3/2}` (`k ≤ J`). -/
theorem affine_cost_total (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    ∀ (tests : FrameTests d), tests.Valid → (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      ell p H * ∑ q, ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
        (heightUnit (centreKey p a H s (fam.centre q)).scale *
          (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion)) ≤
        C * (logScale p.N)^(2:ℝ) * (Real.sqrt (ell p H) * (stressJReal p a s)^(3/2:ℝ)) := by
  sorry

/-- (LF3) Regrouping: every centre belongs to exactly one triple `(i,j,e)`, so the sum over the passages of the sums over their centres is at most the sum over all centres.
(`tsum` over `e` of a finite sum: `ENNReal.tsum_finsetSum_comm`-type exchange, `tsum_ite_eq`; pure algebra in `ℝ≥0∞`.) -/
theorem centres_regroup {n : ℕ} (fam : CentreFamily n) (X : Fin fam.count → ℝ≥0∞) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
      (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q) ≤ ∑ q, X q := by
  sorry

/-- (LF4) The clean long passages, for trimmed tests.  Pointwise `passage_affine_bound` + `passage_direction_bound` (for passages which are retained, long, clean), `ENNReal.ofReal` of a finite sum
of nonnegative terms, LF3, then `long_angle_bound` and LF2.  The family and `c`: `finite_centre_chains`, `long_chord_lower`. -/
theorem clean_long_budget (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) → LongData p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid → (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    levelBudget p a P H s rho tests (fun i j e => longPassage p a H s i e ∧ cleanLong p a H s i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*(Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ))) := by
  sorry

/-- (LF5) Splitting of the long passages: `levelBudget` of a selection is at most the sum over the clean and the not clean ones (pointwise, `tsum_add`, `Finset.sum_add_distrib`). -/
theorem levelBudget_split {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H s rho : ℝ)
    (tests : FrameTests d) (s₁ s₂ : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho tests s₁ ≤
      levelBudget p a P H s rho tests (fun i j e => s₁ i j e ∧ s₂ i j e) +
        levelBudget p a P H s rho tests (fun i j e => s₁ i j e ∧ ¬ s₂ i j e) := by
  sorry

/-- (LF6) The library statement, proved from LF4, LF5, `trim_frame_budget_select` (`C ℓ k² ≤ C ℓ J²`), `long_discard_budget` for the trimmed tests.  Final `A = max` of the exponents, `L ≥ 1`. -/
theorem long_passage_bound_proof (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        (Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ)+ell p H*(stressJReal p a s)^2)) := by
  sorry

end RepulsiveChaos.LongFinal
