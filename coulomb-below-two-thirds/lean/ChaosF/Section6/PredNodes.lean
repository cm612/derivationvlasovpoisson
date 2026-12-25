module

public import ChaosF.Section6.Proofs.FrozenMean
public import ChaosF.Section6.Proofs.RestoreProduct
public import ChaosF.Section6.Proofs.InitialSum
public import ChaosF.Section6.Proofs.CoarseTests
public import ChaosF.Section6.Proofs.FrozenSecond
public import ChaosF.Section6.Proofs.ProbeProduct
public import ChaosF.Section6.Proofs.PriceTotal
public import ChaosF.Section6.Proofs.CanonShift
public import ChaosF.Section6.Proofs.CandWeight
public import ChaosF.Section6.Proofs.Guards
public import ChaosF.Section6.Proofs.OffsetsToProduct
public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Section6.Proofs.XvalCap
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.Matching
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.Fixed2
public import ChaosF.Section6.Proofs.Fixed
public import ChaosF.Section6.PredDefs
public import ChaosF.Section6.Proofs.StagedSum

/-! # Part F, Section 6: the nodes of the predictor lemma `new:predlemma` (L5333-5925)

Route.  `staged_sum` is the abstract restoration in stages (L5838-5925).  `offset_density` and `offsets_to_product` treat the offsets; `coarse_tests` are the tests on the coarse marks;
`guards` and `not_candidate` are deterministic.  For a matching of selected candidates the variables `Z_e^C` (`Pred.Xval`) satisfy the hypotheses of `staged_sum` by `xval_measurable`,
`xval_cap`, `frozen_mean`, `frozen_second`, `restore_step`, `restore_product`; `matching_sum` applies it; `initial_sum` is the lemma for the canonical list of the array itself.

`Λ` is always `C L^m`.  The launch time is any `s ∈ [α, θ]`, and the pair integrals are over any `[t₁, t₂] ⊆ [s, θ]`.  The laws of the offsets live on the unit ball; `glue` projects to it, so that all bounds hold for all `ω`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S6

/-! ## The abstract lemma -/

/-- **Restoration in stages** (L5838-5925).  `X C ω e` is the variable of the edge `e` when only the other edges of the class `C` are frozen.
Proof: classes are bisected `M` times so that the total price is at least halved each time; at each level the increments in a class are independent given the positions outside it, Bernstein; at the last
level the product bound and `exp x ≤ 1 + 2x` on `[0,1]`. -/
theorem staged_sum {n : ℕ} {Ω : Fin n → Type*} [∀ e, MeasurableSpace (Ω e)] (μ : ∀ e, Measure (Ω e)) [∀ e, IsProbabilityMeasure (μ e)]
    (X : Finset (Fin n) → (∀ e, Ω e) → Fin n → ℝ) (hX : ∀ C e, Measurable fun ω => X C ω e)
    (hind : ∀ C, ∀ e ∈ C, ∀ ω ω' : ∀ e, Ω e, (∀ d, d = e ∨ d ∉ C → ω d = ω' d) → X C ω e = X C ω' e)
    (v : ℝ) (hv : 0 < v) (hcap : ∀ C ω e, |X C ω e| ≤ v)
    (m : Fin n → ℝ) (hmean : ∀ C, ∀ e ∈ C, ∀ ω, |∫ x, X C (Function.update ω e x) e ∂(μ e)| ≤ m e)
    (sq : Fin n → ℝ) (hsq : ∀ e ω, ∫ x, X Finset.univ (Function.update ω e x) e ^ 2 ∂(μ e) ≤ sq e)
    (w : Fin n → Fin n → ℝ) (hw : ∀ e d, 0 ≤ w e d)
    (hstep : ∀ C P, C ⊆ P → ∀ e ∈ C, ∀ ω, ∫ x, |X C (Function.update ω e x) e - X P (Function.update ω e x) e| ∂(μ e) ≤ ∑ d ∈ P.erase e, w e d)
    (hprod : ∀ (κ : Fin n → ℕ) (S : Finset (Fin n)), ∫ ω, ∏ e ∈ S, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi μ) ≤
      ∏ e ∈ S, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w e d)
    (W : ℝ) (hW : ∑ e, ∑ d ∈ Finset.univ.erase e, w e d ≤ W) (M : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    Measure.pi μ {ω | (2 * M + 1) * ∑ e, m e + 10 * (Real.sqrt (t * ∑ e, sq e) + M * Real.sqrt (t * v * W) + 2 ^ M * v * t + W / 2 ^ M) < |∑ e, X {e} ω e|} ≤
      ENNReal.ofReal (2 ^ (M + 3) * Real.exp (-t)) := by
  exact staged_sum_proof μ X hX hind v hv hcap m hmean sq hsq w hw hstep hprod W hW M t ht

/-! ## The fixed data -/

/-- The fixed cutoffs exist. -/
theorem exists_prof : ∃ P : Prof, P.Ok :=
  ChaosF.Proofs.exists_prof_proof

/-- The truncation `K_R` exists, with constants independent of `R`. -/
theorem exists_trunc : ∃ B : ℕ → ℝ, ∀ R : ℝ, 0 < R → ∃ KR : Pos → Pos, IsTrunc B R KR :=
  ChaosF.Proofs.exists_trunc_proof

/-! ## Offsets -/

/-- **The conditional densities of the offsets** (L5381-5404): the coarse density is positive, bounded with exponential velocity tails, and the density of `ξ` given the coarse mark is `ψ (1 + O(R))`. -/
theorem offset_density (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      IsProbabilityMeasure (F.hatLaw N s) ∧ (∀ z, IsProbabilityMeasure (F.offLaw N s z)) ∧ (∀ z, F.offLaw N s z {ξ | 1 < ‖ξ‖} = 0) ∧
      ∀ z, 0 < F.hatDens N s z ∧ F.hatDens N s z ≤ C * Real.exp (-cf * ‖z.2‖) ∧ |F.hatDens N s z - F.E.f s z| ≤ C * scRf N * F.E.f s z ∧
        ∀ ξ, |F.offDens N s z ξ - P.ψ ξ| ≤ C * scRf N * P.ψ ξ :=
  ChaosF.Proofs.offset_density_proof P hP Bs T pad Cf cf

/-- **From coarse marks and offsets to the array** (L5375-5384): the array `\hat x_i - R ξ_i` has the product law at `s`. -/
theorem offsets_to_product (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ a : ℝ, ∀ Q : Config N → (Fin N → Pos) → Prop, F.OffGood N s a Q →
      ∀ Q' : Config N → Prop, (∀ Zh ξ, (∀ l, ‖ξ l‖ ≤ 1) → Q Zh ξ → Q' (shift Zh ξ)) → (MeasurableSet {Z | Q' Z}) → SampleGood a 2 (productLaw F.E.f s N) {Z | Q' Z} :=
  ChaosF.Proofs.offsets_to_product_proof P hP Bs T pad Cf cf

/-! ## The tests on the coarse marks -/

/-- **The coarse tests** (L5437-5640), for the coarse marks and also for the array itself: off a small probability the canonical list for the radius `A R` misses `≤ Λ p` labels, and it has a sublist, closed in the
coarse graph and missing `≤ Λ p` labels, with bounded rows, small displacements by the far force and the three sums. -/
theorem coarse_tests (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ μ : Measure Phase, μ = F.hatLaw N s ∨ μ = RepulsiveChaos.markLaw F.E.f s → ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Zh ∈ G,
        ((F.canon s Zh A m₁)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S :=
  ChaosF.Proofs.coarse_tests_proof P hP Bs T pad Cf cf A hA

/-! ## Deterministic consequences for all offsets -/

/-- **The guards** (L5641-5705).  For all offsets in the unit ball and any partner: the predictor is not clipped, the multiplier is one, and the position and velocity corrections are `≤ R N^{-ζ}`, `≤ R N^{-ζ}/τ`. -/
theorem guards (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F.Selected s Zh i j → ∀ ξ : Fin N → Pos, (∀ l, ‖ξ l‖ ≤ 1) → let Z := shift Zh ξ
        F.den s Z i j = 1 ∧ F.mult s Z i j = 1 ∧ ∀ t ∈ Icc s F.θ, ‖(F.corr s Z i j t).1‖ ≤ scRf N * gz (-1) N ∧ ‖(F.corr s Z i j t).2‖ ≤ scRf N * gz (-1) N / scTau N :=
  ChaosF.Proofs.guards_proof P hP Bs T pad Cf cf A hA C m

/-- A pair of the list which is not a candidate for the coarse marks has integral zero for all offsets (the predictors are within `R N^{-ζ}` of the Vlasov paths by the clipping), and the cap `|work| ≲ q/ε` holds for every array and every pair
which is at distance `≤ A R` only at speed `≥ b` (L5744-5752); here for all pairs. -/
theorem not_candidate (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Z : Config N) (i j : Fin N), i ≠ j →
      ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → |F.work s Z (Icc t₁ t₂) i j| ≤ C * sStar2 F.E N ∧
        ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z = shift Zh ξ → ¬ F.Cand s Zh A (Icc F.α F.θ) i j → F.work s Z (Icc t₁ t₂) i j = 0 :=
  ChaosF.Proofs.not_candidate_proof P hP Bs T pad Cf cf A hA

/-- **The positive tuple test `new:probe`** (L6564-6620), conditional on the coarse marks, for clipped predictors and arbitrary coarse arrays: for disjoint pairs of relative speed `≥ b/2`, one dyadic radius `z_e ∈ [ε, ρ]` for each, the normalised
durations of the predictor visits to `κ₀ z_e` have a joint expectation bounded by the product of `C (z_e/R)² 1(coarse visit to A R)`.  The clipped predictor has aggregate derivative `O(N^{-ζ})` for every array
(L6010-6020), so the change of variables of `new:product` needs no test on the rows. -/
theorem probe_product (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A κ₀ : ℝ) (hA : 20 ≤ A) (hκ : 0 < κ₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N), IsMatching M →
      (∀ e, scBf N / 2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) → ∀ z : Fin n → ℝ, (∀ e, z e ∈ Icc (F.E.ε N) (scRho N)) → ∀ (ξ : Fin N → Pos) (S₁ : Finset (Fin n)),
        ∫⁻ ω, ∏ e ∈ S₁, ENNReal.ofReal (‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ / z e) *
            volume {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh (glue M ξ ω)) (M e).1 (M e).2 t).1‖ ≤ κ₀ * z e} ∂(Measure.pi (F.pairLaw s Zh M)) ≤
          ∏ e ∈ S₁, if ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ A * scRf N then ENNReal.ofReal (C * (z e / scRf N) ^ 2) else 0 :=
  ChaosF.Proofs.probe_product_proof P hP Bs T pad Cf cf A κ₀ hA hκ

/-- A candidate has a weight comparable to the maximal one: the visit is within `A R` and the weight is computed at the radius `(A+1) R` on the full horizon. -/
theorem cand_weight (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (i j : Fin N), F.Cand s Zh A (Icc F.α F.θ) i j →
      ‖(Zh i).2‖ ≤ logScale N ^ 2 → ‖(Zh j).2‖ ≤ logScale N ^ 2 → jStar N ≤ C * logScale N ^ 2 * F.Jw s Zh (A + 1) (F.hor N) i j :=
  ChaosF.Proofs.cand_weight_proof P hP Bs T pad Cf cf A hA

/-- The canonical lists decrease with the radius, also between an array and a shift of it by at most `R` (the graph at the radius `A + 4` contains the graph of the shifted array at the radius `A`). -/
theorem canon_shift (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (m₁ : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) →
      F.canon s Zh (A + 4) m₁ ⊆ F.canon s Zh A m₁ ∧ F.canon s Zh (A + 4) m₁ ⊆ F.canon s (shift Zh ξ) A m₁ ∧ F.canon s (shift Zh ξ) (A + 4) m₁ ⊆ F.canon s Zh A m₁ :=
  ChaosF.Proofs.canon_shift_proof P hP Bs T pad Cf cf A hA m₁

/-! ## The variables `Z_e^C` of a matching -/

/-- The cap, and the dependence on the positions outside the class: `Z_e^C` does not depend on `ω_d`, `d ∈ C`, `d ≠ e`. -/
theorem xval_cap_ind (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N), IsMatching M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n), e ∈ C₁ → (∀ ω, |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω e| ≤ C * sStar2 F.E N) ∧
        ∀ ω ω' : Fin n → Pos × Pos, ω e = ω' e → (∀ d, d ∉ C₁ → ω d = ω' d) → F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω e = F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω' e :=
  ChaosF.Proofs.xval_cap_ind_proof P hP Bs T pad Cf cf A hA

/-- The total price of a matching, from `Coarse.sumC`. -/
theorem price_total (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M →
        ∑ e, ∑ d ∈ Finset.univ.erase e, F.price s A Zh M e d ≤ C' * logScale N ^ m * (scRf N / scRho N) * (N * scTau N * scRho N * (scTau N ^ 2 * ff N) + likelihoodScale N * jStar N) :=
  ChaosF.S6.price_total_proof P hP Bs T pad Cf cf A hA C m

theorem xval_measurable (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (F : Pred) (N : ℕ) (s : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₁ ≤ t₂) (h₃ : t₂ ≤ F.θ) :
    (∀ i j : Fin N, Measurable fun Z : Config N => F.mult s Z i j * F.work s Z (Icc t₁ t₂) i j) ∧
    ∀ (Zh : Config N) (ξ : Fin N → Pos) (n : ℕ) (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n), Measurable fun ω => F.Xval s Zh (Icc t₁ t₂) M ξ C ω e :=
  ChaosF.Proofs.xval_measurable_proof P hP Bs T pad Cf cf F N s h t₁ t₂ h₁ h₂ h₃

/-- **The conditional mean** (L5753-5815): Taylor approximation of the frozen position map by a map with eight bounded derivatives on the scale `R`, and the eight vanishing moments of the fine force. -/
theorem frozen_mean (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        |∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw s Zh M e)| ≤ C' * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2 * ((scRho N / scRf N) ^ 8 + scRf N / scBf N) :=
  ChaosF.S6.frozen_mean_proof P hP Bs T pad Cf cf A hA C m

/-- **The conditional second moment** (L5816-5823). -/
theorem frozen_second (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos),
        ∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) ≤ C' * logScale N * (charge N / scRho N) * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2 :=
  ChaosF.S6.frozen_second_proof P hP Bs T pad Cf cf A hA C m

/-- **The price of a change of class** (L5824-5836): for nested classes, conditionally on all the other positions. -/
theorem restore_step (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        ∫ x, |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e - F.Xval s Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤
          ∑ d ∈ C₂.erase e, C' * logScale N * F.price s A Zh M e d :=
  ChaosF.S6.restore_step_proof P hP Bs T pad Cf cf A hA C m

/-- **`new:product`** (L5765-5823): one offset per pair is integrated, at arbitrary times `t_e`; the joint density of the differences is `≤ (C R^{-3})^{|S₁|}` by diagonal dominance (`near_identity_pushforward`), and the
translation majorants of the shells are those of `shell_translation_majorant`. -/
theorem restore_product (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (κ : Fin n → ℕ) (S₁ : Finset (Fin n)),
        ∫ ω, ∏ e ∈ S₁, |F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e - F.Xval s Zh (Icc t₁ t₂) M ξ (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw s Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, C' * logScale N * F.price s A Zh M e d :=
  ChaosF.S6.restore_product_proof P hP Bs T pad Cf cf A hA C m

/-! ## The lemma -/

/-- **One matching** (L5838-5925): given good coarse marks, for each value of the offsets off the matching, the sum over the matching is `≪ p τ` off a small probability for the offsets of the matching. -/
theorem matching_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ ξ : Fin N → Pos,
        Measure.pi (F.pairLaw s Zh M) {ω | (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) < |∑ e, F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) :=
  ChaosF.S6.matching_sum_proof P hP Bs T pad Cf cf A hA C m a ha (offset_density P hP Bs T pad Cf cf) (xval_cap_ind P hP Bs T pad Cf cf A hA) (price_total P hP Bs T pad Cf cf A hA C m) (xval_measurable P hP Bs T pad Cf cf) (frozen_mean P hP Bs T pad Cf cf A hA C m) (frozen_second P hP Bs T pad Cf cf A hA C m) (restore_step P hP Bs T pad Cf cf A hA C m) (restore_product P hP Bs T pad Cf cf A hA C m)

/-- **Lemma `new:predlemma`** for the canonical list of the array itself: under the product law at the launch time, the predictor sum over the canonical list, without marker, is `≪ p τ`.
`matching_sum` and `coarse_tests` are applied at the radius `A + 4` (`canon_shift`).  Greedy colouring of the candidates of the coarse list into `≤ Λ` matchings.  The candidates which are not selected are paid in absolute value (L9889-9893): `probe_product` on each shell gives products of
`Λ J_e` (`cand_weight`), whose sum is `≪ p τ` by `Coarse.sumB`, and the exponential moment at the cap `q/ε` costs `Λ p q/ε`.  Exchanging the canonical list of the array and the coarse list costs `Λ p` labels at `≤ Λ q/ε` each, and `q/ε ≪ τ`. -/
theorem initial_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      SampleGood a 1 (productLaw F.E.f s N) {Z | |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (F.canon s Z A m₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N)} :=
  ChaosF.Proofs.initial_sum_proof P hP Bs T pad Cf cf A hA (fun C m a ha => matching_sum P hP Bs T pad Cf cf (A+4) (by linarith) C m a ha)

end S6

end ChaosF
