module

public import ChaosF.Section7.Proofs.OutOFinal
public import ChaosF.Section7.Proofs.HatTestsFinal

public import ChaosF.Section6.Proofs.CurrentSignedFromNodes
public import ChaosF.Section7.Proofs.PincFinal
public import ChaosF.Section7.Proofs.CurReceiverRoot
public import ChaosF.Section7.Proofs.QDerivativeFinal
public import ChaosF.Section7.Proofs.CurShiftFinal
public import ChaosF.Section7.Proofs.SignedIncrReceiverFinal
public import ChaosF.Section7.Proofs.SignedIncrRestoreProof
public import ChaosF.Section7.Proofs.HatErrStmt
public import ChaosF.Section7.Proofs.PdoOuter
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section7.ArrayNodes
public import ChaosF.Section7.OuterNodes
public import ChaosF.Section7.PathNodes
public import ChaosF.Section7.Proofs.PdtInner
public import ChaosF.Section7.Proofs.SufOuter
public import ChaosF.Section7.Proofs.ErsB
public import ChaosF.Section7.Proofs.SignedIncrFinal
public import ChaosF.Section7.Proofs.CurSlowRoot
public import ChaosF.Section7.Proofs.CurCapRoot
public import ChaosF.Section7.Proofs.MkrCase
public import ChaosF.Section7.Proofs.MkrMatchings
public import ChaosF.Section7.Proofs.MkrRestoreProd
public import ChaosF.Section7.Proofs.MkrSecond
public import ChaosF.Section7.Proofs.MkrMean
public import ChaosF.Section7.Proofs.MkrFactor
public import ChaosF.Section7.Proofs.SignedListEventsPhysical
public import ChaosF.Section7.Proofs.SignedAssembly
public import ChaosF.Section7.Proofs.CurProjectionEnv
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section7.Proofs.MarkerMatching
public import ChaosF.Section7.SignedDefs
public import ChaosF.Section7.OuterRestartDefs
public import ChaosF.Section6.CanonDefs
public import ChaosF.Section6.PredNodes

/-! # Part F, Sections 6-8: the signed sums: change of the marker (L6912-7205), outer displacement (L8414-9650), current step (L9660-9907)

In all three cases a sum over the pairs of a coarse list is split into matchings, `S6.staged_sum` is applied to the variables of a matching with the other pairs frozen at the coarse marks, and the conditional mean uses the vanishing moments of the
fine force.  The powers of `N^ζ` are those of the text.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

open S6

variable (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)

/-! ## The marker -/

/-- The factor of the pair `e` does not depend on the offsets of the other pairs of the matching: an encounter within `4R` implies adjacency in the coarse graph.  The factors are in `[0,1]` and their difference is `≤ Λ α`. -/
theorem marker_factor (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n) (ω : Fin n → Pos × Pos), let Z := shift Zh (glue M ξ ω); let Z' := shift Zh (freeze M C₁ e (glue M ξ ω))
          (∀ E ∈ ({E₁, E₂} : Set (ℝ → ℝ)), F.mark s Z' E (M e).1 (M e).2 = F.mark s Z E (M e).1 (M e).2) ∧
          |F.mark s Z E₁ (M e).1 (M e).2 - F.mark s Z E₂ (M e).1 (M e).2| ≤ C' * logScale N ^ m' * α :=
  S7.marker_factor_proof P Bs T pad Cf cf hP A hA C m

/-- **The conditional mean with a marker** (L7060-7165), for one profile: replacement of the reference path of `j` in the marker by a translation costs `(h')²`; the approximating density has eight derivatives bounded by `N^{16ζ}` in units `R`. -/
theorem marker_mean (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
          |∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw s Zh M e)| ≤ C' * logScale N ^ m' * (jStar N * (gz 16 N * (scRho N / scRf N) ^ 8 + scRf N / scBf N + h' ^ 2)) :=
  S7.marker_mean_proof P Bs T pad Cf cf hP A hA C m

/-- **The conditional second moment** (L7166-7180), and the cap `Λ α q/ε` for one pair (the factors differ by at most `Λ α`). -/
theorem marker_second (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos),
          ∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) ≤ C' * logScale N ^ m' * (α ^ 2 * (charge N ^ 2 / scRf N ^ 2)) ∧
          ∀ C₁ : Finset (Fin n), |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ ω e| ≤ C' * logScale N ^ m' * (α * sStar2 F.E N) :=
  S7.marker_second_proof P Bs T pad Cf cf hP A hA C m

/-- **Restoration of the other offsets** (L7181-7202): conditional price of a change of class, and the product bound. -/
theorem marker_restore (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ ξ : Fin N → Pos, let X := Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ; let w' := fun e d => C' * logScale N ^ m' * (jStar N * (scRf N / scRho N) * bpair F s Zh M e d)
          (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
            ∫ x, |X C₁ (Function.update ω e x) e - X C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤ ∑ d ∈ C₂.erase e, w' e d) ∧
          ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)), ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw s Zh M)) ≤
            ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w' e d :=
  S7.marker_restore_proof P hP Bs T pad Cf cf A hA C m

/-- **One matching** (from `staged_sum`; exponents `new:movingpowers`). -/
theorem marker_matching (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ ξ : Fin N → Pos, Measure.pi (F.pairLaw s Zh M) {ω | (N : ℝ) ^ (-c) * (likelihoodScale N * h₀) < |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) :=
  marker_matching_proof P hP Bs T pad Cf cf A hA C m a ha (offset_density P hP Bs T pad Cf cf) (xval_measurable P hP Bs T pad Cf cf) (marker_mean P Bs T pad Cf cf hP A hA C m) (marker_second P Bs T pad Cf cf hP A hA C m) (marker_restore P Bs T pad Cf cf hP A hA C m)

/-- **The matchings** (L6975-7055): off a small probability for the coarse marks, there is a coarse list such that the pairs of any sublist with a possible contribution are covered by `≤ Λ` matchings of triples with `new:other`. -/
theorem marker_matchings (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧ ∀ Zh ∈ G, ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S ∧
        ∃ K : ℕ, (K : ℝ) ≤ C * logScale N ^ m ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N) (w : ∀ r, Fin (n r) → Fin N), (∀ r, MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' (M r) (w r)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh A (Icc t₁ t₂) i j → (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
            ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i) :=
  S7.marker_matchings_proof P Bs T pad Cf cf hP A hA

/-- **The three marker estimates on one array**: `marker_outer` and `marker_inner` are the instances of this statement for the cases of `MarkCase`. -/
theorem marker_case (hP : P.Ok) : ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
    ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ → ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f s N) G ∧ ∀ Z ∈ G,
      |F.PiC A m₁ s Z E₁ (Icc t₁ t₂) - F.PiC A m₁ s Z E₂ (Icc t₁ t₂)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * h₀) :=
  S7.marker_case_proof P Bs T pad Cf cf hP
    ⟨fun A hA C m => S7.marker_mean_proof P Bs T pad Cf cf hP A hA C m, fun A hA C m => S7.marker_restore_proof P hP Bs T pad Cf cf A hA C m,
    fun A hA => S7.marker_matchings_proof P Bs T pad Cf cf hP A hA⟩

/-! ## The signed displacement on outer steps -/

variable (χ : ℝ → ℝ)

/-- **The Vlasov increment** (L8880-8900): `𝒫_i(u)(w)` and its derivatives up to order two in the launch position are `O(τ|w|)`, its derivative in `u` is `O(|w|)`. -/
theorem pinc_bound : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.Outer → ∀ (z : Phase) (w : Phase), ∀ u ∈ Icc L.I.b L.T',
    ContDiff ℝ 2 (fun x : Pos => pinc F L (x, z.2) u w) ∧ (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun x : Pos => pinc F L (x, z.2) u w) z.1‖ ≤ C * scTau N * ‖w‖) ∧
    ‖deriv (fun u => pinc F L z u w) u‖ ≤ C * ‖w‖ :=
  pinc_bound_proof P Bs T pad Cf cf

/-- **The weighted impulses on the coarse marks** (`sg:impulseweight`, L9130-9400): off a small probability for the coarse marks, the coarse list is covered by `≤ Λ` matchings with the bounds of `SignMatch` (first and second moments of `d'`, the two prices). -/
theorem sign_matchings (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧ ∀ Zh ∈ G, ∃ S ⊆ F.canon L.I.a Zh A m₁, F.Coarse L.I.a Zh A (C * logScale N ^ m) S ∧
        ∃ K : ℕ, (K : ℝ) ≤ C * logScale N ^ m ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N), (∀ r, SignMatch F L χ A (C * logScale N ^ m) Zh S (M r)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i < j → SufVisit F L A Zh i j → ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i) :=
  signed_matchings_of_list_events P Bs T pad Cf cf χ A Cl ml (signed_list_events_physical P hP Bs T pad Cf cf χ hχ A hA Cl ml (S6.coarse_tests P hP Bs T pad Cf cf A hA))

/-- **The derivatives of `Q`** (L8985-9060; `B₀ ≲_L N^{-2ζ}`, the logarithm is included in `N^{-ζ}`): where the multiplier can be positive on the offset balls, in units `R` they are bounded by `d'`, up to order two, for all freezings. -/
theorem q_derivatives (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ ξ₀ : Fin N → Pos, (∀ l, ‖ξ₀ l‖ ≤ 1) → 0 < F.mult L.I.a (shift Zh ξ₀) i j → ∀ ξ : Fin N → Pos, (∀ l, ‖ξ l‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
        dprime F L χ Zh i j ≤ C' * (gz (-1) N * (scTau N * T0 L)) ∧
        (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun x : Pos => Qhat F L χ Zh (shift Zh (Function.update ξ j x)) i j t) (ξ j)‖ ≤ C' * (dprime F L χ Zh i j + dprime F L χ Zh j i)) ∧
        scTau N * ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤ C' * (dprime F L χ Zh i j + dprime F L χ Zh j i) :=
  q_derivatives_proof P hP χ hχ Bs T pad Cf cf A hA C m Cl ml

/-- **First moment and signed mean of a frozen increment** (L9060-9128), with `D₀ = d_i' + d_j'`: the first moments of the derivative of the fine force vanish. -/
theorem incr_mean (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C * logScale N ^ m) Zh S M → ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos, let Λ := C' * logScale N ^ m'; let D₀ := dpair F L χ Zh M e
        ∫ x, |Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e) ≤ Λ * (charge N / scRf N ^ 2 * D₀) ∧
        |∫ x, Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw L.I.a Zh M e)| ≤ Λ * (charge N / scRf N ^ 2 * D₀ * (gz 4 N * (scRho N / scRf N) ^ 2 + D₀ / scRf N)) ∧
        ∫ x, Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ^ 2 ∂(F.pairLaw L.I.a Zh M e) ≤ Λ * (charge N / F.E.ε N ^ 2 * (charge N / scRf N ^ 2) * D₀ ^ 2) ∧
        ∀ ω, |Xinc F L χ Zh M ξ C₁ ω e| ≤ Λ * sStar2 F.E N :=
  ChaosF.S7.incr_mean_proof P hP Bs T pad Cf cf χ hχ A hA C m Cl ml

/-- **Restoration for the increments** (L9405-9545), with the price `w_{ed} = Λ B (N^{2ζ} c_{ed} + (R/ε)(D₀ - c_{ed}) b_{ed})`. -/
theorem incr_restore (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C * logScale N ^ m) Zh S M → ∀ ξ : Fin N → Pos, let X := Xinc F L χ Zh M ξ
        let w := fun e d => C' * logScale N ^ m' * (charge N / scRf N ^ 2 * (gz 2 N * cpair F L χ Zh M e d + scRf N / F.E.ε N * ((dpair F L χ Zh M e - cpair F L χ Zh M e d) * bpair F L.I.a Zh M e d)))
        (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
          ∫ x, |X C₁ (Function.update ω e x) e - X C₂ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e) ≤ ∑ d ∈ C₂.erase e, w e d) ∧
        ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)), ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw L.I.a Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w e d :=
  incr_restore_proof P Bs T pad Cf cf χ hP hχ A hA C m Cl ml

/-- **`sg:sum`** (L8918-8925), and the cap `O_L(s_*²)` of the increments of one label of the list (projection, L9020), for the coarse marks and the offsets: from `sign_matchings`, `incr_mean`, `incr_restore` and `staged_sum`. -/
theorem signed_sum (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ S ⊆ F.canon L.I.a (shift Zh ξ) A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (shift Zh ξ) i j| ≤ tiny L c ∧
        ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L χ Zh (shift Zh ξ) i j| ≤ C * logScale N ^ m * sStar2 F.E N :=
  signed_sum_with_receivers P Bs T pad Cf cf χ hP hχ A hA Cl ml

/-! ## The tests for the outer step error -/

/-- **`OutTests` on one array** (L8480-8890) with the actual predictors. -/
theorem out_tests (hP : P.Ok) (hχ : RadialCutoff χ) (κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ _ c S₀ S => L.Outer → RList F L back Z Λ S₀ → OutTests F L χ back Z (ypos F L back Z) κ Λ c S₀ S :=
  ChaosF.Proofs.out_o_tests P hP Bs T pad Cf cf κ a χ hχ hκ ha

/-- **Translated visits** (L9548-9580): all tests for the visits of `z^a + Q`, with the same coarse marks and offsets as in `\hat J`. -/
theorem hat_tests (hP : P.Ok) (hχ : RadialCutoff χ) (κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) → RList F L false Z (Cl * logScale N ^ ml) S₀ →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
            ArrTests F L χ false Z y κ (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S ∧ OutTests F L χ false Z y κ (Ct * logScale N ^ mt) c S₀ S := by
  exact ChaosF.Proofs.w2_hat_tests_proof P Bs T pad Cf cf χ hP hχ κ a hκ ha Cl ml Ct mt

/-- **The step error against `\hat J`** (L8760-8800), deterministic: for a regular label with the annulus condition. -/
theorem hat_error (hP : P.Ok) (hχ : RadialCutoff χ) : AlongList P Bs T pad Cf cf χ fun {N} F L Z U Λ₂ S₀ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) → ∀ i ∈ S, ∀ back, let Zs := Z (L.I.from' back)
      err F L Z U i ≤ Λ₂ * (max 0 (‖jimp F L χ (L.I.from' back) Zs i‖ - T0 L) + Drow F L back Zs i + L.I.h * scRf N + ∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E back (Zs i) (Zs l) ≤ Λ₂ * rr L), bn F L back Zs S₀ i l +
        matT F L back Zs (rr L) S₀ (dvv F L Z) i + ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) :=
  hat_error_proof P Bs T pad Cf cf χ hP hχ

/-- **`sg:error`** (L8450-8875): the propagated errors are small in the weighted norm; from `hat_error`, `OutTests`, `refined_pointwise`, `omitted_miss`, `omitted_third`. -/
theorem err_sum (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) →
      SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
        (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)) :=
  ChaosF.Proofs.ers_err_sum P Bs T pad Cf cf χ hP hχ (hat_error P Bs T pad Cf cf χ hP hχ)

/-- **Outer level**: the comparison of the translated works from `a` with the works from `b₁`. -/
theorem suffix_outer (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ _ _ Λ₂ c _ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) →
      ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
        Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c :=
  ChaosF.Proofs.sfo_suffix_outer P Bs T pad Cf cf χ (err_sum P Bs T pad Cf cf χ hP hχ) (suffix_compare P Bs T pad Cf cf χ hP hχ)

/-! ## The current step (inner level) -/

/-- **The frozen displacements** (L9700-9735), on the coarse marks: size `≤ Λ Δ_c`, derivative rows at `r_c`. -/
theorem cur_receivers (hP : P.Ok) (hχ : RadialCutoff χ) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧ ∀ Zh ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ i, i ∉ O →
        (∀ j, ∀ t ∈ Icc L.I.a L.I.b, ‖Tcur F L χ Zh i j t‖ + L.I.h * ‖deriv (Tcur F L χ Zh i j) t‖ ≤ C * logScale N ^ m * dCur L) ∧
        ∑ k ∈ Finset.univ.erase i, L.I.Bker F.E false (rCur L) (Zh i) (Zh k) ≤ C * logScale N ^ m * (charge N / rCur L ^ 3) ∧
        ∀ k, ∑ i ∈ (Finset.univ \ O).erase k, L.I.Bker F.E false (rCur L) (Zh i) (Zh k) ≤ C * logScale N ^ m * (charge N / rCur L ^ 3) :=
  ChaosF.Proofs.cur_receivers_proof P hP χ hχ Bs T pad Cf cf a ha Cl ml

/-- **From the predictor to the frozen displacement, and removal of the multiplier** (L9738-9815); only the receivers `S` avoid the sources outside `S₀` (L7633). -/
theorem cur_shift (hP : P.Ok) (hχ : RadialCutoff χ) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → ∀ S ⊆ S₀,
        (∀ i ∈ S, ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b, dPlus L.I.h N ≤ ‖(F.rel L.I.a Z i k u).1‖) → ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∑ i ∈ S \ O, ∑ j ∈ (S \ O).erase i, |F.mult L.I.a Z i j * F.work L.I.a Z (Icc L.I.a L.I.b) i j - F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j| ≤ tiny L c :=
  Proofs.cur_shift_proof P hP χ hχ Bs T pad Cf cf a ha Cl ml

/-- **The signed comparison on the current step** (L9817-9880): the frozen displacements against the Vlasov paths. -/
theorem cur_signed (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ S ⊆ F.canon L.I.a Z A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j - F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1) (Icc L.I.a L.I.b) i j)| ≤ tiny L c ∧
        ∀ i ∈ S, ∑ j ∈ S.erase i, |F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j - F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1) (Icc L.I.a L.I.b) i j| ≤ C * logScale N ^ m * sStar2 F.E N :=
  ChaosF.Proofs.current_signed_proof P Bs T pad Cf cf hP χ hχ A hA a ha Cl ml

/-- The cap for one pair with frozen displacements, and with none: `≤ C q/ε` for fast pairs, zero without a coarse visit (deterministic, for labels with small displacement). -/
theorem cur_cap (hP : P.Ok) (hχ : RadialCutoff χ) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → ∀ (Z : Config N) (i j : Fin N) (y : ℝ → Pos), ContDiff ℝ 1 y →
      (∀ t ∈ Icc L.I.a L.I.b, ‖y t‖ + L.I.h * ‖deriv y t‖ ≤ C * logScale N ^ m * dCur L) →
        |F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1 + y t) (Icc L.I.a L.I.b) i j| ≤ C' * sStar2 F.E N ∧
        ((∀ t ∈ Icc L.I.a L.I.b, 20 * scRf N < ‖(F.rel L.I.a Z i j t).1‖) → F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1 + y t) (Icc L.I.a L.I.b) i j = 0) :=
  ChaosF.Proofs.cur_cap_proof P hP χ hχ Bs T pad Cf cf C m

/-- **The slow pairs** (L9882-9890), which the cutoff `ω` leaves out: `N h ρ b⁴ ≪ p h`. -/
theorem cur_slow (hP : P.Ok) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f L.I.a N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∑ i ∈ Finset.univ \ O, ∑ j ∈ (Finset.univ \ O).erase i, charge N * |∫ t in L.I.a..L.I.b, (1 - P.ω (‖(F.rel L.I.a Z i j F.α).2‖ / scBf N)) *
          inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1) (score F.E.f t (F.path L.I.a Z i t) - score F.E.f t (F.path L.I.a Z j t))| ≤ tiny L c :=
  ChaosF.Proofs.cur_slow_proof P hP Bs T pad Cf cf a ha Cl ml

/-- **The one-variable projections of the fine kernel** (L9901-9906): `N² q ρ² h ≪ p h`; deterministic. -/
theorem cur_projection (hP : P.Ok) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → ∀ (Z : Config N) (S : Finset (Fin N)), (∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2) →
    |(∫ u in L.I.a..L.I.b, charge N * pairSum S (centredScore F.E.f (fineK F.E F.Kt N) u) (fun i => F.path L.I.a Z i u)) -
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), charge N * ∫ t in L.I.a..L.I.b, inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1) (score F.E.f t (F.path L.I.a Z i t) - score F.E.f t (F.path L.I.a Z j t))| ≤ tiny L c := by
  obtain ⟨c, hc, N₀, h⟩ := ChaosF.Proofs.cur_projection_env_proof Bs pad Cf cf
    (fun _ _ hζ hε => ⟨ChaosF.Proofs.pi_core_continuous hζ hε, ChaosF.Proofs.cap_core_bound hζ hε⟩)
  refine ⟨c, hc, N₀, ?_⟩
  intro F N L Λ hN hF hL _ Z S _
  have hp := h F.E hF.env N hN hF.two F.Kt hF.ok.smoothed L.I.a L.I.b L.I.h
    (hF.ok.start.trans hL.start) hL.order (hL.suffix.trans (hL.stop.trans hF.ok.stop)) hL.len Z S
  simpa only [Pred.rel, Prod.fst_sub, Pred.path, tiny] using hp

/-! ## The data along the path (assembly of the lists and the tests) -/

/-- The restart of the inner step `j`. -/
noncomputable def innerRe {N : ℕ} (P : Prof) (R : Run N) (E : Env) (Kt KR : Pos → Pos) (Z : ℝ → Config N) (te : ℝ) (j : ℕ) : Pred × Restart N :=
  let I := R.inner E Z te j
  (⟨E, Kt, KR, P, startOf (avgLen E.T N) (j / nInner E.T N / nAvg E.T N), endOf (avgLen E.T N) te (j / nInner E.T N / nAvg E.T N)⟩, ⟨I, endOf (outerLen E.T N) te (j / nInner E.T N), sch1 N, scH N, inMark I.a I.b⟩)

/-- The restart of the outer step `jo`, with the set `J`. -/
noncomputable def outerRe {N : ℕ} (P : Prof) (R : Run N) (E : Env) (Kt KR : Pos → Pos) (Z : ℝ → Config N) (te : ℝ) (J : Finset (Fin N)) (jo : ℕ) : Pred × Restart N :=
  let I := outStep R E Z te J jo
  (⟨E, Kt, KR, P, startOf (avgLen E.T N) (jo / nAvg E.T N), endOf (avgLen E.T N) te (jo / nAvg E.T N)⟩, ⟨I, endOf (avgLen E.T N) te (jo / nAvg E.T N), scTau N, hMark N, outMark P N I.b⟩)

/-- **Inner steps**: from `inner_step_list`, `array_tests` at both ends, `annulus_omission`, the speed tails; `U = 0`. -/
theorem path_data_inner (hP : P.Ok) (hχ : RadialCutoff χ) (a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) :
    ∃ c₀ Cl : ℝ, 0 < c₀ ∧ ∃ ml m₁ : ℕ, ∀ κ ≥ (1 : ℝ), ∀ (Ct : ℝ) (mt : ℕ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∃ m₂ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR → Tested (N := N) E a₀ k fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let F := (innerRe P R E Kt KR Z te j).1; let L := (innerRe P R E Kt KR Z te j).2
        (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) ∧ L.InnerL ∧
          ∃ S₀ S : Finset (Fin N), PathData F L Z (fun _ _ => 0) χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S :=
  ChaosF.Proofs.pdt_path_data_inner P Bs T pad Cf cf χ a₀ ha₀ r
      (fun a ha => inner_step_list χ hχ T pad Cf cf a ha r hr)
      (fun κ a hκ ha => array_tests P hP Bs T pad Cf cf κ a χ hχ hκ ha)
      (fun a ha => annulus_omission T pad Cf cf a ha)
      (fun a ha => by
        obtain ⟨C, hC, m, m₁, mt, N₀, h⟩ := ChaosF.Proofs.contact_lists_proof T pad Cf cf a ha r hr ChaosF.Work.signed_scalar_unif
        refine ⟨C, hC, m, mt, N₀, fun E hE hET N hN hN2 => ?_⟩
        refine ChaosF.Proofs.pdt_tested_mono (h E hE hET N hN hN2) (fun te _ Z _ h' R hR j hj => ?_)
        exact (h' R hR j hj).2.2.1)

/-- **Outer steps**: from `long_lists`, `hat_tests` at `a` (with `offsets_to_product`), `array_tests`, `out_tests` at `b₁`, `annulus_omission`; the variation is `Uhat`, and the signed sum is small for the same coarse marks and offsets. -/
theorem path_data_outer (hP : P.Ok) (hχ : RadialCutoff χ) (a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) (A : ℝ) (hA : 20 ≤ A) :
    ∃ mA : ℕ, ∀ mc ≥ mA, ∃ c₀ Cl : ℝ, 0 < c₀ ∧ ∃ ml m₁ : ℕ, ∀ κ ≥ (1 : ℝ), ∀ (Ct : ℝ) (mt : ℕ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∃ m₂ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR → Tested (N := N) E a₀ k fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te, ∃ J : Finset (Fin N),
        let F := (outerRe P R E Kt KR Z te J jo).1; let L := (outerRe P R E Kt KR Z te J jo).2
        (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) ∧ L.Outer ∧ ∃ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) ∧ Z L.I.a = shift Zh ξ ∧ let U := Uhat F L χ Zh (Z L.I.a)
          (∃ S₀ S : Finset (Fin N), PathData F L Z U χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S) ∧
          ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C₁ * logScale N ^ m₂ * likelihoodScale N ∧ S ⊆ F.canon L.I.a (Z L.I.a) A mc ∧
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (Z L.I.a) i j| ≤ tiny L c₁ ∧
            ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L χ Zh (Z L.I.a) i j| ≤ C₁ * logScale N ^ m₂ * sStar2 E N :=
  ChaosF.Proofs.pdo_path_data_outer P Bs T pad Cf cf χ hP a₀ ha₀ r hr A
      (fun a ha => long_lists χ hχ T pad Cf cf a ha r hr)
      (fun κ a hκ ha Cl ml Ct mt => hat_tests P Bs T pad Cf cf χ hP hχ κ a hκ ha Cl ml Ct mt)
      (fun κ a hκ ha => array_tests P hP Bs T pad Cf cf κ a χ hχ hκ ha)
      (fun κ a hκ ha => out_tests P Bs T pad Cf cf χ hP hχ κ a hκ ha)
      (fun Cl ml => signed_sum P Bs T pad Cf cf χ hP hχ A hA Cl ml)
      (fun a ha => annulus_omission T pad Cf cf a ha)

end S7

end ChaosF
