module

public import ChaosF.Section2.Proofs.LikSpeedCap
public import ChaosF.Section2.Proofs.LikRateEqScoreSum
public import ChaosF.Section2.Proofs.LikLikelihoodTransfer
public import ChaosF.Section2.Proofs.LikStopTimeFacts
public import ChaosF.Section2.Proofs.LikExceptionalTimes
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport
public import ChaosF.Section2.LikelihoodDefs
public import RepulsiveChaos.Infra.Product

/-! # Part F, Section 2: the likelihood along the particle trajectories (nodes F-L2, F-L3)

Source: `Coulomb-739.tex` L409-448.  The statements which do not see the core are for an arbitrary force `K` of the class `General.FlowKernel`
(the flow exists: `flow_general`), so that they serve also for the variants of the core.  The estimates under the product measure of
Section 2 (L475-562) are Part D's `disjoint_tuple_test`, `omit_rows`, `two_time_mass`, `pair_glz`, `conditional_signed_test`,
`conditional_nonnegative_test`, `bad_colour_fraction` (`RepulsiveChaos/Infra/Product.lean`), which hold for every exponent of `p`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open scoped ENNReal

/-- **F-L2, first equality of L418**: `Λ` is differentiable along the flow with derivative `∑_i A_t(Z_i)·(F_i - E_t(X_i))`. -/
theorem likelihood_derivative {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) :
    (∀ Z : Config N, General.likelihood K f 0 Z = 0) ∧
    ∀ Z : Config N, Z ∈ General.goodInitial K → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => General.likelihood K f u Z) (General.likelihoodRate K f t (General.flow K t Z)) t :=
  Proofs.likelihood_derivative_proof hK hf hN

/-- **F-L2, second equality of L418**: `∑_i A_t(Z_i)·(F_i - E_t(X_i)) = Q_t(K_ε) + O(1)`, `Q_t(K) = q ∑_{i<j} H_t(K)°(Z_i,Z_j)` (`scoreSum`).
Route: the projections of `H_t(K_ε)` are `A_t·(K_ε * ρ_t)` (the other term vanishes by `∫ A_t f_t dv = 0`, D `score_velocity_cancel`), so the difference is
`∑_i A_t(Z_i)·((1-q) K_ε * ρ_t - K * ρ_t)(X_i)`; oddness of `K_ε - K`, supported in `B_ε` and `O(|x|^{-2})`, gives `O(q + ε²)` per particle, `N ε² ≤ 1`. -/
theorem rate_eq_scoreSum (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad C c f → ∀ N : ℕ, 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∀ Z : Config N,
        |General.likelihoodRate (coreForce ζ (coreRadius β N)) f t Z - scoreSum f (coreForce ζ (coreRadius β N)) t Z| ≤ B :=
  Proofs.rate_eq_scoreSum_proof ζ hζ T pad C c

/-- **F-L3**: the stopping time is measurable, before it `Λ ≤ H`, and `Λ = H` there if it is `< T`. -/
theorem stopTime_facts {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c H : ℝ} (hH : 0 < H) {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (General.stopTime (N := N) K f T H) ∧
    (∀ Z : Config N, General.stopTime K f T H Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (General.stopTime K f T H Z), General.likelihood K f t Z ≤ H) ∧
    (∀ Z : Config N, General.stopTime K f T H Z < T → General.likelihood K f (General.stopTime K f T H Z) Z = H) :=
  Proofs.stopTime_facts_proof hK hH hf hN

/-- **F-L3**, change of density at a fixed time (L425-427): an event of probability `m` under `G_t = f_t^{⊗N}` has probability at most `e^{H} m` for
`Z(t)` on `{t ≤ σ}`. -/
theorem likelihood_transfer {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c H : ℝ} (hH : 0 < H) {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (A : Set (Config N)) :
    productLaw f 0 N {Z | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A} ≤
      ENNReal.ofReal (Real.exp H) * productLaw f t N A :=
  Proofs.likelihood_transfer_proof hK hH hf hN ht A

/-- **F-L3**, the Vlasov characteristics transport the product law (L427-429), in both time directions: a test at the time `s` on the characteristics issued
at the time `t` from independent marks is a test under `G_s`. -/
theorem characteristics_transport {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) (N : ℕ) {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    MeasurePreserving (fun Z : Config N => fun i => φ s t (Z i)) (productLaw f t N) (productLaw f s N) :=
  Proofs.characteristics_transport_proof hf.toBaseData hφ N hs ht

/-- **F-L3**, exceptional set of times (L434-437): if at each time a test fails with probability at most `m²`, then off an event of probability at most `T m`
the set of times at which it fails has length at most `m`. -/
theorem exceptional_times {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {T m : ℝ} (hT : 0 ≤ T) (hm : 0 < m)
    (B : Set (ℝ × Ω)) (hB : MeasurableSet B) (h : ∀ t ∈ Icc 0 T, μ {ω | (t, ω) ∈ B} ≤ ENNReal.ofReal (m ^ 2)) :
    μ {ω | ENNReal.ofReal m < volume {t ∈ Icc 0 T | (t, ω) ∈ B}} ≤ ENNReal.ofReal (T * m) :=
  Proofs.exceptional_times_proof μ hT hm B hB h

/-- **F-L3**, speed cap (L440-442): `max_i |V_i| ≲_B p` up to the stop, with confidence `a`.
Route: mesh of size `N^{-4}`, at each mesh time the tail `P(|v| > Cp) ≤ e^{-(a+B+2)p}` of `f_t`, `likelihood_transfer`, and `|F_i| ≲ ε^{-2}` between mesh times. -/
theorem speed_cap (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad C c a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad C c f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z),
          ∃ i, C' * likelihoodScale N < ‖(General.flow (coreForce ζ (coreRadius β N)) t Z i).2‖} ≤
        ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) :=
  ChaosF.Proofs.speed_cap_proof ζ hζ T pad C c a B ha hB

end ChaosF
