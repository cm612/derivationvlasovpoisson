module

public import RepulsiveChaos.Infra.Flow.Defs
public import RepulsiveChaos.Infra.Flow.Reference
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.Density

/-! # F1–F3: construct the flow; no global Lipschitz assumption on coreForce. -/

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open scoped ENNReal

/-- F1: bounded continuous true force. -/
theorem coreForce_bound {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    Continuous (coreForce ε σ) ∧ ∀ x, ‖coreForce ε σ x‖ ≤ ε ^ (-2 : ℝ) := by
  exact coreForce_bound_proof hε hσ hσ'

/-- F1: local Lipschitz bound away from origin, including the interface at epsilon. -/
theorem coreForce_secant {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Pos, η ≤ ‖x‖ → η ≤ ‖y‖ →
      ‖coreForce ε σ x - coreForce ε σ y‖ ≤ L * ‖x-y‖ := by
  exact coreForce_secant_proof hε hσ hσ' hη

/-- F1: continued force globally Lipschitz and uniformly bounded independent of eta;
    agreement away from eta. -/
theorem continuedForce_bound {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hη : 0 < η) (hηε : η ≤ ε) :
    (∃ L : NNReal, LipschitzWith L (continuedForce ε σ η)) ∧
    (∀ x, ‖continuedForce ε σ η x‖ ≤ ε ^ (-2 : ℝ)) ∧
    (∀ x, η ≤ ‖x‖ → continuedForce ε σ η x = coreForce ε σ x) := by
  exact continuedForce_bound_proof hε hσ hσ' hη hηε





/-- F1: existence and uniqueness derived using continuedForce_bound (F1). -/
theorem regular_trajectory_exists_unique {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε)
    (Z : Config N) :
    ∃! γ : ℝ → Config N, IsRegularTrajectory ε σ η Z γ := by
  exact regular_trajectory_exists_unique_proof hε hσ hσ' hη hηε Z

/-- F1: continuity, group and volume preservation of the regularized flow (F1).
    Uniform speed/displacement estimate on bounded data boxes. -/
theorem regularFlow_facts {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε) :
    Continuous (fun p : ℝ × Config N => regularFlow ε σ η p.1 p.2) ∧
    (∀ Z : Config N, regularFlow ε σ η 0 Z = Z) ∧
    (∀ s t (Z : Config N), regularFlow ε σ η s (regularFlow ε σ η t Z) =
      regularFlow ε σ η (s+t) Z) ∧
    (∀ t, MeasurePreserving (regularFlow (N := N) ε σ η t) volume volume) ∧
    (∀ (Z : Config N) (t : ℝ) (i : Fin N),
      ‖(regularFlow ε σ η t Z i).2‖ ≤ ‖(Z i).2‖ + |t| * ε ^ (-2 : ℝ) ∧
      ‖(regularFlow ε σ η t Z i).1 - (Z i).1‖ ≤
        |t| * ‖(Z i).2‖ + t^2 * ε ^ (-2 : ℝ)) := by
  exact regularFlow_facts_proof hε hσ hσ' hη hηε



/-- F2: deterministic mesh collision-tube estimate, using regularFlow_facts (F1).
    Constants before eta; no uniform-in-N assertion. -/
theorem collisionTube_bound {N : ℕ} {ε σ R m : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 ≤ R) (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ min ε 1 →
      MeasurableSet (collisionTube (N := N) ε σ η R m) ∧
      volume (collisionTube (N := N) ε σ η R m) ≤ ENNReal.ofReal (C * η^2) := by
  exact collisionTube_bound_proof hε hσ hσ' hR hm





/-- F2: local uniqueness and agreement of finer regularizations until safe horizon.
    Uses continuedForce_bound and coreForce_secant (F1). -/
theorem safeWindow_agreement {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m n n' : ℕ) (hn : n ≤ n') (Z : Config N)
    (hsafe : safeWindow δ σ m n Z) :
    safeWindow δ σ m n' Z ∧
    ∀ t ∈ Icc (-(m : ℝ)) (m : ℝ),
      regularFlow (coreRadius δ N) σ (etaSequence δ N n') t Z =
        regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z := by
  exact safeWindow_agreement_proof hN hσ hσ' m n n' hn Z hsafe

/-- F2: common good set by countable exhaustion (collisionTube_bound, safeWindow_agreement).
    Positive separations on every compact time interval, uniqueness of each entire path. -/
theorem goodInitial_characterize {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) :
    (∀ Z : Config N, Z ∈ goodInitial δ σ ↔ ∀ m : ℕ, ∃ n : ℕ, safeWindow δ σ m n Z) ∧
    MeasurableSet (goodInitial (N := N) δ σ) ∧
    volume ((goodInitial (N := N) δ σ)ᶜ) = 0 ∧
    (∀ Z : Config N, Z ∈ goodInitial δ σ → ∃! γ, IsEntireTrajectory δ σ Z γ) := by
  exact goodInitial_characterize_proof hN hσ hσ'

/-- F3: joint measurability, invariance, group and volume; F2 supplies goodInitial_characterize. -/
theorem particleFlow_facts {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    Measurable (fun p : ℝ × Config N => particleFlow δ σ p.1 p.2) ∧
    (∀ Z : Config N, Z ∈ goodInitial δ σ → IsEntireTrajectory δ σ Z (fun t => particleFlow δ σ t Z)) ∧
    (∀ Z : Config N, particleFlow δ σ 0 Z = Z) ∧
    (∀ s t (Z : Config N), particleFlow δ σ s (particleFlow δ σ t Z) =
      particleFlow δ σ (s+t) Z) ∧
    (∀ t (Z : Config N), particleFlow δ σ t Z ∈ goodInitial δ σ ↔ Z ∈ goodInitial δ σ) ∧
    (∀ t, MeasurePreserving (particleFlow (N := N) δ σ t) volume volume) ∧
    (∀ t (π : Equiv.Perm (Fin N)) (Z : Config N),
      particleFlow δ σ t (fun i => Z (π i)) = fun i => particleFlow δ σ t Z (π i)) := by
  exact particleFlow_facts_proof hN hσ hσ'

/-- F3: actual pushforward law and version of density, using particleFlow_facts (F3).
    Shown alongside the headline, not inserted as a hypothesis thereof. -/
theorem particleLaw_density {N : ℕ} (hN : 1 ≤ N) {δ σ T pad C c : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    DensityVersion δ σ f N := by
  exact particleLaw_density_proof hN hσ hσ' hf

/-- S2: padded reference flow is constructed, not assumed; transported law. -/
theorem referenceFlow_exists {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ ∧
      ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      MeasurePreserving (φ s t) volume volume ∧
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
        CoulombCutoff.initialMeasure (f s) := by
  exact referenceFlow_exists_proof hf

/-- D01: derivative formula on the core's smooth side. -/
theorem core_inner_derivative {ε σ : ℝ} (hε : 0 < ε) (x : Pos)
    (hx : 0 < ‖x‖) (hxε : ‖x‖ < ε) :
    DifferentiableAt ℝ (coreForce ε σ) x ∧
      ∀ v : Pos, fderiv ℝ (coreForce ε σ) x v =
      (ε^(-3:ℝ)*(‖x‖/ε)^(-σ)) •
        (v - (σ * inner ℝ x v / ‖x‖^2) • x) := by
  exact core_inner_derivative_proof hε x hx hxε

/-- D01: derivative formula on the exterior smooth side. -/
theorem core_outer_derivative {ε σ : ℝ} (hε : 0 < ε) (x : Pos) (hx : ε < ‖x‖) :
    DifferentiableAt ℝ (coreForce ε σ) x ∧
      ∀ v : Pos, fderiv ℝ (coreForce ε σ) x v =
      (‖x‖^(-3:ℝ)) • (v - (3 * inner ℝ x v / ‖x‖^2) • x) := by
  exact core_outer_derivative_proof hε x hx

theorem coreForce_odd (ε σ : ℝ) (x : Pos) :
    coreForce ε σ (-x) = -coreForce ε σ x := by
  exact coreForce_odd_proof ε σ x

/-- F2: Borel–Cantelli from collisionTube_bound (F2) on a single measurable
    bounded time exhaustion member; countable intersection then gives the common set. -/
theorem safeWindow_aeeventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m : ℕ) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, safeWindow δ σ m n Z := by
  exact safeWindow_aeeventually_proof hN hσ hσ' m

/-- F2/F3: a.e. eventual exact agreement, stronger than pointwise convergence. -/
theorem particleFlow_eventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m : ℕ) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc (-(m:ℝ)) m,
        regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z =
          particleFlow δ σ t Z := by
  exact particleFlow_eventually_proof hN hσ hσ' m

end RepulsiveChaos
