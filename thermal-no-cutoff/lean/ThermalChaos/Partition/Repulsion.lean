module
public import ThermalChaos.Partition.Repulsion.Bound
public import ThermalChaos.Partition.Repulsion.Entropy
public import ThermalChaos.Partition.Repulsion.Energy
public import ThermalChaos.Partition.Repulsion.Laws
public import ThermalChaos.Infra.Flow
public import ThermalChaos.Partition.Marked

/-! Gate E2b, block R.  R1: repulsive dynamics and entropy (TeX L424-456, L164-166);
R2: block entropy superadditivity and Pinsker (TeX L168-169, L745-750).  Also the generic
symmetry/entropy lemmas shared with the attractive block. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- R1a (TeX L444-447, "the energy bounds all velocities and prevents collisions for fixed `N`"):
for repulsion, along every alive trajectory `Σ|V_i|²/2 ≤ ℋ(Z(0)) + C N` and
`1/r_ij ≤ C (1 + N(ℋ(Z(0)) + C N))`, `C = C(g)`; deterministic.
Proof route: `flow_likelihood` (conservation of `ℋ` on survival), `green_bounds` (`green ≥ -C`),
`W ≥ 0`; for the distance bound `green x ≥ c/r - C` near the singular set (`TorusGreenSpec.singular`,
resp. `green = 1/r`); `q N = 1/N`. -/
theorem repel_energy_bound (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      survives g .repel t Z →
        (∑ i, ‖(liveFlow g .repel t Z i).2‖^2 / 2 ≤ hamiltonian g .repel Z + C * N) ∧
        ∀ i j : Fin N, i ≠ j →
          (distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val)⁻¹ ≤
            C * (1 + N * (hamiltonian g .repel Z + C * N)) :=
  PartitionProofs.repel_energy_bound_proof g hg

/-- R1b (clause 1 of `repulsive_entropy`, TeX L444-445): the repulsive flow is global for every
distinct initial datum.  Proof route: `repel_energy_bound` (all velocities and `1/r_ij` bounded on
`[0,ζ)`), hence forces bounded and the continuation criterion (`finite_lifetime_close`) excludes
`ζ < ∞`. -/
theorem repel_global (g : Geometry) (hg : ValidGeometry g) (N : ℕ) (hN : 2 ≤ N) :
    ∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤ :=
  PartitionProofs.repel_global_proof g hg N hN

/-- Generic Gibbs variational inequality (TeX L447-452, the Jensen step): for probability measures
`P, Q` with `KL(P‖Q) < ∞`, measurable `f` with `e^f ∈ L¹(Q)` and `f ∈ L¹(P)`:
`∫ f dP ≤ KL(P‖Q) + log ∫ e^f dQ`.  Integrability of `f` under `P` is an explicit hypothesis, so
the Bochner integral cannot silently be `0`.  Proof route: apply Jensen to `e^f dQ/dP` under `P`
(`klDiv_ne_top_iff`, `toReal_klDiv_eq_integral_klFun` or the `llr` form used in Part A
`klDiv_withDensity_eq_integral_log`). -/
theorem gibbs_variational {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ⊤)
    (f : α → ℝ) (hf : Measurable f) (hfP : Integrable f P)
    (hfQ : Integrable (fun x => Real.exp (f x)) Q) :
    ∫ x, f x ∂P ≤ (klDiv P Q).toReal + Real.log (∫ x, Real.exp (f x) ∂Q) :=
  PartitionProofs.gibbs_variational_proof P Q hkl f hf hfP hfQ

/-- R1c (TeX L446-449): the entropy identity `H(F_N(t)|Q) = β E_Q B - β ∫ B dF_N(t)` for repulsion,
with finiteness of every integral (the integrals are finite by the energy bound) and finite entropy.
`B(X(0))`, `B(X(t))` are integrable under `initialLaw`; `∫ B dF_N(t) = ∫ B(X(t)) d initialLaw`.
Proof route: `repel_global`, `flow_likelihood` (`dF/dQ = exp(-β(B(Y) - B(Z(0))))`, `sublaw_density`),
`laws_probability`, `repel_energy_bound` (so `|B(X(t))| ≤ C + |ℋ(Z(0))| + CN`, integrable since
`ℋ ∈ L¹(Q)` by `green_bounds`), `klDiv_withDensity_eq_integral_log` (Part A). -/
theorem repel_entropy_identity (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    klDiv (F g .repel β ρ N t) (Q g β ρ N) ≠ ⊤ ∧
    Integrable (fun Z : Config g N => B g ρ (configPos Z)) (initialLaw g β ρ N) ∧
    Integrable (fun Z : Config g N => B g ρ (fun i => (liveFlow g .repel t Z i).1))
      (initialLaw g β ρ N) ∧
    (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal =
      β * ((∫ Z, B g ρ (configPos Z) ∂initialLaw g β ρ N) -
        ∫ Z, B g ρ (fun i => (liveFlow g .repel t Z i).1) ∂initialLaw g β ρ N) :=
  PartitionProofs.repel_entropy_identity_proof g hg β Cρ hβ hCρ ρ heq N hN t ht


/-- Symmetry of the laws (needed for superadditivity of entropy on blocks): `F_N(t)` and, for a
measurable symmetric `G`, `conditionalF G t` are invariant under relabelling.  Proof route:
`flow_measurable` (equivariance of `killedFlow`), exchangeability of `initialLaw` (iid product,
Part A `pi_map_perm`), symmetry of `G` (`SymmetricEvent`). -/
theorem laws_symmetric (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ π : Equiv.Perm (Fin N), (F g s β ρ N t).map (fun Z i => Z (π i)) = F g s β ρ N t) ∧
    ∀ G : Set (Config g N), MeasurableSet G → SymmetricEvent g G →
      ∀ π : Equiv.Perm (Fin N), (conditionalF g s β ρ G t).map (fun Z i => Z (π i)) =
        conditionalF g s β ρ G t :=
  PartitionProofs.laws_symmetric_proof g hg s β Cρ hβ hCρ ρ heq N hN t ht

/-- R1d (clause 2 of `repulsive_entropy`, TeX L447-456 with `eq:partition`, `eq:correction`):
uniform finite entropy, `sup_{t ≥ 0} H(F_N(t)|Q) ≤ C`, `C = C(g, β, Cρ)`.
Proof route: `repel_entropy_identity`: `H = β E_Q B - β ∫ B dF_t`; `gibbs_variational` with
`f = -2β B` (integrability from `repel_entropy_identity`; `e^{-2βB} ∈ L¹(Q)` by `B_correction` and
`partition_estimate` with `s = 2β`) gives `-2β ∫ B dF_t ≤ H + log E_Q e^{-2βB}`; hence
`H ≤ 2β E_Q B + log E_Q e^{-2βB} ≤ C` since `E_Q B_G = 0` (centring, `centered_facts`),
`|B - B_G| ≤ C` (`B_correction`) and `log E e^{-2β B_G} ≤ C min(4β², (2β)^{3/2})`.
Differences from the paper: stated in `ℝ≥0∞` for `klDiv` and for every `t ≥ 0`, `N ≥ 2`. -/
theorem repel_kl_bound (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 ≤ t →
        klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C :=
  PartitionProofs.repel_kl_bound_proof g hg β Cρ hβ hCρ

/-- R2 (TeX L168-169, L745-750): block superadditivity and Pinsker.  For a probability measure `P`
on killed configurations, invariant under relabelling, with `KL(P‖Q_N) ≤ C₁`, all `k`-marginals satisfy
`TV(P^{(k)}, Q_k) ≤ √(C₁ k / N)` (`TV` = half the `L¹` norm, as in `AttractionConclusion`).
Proof route: `n = ⌊N/k⌋ ≥ N/(2k)`; Part A `klDiv_marginal_mul_le` (`n · KL(P^{(k)}‖ν^{⊗k}) ≤ KL(P‖ν^{⊗N})`
for symmetric `P` and `n k ≤ N`; here `ν = (phaseLaw).map inl` so `Q_k = ν^{⊗k}`);
`tvDist_le_sqrt_klDiv` (Pinsker, `tvDist ≤ √(2 KL)`), hence `tvDist/2 ≤ √(KL/2) ≤ √(C₁ k / N)`.
No dynamics enters; usable for `F_N(t)` (repulsion) and for the conditional law on `𝒢` (attraction). -/
theorem block_marginal_tv (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (P : Measure (KilledConfig g N)) [IsProbabilityMeasure P]
    (hsym : ∀ π : Equiv.Perm (Fin N), P.map (fun Z i => Z (π i)) = P)
    (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hkl : klDiv P (Q g β ρ N) ≤ ENNReal.ofReal C₁)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    tvDist (marginal g hk P) (Q g β ρ k) / 2 ≤ Real.sqrt (C₁ * k / N) :=
  PartitionProofs.block_marginal_tv_proof g hg s β Cρ hβ hCρ ρ heq N hN P hsym C₁ hC₁ hkl k hk1 hk

/-- R2 (clause 3 of `repulsive_entropy`): uniform-in-time marginal total variation for repulsion,
`TV(F_N^{(k)}(t), Q_k) ≤ C √(k/N)`.  Proof route: `repel_kl_bound`, `laws_symmetric`,
`block_marginal_tv` with `C₁ = C`; `C' = √C`. -/
theorem repel_marginal_tv (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t : ℝ, 0 ≤ t →
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤ C * Real.sqrt ((k:ℝ) / N) :=
  PartitionProofs.repel_marginal_tv_proof g hg β Cρ hβ hCρ

end ThermalChaos
