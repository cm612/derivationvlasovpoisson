module
public import RepulsiveChaos.Stress.Rest.Growing.BudgetForm
public import RepulsiveChaos.Stress.Rest.Growing.Radial
public import RepulsiveChaos.Stress.Rest.Removable.SliceBound
public import RepulsiveChaos.Stress.Rest.Removable.RemovedValue
public import RepulsiveChaos.Stress.Rest.Removable.JumpCount

/-!
# Gated sums: definitions of the R3 split (nominal form) and their proved lemmas

Definitions: `bumpIn`, `subSum`, `aliveAt`, `gatedSum` (the nominal removable test and majorant are gated sums, `nominal_eq_gated`),
`LocalScore`, `Packed` (interface Part I -> rest), the four pieces of the pair integrand, `Kdsum`, `nominalBumpAtChord`,
`nominalRemovalJump`, `entryCost`, `removalCost`, and `JumpTransition` (the single statement taken from W1 as a hypothesis).
Source: `harness/blueprint/lean/RemovableSplit.lean` (auditor), copied with namespace `RepulsiveChaos.StressRest`.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical

/-- One bump in free coordinates at scale `Tn`, no gate. -/
noncomputable def bumpIn (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  β (freeCoordinate Tn q.1 q.2 - c)

/-- The sum of the bumps in a subset `S`. -/
noncomputable def subSum {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (S : Finset (Fin m)) (q : ℝ × Phase) : ℝ :=
  ∑ α ∈ S, bumpIn Tn (c α) (β α) q

/-- The bumps not yet removed at time `t`. -/
noncomputable def aliveAt {m : ℕ} (ρ : Fin m → ℝ) (t : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun α => t < ρ α)

/-- The gated sum: `nominalRemovableTest` (resp. the majorant) for `β = b.bump` (resp. `positiveBump`). -/
noncomputable def gatedSum {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  subSum Tn c β (aliveAt ρ q.1) q

theorem nominal_eq_gated (Tn : ℝ) (b : RemovableBumps) :
    nominalRemovableTest Tn b = gatedSum Tn b.center b.removal b.bump ∧
    nominalRemovableMajorant Tn b = gatedSum Tn b.center b.removal (fun _ => positiveBump) := by
  constructor <;> funext q <;>
    simp [nominalRemovableTest, nominalRemovableMajorant, gatedSum, subSum, aliveAt, bumpIn, Finset.sum_filter]

/-- `g` is, at every time of `[0,T]`, in the slice sense a `StressScore p A` function (`velGrad` and `velHess` of `g` at the time `t`
agree with those of some `G` with `StressScore p A G`).  No regularity of `g` in `t` is asked. -/
def LocalScore (p : StressParams) (A : ℝ) (g : ℝ × Phase → ℝ) : Prop :=
  ∀ t ∈ Icc 0 p.T, ∃ G : ℝ × Phase → ℝ, StressScore p A G ∧
    (∀ z, velGrad g t z = velGrad G t z) ∧ (∀ z, velHess g t z = velHess G t z)

/-- The interface between Part I (R2) and the rest: every sub-sum of the bumps is a `StressScore p A` function, and each bump has
`‖D_v² bump_α‖ ≤ Jc · positiveBump (free - c_α)`. -/
def Packed {m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (A Jc : ℝ) : Prop :=
  (∀ α, ContDiff ℝ 3 (β α)) ∧ (∀ S : Finset (Fin m), StressScore p A (subSum Tn c β S)) ∧
  (∀ α, ∀ t ∈ Icc 0 p.T, ∀ z : Phase,
    ‖velHess (bumpIn Tn (c α) (β α)) t z‖ ≤ Jc * positiveBump (freeCoordinate Tn t z - c α))

theorem gated_slice {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ)
    (t : ℝ) :
    (∀ z, velGrad (gatedSum Tn c ρ β) t z = velGrad (subSum Tn c β (aliveAt ρ t)) t z) ∧
    (∀ z, velHess (gatedSum Tn c ρ β) t z = velHess (subSum Tn c β (aliveAt ρ t)) t z) := by
  exact ⟨fun z => rfl, fun z => rfl⟩

/-- (RS7) The gated sum is a `LocalScore p A` function.  [proved] -/
theorem localScore_gated {m : ℕ} {p : StressParams} {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ}
    {A Jc : ℝ} (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ) : LocalScore p A (gatedSum Tn c ρ β) := by
  intro t _
  exact ⟨subSum Tn c β (aliveAt ρ t), hP.2.1 _, (gated_slice Tn c ρ β t).1, (gated_slice Tn c ρ β t).2⟩

/-- Term 1 of `pair_split_pointwise`: the spatial term `F ⟨n, ∫_u D_x D_v g [relX]⟩`. -/
noncomputable def pieceA {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1,
    fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
      (relX a t i j))

/-- Term 2: the radial term `F r' K`. -/
noncomputable def pieceK {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j

/-- Term 3: the transverse term. -/
noncomputable def pieceC {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * stressPsi (relV a t i j) *
    (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))

/-- Term 4: the fast term `(1-ψ) Y`. -/
noncomputable def pieceD {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
    inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j))

/-- `∑_{α alive at t} K_α'(t)`, the a.e. derivative of the total scalar `K(t) = scalarK (gatedSum ..) a t i j` (away from the `ρ_α`). -/
noncomputable def Kdsum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  ∑ α ∈ aliveAt ρ t, scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j

/-- Free-coordinate scale `Tn` version of `bumpAtChord` (`Tn = p.T` is `bumpAtChord`, by `rfl`). -/
noncomputable def nominalBumpAtChord {n : ℕ} (Tn : ℝ) (a : StressPaths n) (b : RemovableBumps)
    (α : Fin b.m) (t : ℝ) (i j : Fin n) (u : ℝ) : ℝ :=
  positiveBump (freeCoordinate Tn t (chordPt a t i j u) - b.center α)

/-- Free-coordinate scale `Tn` version of `removalJump` (`Tn = p.T` is `removalJump`, by `rfl`).  To be moved to `Removable/JumpCount.lean`. -/
noncomputable def nominalRemovalJump {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) : ℝ :=
  p.lam * ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
    stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
      ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u

/-- Cost at the entry time `c_ij` of the pair: `c(r) K` of the bumps alive at `c_ij`, summed BEFORE any bound. -/
noncomputable def entryCost {n m : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) (M : ℝ → Finset (Fin n)) (i j : Fin n) : ℝ :=
  if (growingPairSet M p.T i j).Nonempty then
    correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
      scalarK (subSum Tn c β (aliveAt ρ (sInf (growingPairSet M p.T i j)))) a
        (sInf (growingPairSet M p.T i j)) i j
  else 0

/-- Cost at the removals: `∑_α 1[c_ij < ρ_α] c(r(ρ_α)) K_α(ρ_α)`, the bump `α` alone at its own removal time. -/
noncomputable def removalCost {n m : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) (M : ℝ → Finset (Fin n)) (i j : Fin n) : ℝ :=
  ∑ α, if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ α then
    correctionC p 1 (relR a (ρ α) i j) * scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j else 0

/-- Size of the jump of the bump `α` along the chord of the pair, in EVERY direction: `ψ(relV) ∫_u ‖D_v² bump_α‖`.  It bounds the jump of `scalarK` in the
instantaneous direction and also in a direction frozen at an endpoint of an excursion. -/
noncomputable def bumpHessSize {n : ℕ} (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (a : StressPaths n) (t : ℝ)
    (i j : Fin n) : ℝ :=
  stressPsi (relV a t i j) * ∫ u in Icc (0:ℝ) 1, ‖velHess (bumpIn Tn c β) t (chordPt a t i j u)‖

/-- THE STATEMENT NEEDED FROM W1: `G9` (`growing_transition_budget`) for the scalar `K = scalarK (gatedSum ..)` with finitely many jumps
(at `ρ α`, `ΔK_α = -K_α(ρ_α)`, `|K| ≤ A`), with the extra term `C λ ∑_α ∑_pairs μ(r(ρ_α)) ψ ∫_u ‖D_v² bump_α‖`.
Correction 2026-12-24 (remark of W1): the scalar jump `|ΔK_α|` is not enough for the proof by excursions, since a deep excursion compares `K` in the direction
frozen at its endpoints; the norm of the Hessian of the bump controls both.  For `m = 0` it is `G9`. -/
def JumpTransition (sigma B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
    StressData p a → ∀ (M : ℝ → Finset (Fin n)), GrowingList p M → ∀ {m : ℕ} (Tn : ℝ) (c : Fin m → Phase)
      (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}, (∀ α, ρ α ∈ Icc 0 p.T) → Packed p Tn c β A Jc →
      |(corrC0 p) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
          deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
            scalarK (gatedSum Tn c ρ β) a t i j| ≤
        C * A * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * p.lam * ∑ α, ∑ i ∈ M (ρ α), ∑ j ∈ (M (ρ α)).filter (fun j => i < j),
          stressMu (relR a (ρ α) i j) * bumpHessSize Tn (c α) (β α) a (ρ α) i j

/-- Integrability of a membership sum of integrable pair functions (`memSum_integrableOn` without continuity).  [proved] -/
theorem memSum_integrableOn' {n : ℕ} {p : StressParams} {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    (x : Fin n → Fin n → ℝ → ℝ) (hx : ∀ i j, i < j → IntegrableOn (x i j) (Icc 0 p.T)) :
    IntegrableOn (fun t => ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), x i j t) (Icc 0 p.T) := by
  have hI : ∀ i j, i < j → IntegrableOn (fun t => (growingPairSet M p.T i j).indicator (x i j) t) (Icc 0 p.T) :=
    fun i j hij => (hx i j hij).indicator (growingPairSet_measurable hM i j)
  have h : IntegrableOn (fun t => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (growingPairSet M p.T i j).indicator (x i j) t) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hI i j (Finset.mem_Ioi.1 hj)))
  exact h.congr_fun (fun t ht => (memSum_eq_indicator x ht).symm) measurableSet_Icc

/-- (RS11) The pieces of the gated sum at time `t` are those of the sub-sum of the alive bumps.  [proved] -/
theorem pieces_gated {n m : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) (t : ℝ) (i j : Fin n) :
    pieceA p a (gatedSum Tn c ρ β) t i j = pieceA p a (subSum Tn c β (aliveAt ρ t)) t i j ∧
    pieceK p a (gatedSum Tn c ρ β) t i j = pieceK p a (subSum Tn c β (aliveAt ρ t)) t i j ∧
    pieceC p a (gatedSum Tn c ρ β) t i j = pieceC p a (subSum Tn c β (aliveAt ρ t)) t i j ∧
    pieceD p a (gatedSum Tn c ρ β) t i j = pieceD p a (subSum Tn c β (aliveAt ρ t)) t i j := by
  have hg : velGrad (gatedSum Tn c ρ β) t = velGrad (subSum Tn c β (aliveAt ρ t)) t :=
    funext (gated_slice Tn c ρ β t).1
  have hH : velHess (gatedSum Tn c ρ β) t = velHess (subSum Tn c β (aliveAt ρ t)) t :=
    funext (gated_slice Tn c ρ β t).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pieceA, pieceK, pieceC, pieceD, scalarK, hessNN, hg, hH]

/-- (RS19) If `c_ij < ρ` and `ρ ≤ T` then both labels are present at `ρ` (monotone `m`).  [proved] -/
theorem pairSet_present_at {n : ℕ} {p : StressParams} {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    (i j : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc 0 p.T) (hne : (growingPairSet M p.T i j).Nonempty)
    (hlt : sInf (growingPairSet M p.T i j) < ρ) : i ∈ M ρ ∧ j ∈ M ρ := by
  obtain ⟨s, hs, hsρ⟩ := exists_lt_of_csInf_lt hne hlt
  have hmono := hM.1 s ρ hs.1 hρ hsρ.le
  exact ⟨hmono hs.2.1, hmono hs.2.2⟩

/-- `nominalRemovalJump ≥ 0`.  [proved] -/
theorem nominalRemovalJump_nonneg {n : ℕ} (Tn : ℝ) {p : StressParams} (hp : p.Valid) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) : 0 ≤ nominalRemovalJump Tn p a m b α := by
  unfold nominalRemovalJump
  refine mul_nonneg hp.2.2.2.2.2.2.2.1.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (mul_nonneg (stressMu_pos_le_one _).1.le (StressChord.stressPsi_facts.2.1 _).1) ?_
  exact setIntegral_nonneg measurableSet_Icc (fun u _ => positiveBump_nonneg' _)

/-- Sum of the budgets is nonnegative.  [proved] -/
theorem work_expr_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    0 ≤ p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a ha
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T ⟨hT, le_rfl⟩
  have hexc : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have h2 : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg hlam (add_nonneg hBn (mul_nonneg hk0 hEn))
  linarith

/-- (RS22) Entry cost: one `c K` of the SUM of the alive bumps, `≤ 12 λ A` (G10 for `subSum (aliveAt ρ c_ij)`); times `≤ k²` pairs gives `λ k²`. [proved] -/
theorem entry_cost_le {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc)
    {M : ℝ → Finset (Fin n)} (hM : GrowingList p M) (i j : Fin n) :
    |entryCost p a Tn c ρ β M i j| ≤ 12 * ProfileFamily.Cg * p.lam * A := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl, hT⟩ 0)
  unfold entryCost
  split_ifs with hne
  · obtain ⟨hmem, -, -⟩ := growingPairSet_structure hM i j hne
    exact growing_endpoint_cost p a ha _ (hP.2.1 _) i j hmem
  · rw [abs_zero]
    have := ProfileFamily.one_le
    positivity


end RepulsiveChaos.StressRest
end
