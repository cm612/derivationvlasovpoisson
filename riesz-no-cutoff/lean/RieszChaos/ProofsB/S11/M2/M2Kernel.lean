module

public import RieszChaos.ProofsB.S11.M2.M2CoordReg
public import RieszChaos.ProofsB.S10.R1.R1Engine

/-!
# m2: kernel bounds and basis expansions for the row background estimate
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_predictionJKernel_comm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernel row N lval Φ s z z' =
      predictionJKernel row N lval Φ s z' z :=
  RieszChaos.ProofsB.S10.R1.predictionJKernel_comm row N lval Φ s z z'

/-- Weighted `eq:J` in integrated-kernel form (one row, from the uniform S9
adapter). -/
lemma m2_weighted_kernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase, ∀ ζ : Pos,
        (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ≤
          C * (N : ℝ) ^ η := by
  intro η hη
  have hS9 : RieszChaos.ProofsB.S10.RowS9.S9JInputRowUniform α T f χ row flow :=
    RieszChaos.ProofsB.S10.RowS9.s9JInputRowUniform_proved
      hbase hframe hχ hrow hα hd
  obtain ⟨C, hC0, hev⟩ := hS9.eqJ_weighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hN
  intro lval hlval z ζ
  rw [← RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_mul_eq
    f s α row N lval flow.Φ z ζ]
  exact hN s hs lval hlval z ζ

/-- First `eq:J` in integrated-kernel form. -/
lemma m2_first_kernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
            ∂(vlasovMeasure f s)) ≤
          C * (N : ℝ) ^ η * (signH row N) ^ 2 := by
  intro η hη
  have hS9 : RieszChaos.ProofsB.S10.RowS9.S9JInputRowUniform α T f χ row flow :=
    RieszChaos.ProofsB.S10.RowS9.s9JInputRowUniform_proved
      hbase hframe hχ hrow hα hd
  obtain ⟨C, hC0, hev⟩ := hS9.eqJ_first η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hN
  intro lval hlval z
  rw [← RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_eq
    f s row N lval flow.Φ z]
  exact hN s hs lval hlval z

/-- `predictionJ` evaluated on an updated configuration with both endpoints
distinct. -/
lemma m2_predictionJ_update_self {N : ℕ} (row : ScalesRow)
    (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (W : Config N) (i k : Fin N) (z : Phase) (hki : k ≠ i) :
    RieszChaos.ProofsB.S10.predictionJ row N lval Φ s i k (Function.update W i z) =
      (1 / (N : ℝ)) * predictionJKernel row N lval Φ s z (W k) := by
  unfold RieszChaos.ProofsB.S10.predictionJ
  simp [Ne.symm hki, Function.update_self, Function.update_of_ne hki]

/-- Linearity of `predictionBStarPow` over finite sums. -/
lemma m2_BStarPow_finset_sum {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (v : ι → Fin N → ℝ) (k : Fin N) :
    predictionBStarPow J I r (fun q => ∑ a ∈ S, w a * v a q) k =
      ∑ a ∈ S, w a * predictionBStarPow J I r (v a) k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hz : (fun q : Fin N => ∑ a ∈ (∅ : Finset ι), w a * v a q) =
          fun _ => (0 : ℝ) := by
        funext q; simp
      rw [hz, congrFun (predictionBStarPow_zero_local J I r) k]
      simp
  | insert a S ha ih =>
      have hfun : (fun q : Fin N => ∑ b ∈ insert a S, w b * v b q) =
          fun q => (fun q => w a * v a q) q +
            (fun q => ∑ b ∈ S, w b * v b q) q := by
        funext q; rw [Finset.sum_insert ha]
      rw [hfun, congrFun (m2_predictionBStarPow_add_vec J I
        (fun q => w a * v a q) (fun q => ∑ b ∈ S, w b * v b q) r) k, ih,
        Finset.sum_insert ha]
      rw [congrFun (predictionBStarPow_smul_local J I (w a) (v a) r) k]

/-- Standard-basis expansion of `predictionBStarPow`. -/
lemma m2_BStarPow_basis_expand {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) (v : Fin N → ℝ) (k : Fin N) :
    predictionBStarPow J I r v k =
      ∑ p : Fin N, v p *
        predictionBStarPow J I r (fun q => if q = p then (1 : ℝ) else 0) k := by
  have hv : v = fun q : Fin N => ∑ p : Fin N, v p *
      (fun q => if q = p then (1 : ℝ) else 0) q := by
    funext q
    simp only
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq
      have hq : q ≠ p := Ne.symm hpq
      simp [hq]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  conv_lhs => rw [hv]
  exact m2_BStarPow_finset_sum J I r Finset.univ v
    (fun p q => if q = p then (1 : ℝ) else 0) k

/-- Standard-basis expansion of `B_1^*(B_0^*)^r`. -/
lemma m2_B1B0pow_basis_expand {N : ℕ} (J0 J1 : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) (v : Fin N → ℝ) (k : Fin N) :
    predictionBStar J1 I (predictionBStarPow J0 I r v) k =
      ∑ p : Fin N, v p *
        predictionBStar J1 I
          (predictionBStarPow J0 I r (fun q => if q = p then (1 : ℝ) else 0)) k := by
  have hfun : predictionBStarPow J0 I r v =
      fun q => ∑ p : Fin N, v p *
        (fun q => predictionBStarPow J0 I r
          (fun q' => if q' = p then (1 : ℝ) else 0) q) q := by
    funext q
    have hq := m2_BStarPow_basis_expand J0 I r v q
    simpa [Finset.mul_sum] using hq
  conv_lhs => rw [hfun]
  rw [congrFun (predictionBStar_sum J1 I Finset.univ
    (fun p q => v p * predictionBStarPow J0 I r
      (fun q' => if q' = p then (1 : ℝ) else 0) q)) k]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrFun (predictionBStar_smul J1 I (v p)
    (predictionBStarPow J0 I r (fun q' => if q' = p then (1 : ℝ) else 0))) k

/-- A standard basis vector outside `I` contributes zero at indices of `I`. -/
lemma m2_BStarPow_basis_zero_of_not_mem {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) {p : Fin N} (hp : p ∉ I)
    {k : Fin N} (hk : k ∈ I) :
    predictionBStarPow J I r (fun q => if q = p then (1 : ℝ) else 0) k = 0 := by
  induction r generalizing k with
  | zero =>
      have hkp : k ≠ p := fun h => hp (h ▸ hk)
      simp [predictionBStarPow, hkp]
  | succ r ih =>
      show predictionBStar J I
        (predictionBStarPow J I r (fun q => if q = p then (1 : ℝ) else 0)) k = 0
      unfold predictionBStar
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [ih hq, ih hk]
      ring

/-- `bareLin` applied to the constant vector expands over standard basis
vectors. -/
lemma m2_bareLin_one_eq_sum_basis {N : ℕ} (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0 (fun _ => (1 : ℝ)) k =
      ∑ p : Fin N, bareLin row N Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k := by
  have h := bareLin_eq_sum_basis row Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
  simpa using h

end RieszChaos.ProofsB.S11.M2
