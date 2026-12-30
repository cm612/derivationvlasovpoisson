module

public import RieszChaos.ProofsB.S11.Fields.SoftRegular
public import RieszChaos.ProofsB.S10.RowControlUniform

/-!
# m2: the linear operator behind the bare-force decomposition

The vector `VerrBare` of `S11Inputs.lean` is the image of the bare-force
vector `v_p = N⁻¹ |K(x_p - x_j)|` under a linear operator built from the
two matrices `J^b`, `J^{b'}` and `B^*_1`, `B^*_0`.  This file records that
operator, its linearity in the source vector, its standard-basis expansion
and its `j`-invariance.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_predictionBStarPow_add_vec {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (u v : Fin N → ℝ) (r : ℕ) :
    predictionBStarPow J I r (fun k => u k + v k) =
      fun k => predictionBStarPow J I r u k + predictionBStarPow J I r v k := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show predictionBStar J I (predictionBStarPow J I r (fun k => u k + v k)) =
        fun k => predictionBStar J I (predictionBStarPow J I r u) k +
          predictionBStar J I (predictionBStarPow J I r v) k
      rw [ih]
      exact predictionBStar_add J I _ _

/-- The linear operator sending a source vector `v` to
`v + B_1^* ∑_{r<n-1} (B_0^*)^r v + C_0 B_1^* (B_0^*)^{n-1} v`,
with the matrices of `predictionVerrBare` restricted to `I = predictionIndexSet i j`. -/
noncomputable def bareLin (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N)
    (C0 : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s k p Z
  let J1 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s k p Z
  fun k => v k
    + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p) k
    + C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k

lemma predictionBStar_zero_local {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) :
    predictionBStar J I (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext k
  simp [predictionBStar]

lemma predictionBStarPow_zero_local {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) :
    predictionBStarPow J I r (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show predictionBStar J I (predictionBStarPow J I r (fun _ => (0 : ℝ))) =
        fun _ => 0
      rw [ih, predictionBStar_zero_local]

lemma predictionBStarPow_smul_local {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (c : ℝ) (v : Fin N → ℝ) (r : ℕ) :
    predictionBStarPow J I r (fun k => c * v k) =
      fun k => c * predictionBStarPow J I r v k := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show predictionBStar J I (predictionBStarPow J I r (fun k => c * v k)) =
        fun k => c * predictionBStar J I (predictionBStarPow J I r v) k
      rw [ih]
      exact predictionBStar_smul J I c (predictionBStarPow J I r v)

lemma bareLin_zero {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0 (fun _ => 0) k = 0 := by
  classical
  unfold bareLin
  set I := predictionIndexSet i j
  set J0 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s k p Z
  set J1 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s k p Z
  have hsum0 : (fun p : Fin N => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r (fun _ => (0 : ℝ)) p) = fun _ => 0 := by
    funext p
    exact Finset.sum_eq_zero (fun r _ => congrFun (predictionBStarPow_zero_local J0 I r) p)
  change (0 : ℝ) + predictionBStar J1 I (fun p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r (fun _ => (0 : ℝ)) p) k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun _ => (0 : ℝ))) k = 0
  rw [hsum0, predictionBStar_zero_local, predictionBStarPow_zero_local, predictionBStar_zero_local]
  ring

lemma bareLin_add {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ)
    (u v : Fin N → ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0 (fun q => u q + v q) k =
      bareLin row N Φ s n i j Z C0 u k + bareLin row N Φ s n i j Z C0 v k := by
  classical
  unfold bareLin
  set I := predictionIndexSet i j
  set J0 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s k p Z
  set J1 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s k p Z
  have hpow : ∀ r : ℕ, predictionBStarPow J0 I r (fun q => u q + v q) =
      fun q => predictionBStarPow J0 I r u q + predictionBStarPow J0 I r v q :=
    fun r => m2_predictionBStarPow_add_vec J0 I u v r
  have hsum : (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r (fun q => u q + v q) q) =
      fun q => (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r u q) +
        (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v q) := by
    funext q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrFun (hpow r) q
  have hB1 : predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r (fun q => u q + v q) q) k =
      predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r u q) k +
      predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r v q) k := by
    rw [hsum]
    exact congrFun (predictionBStar_add J1 I _ _) k
  have hBt : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun q => u q + v q)) k =
      predictionBStar J1 I (predictionBStarPow J0 I (n - 1) u) k +
      predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
    rw [hpow (n - 1)]
    exact congrFun (predictionBStar_add J1 I _ _) k
  change u k + v k + predictionBStar J1 I _ k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun q => u q + v q)) k =
    (u k + predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r u q) k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) u) k) +
    (v k + predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r v q) k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k)
  rw [hB1, hBt]
  ring

lemma bareLin_smul {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ)
    (c : ℝ) (v : Fin N → ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0 (fun q => c * v q) k =
      c * bareLin row N Φ s n i j Z C0 v k := by
  classical
  unfold bareLin
  set I := predictionIndexSet i j
  set J0 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s k p Z
  set J1 : Fin N → Fin N → ℝ := fun k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s k p Z
  have hpow : ∀ r : ℕ, predictionBStarPow J0 I r (fun q => c * v q) =
      fun q => c * predictionBStarPow J0 I r v q :=
    fun r => predictionBStarPow_smul_local J0 I c v r
  have hsum : (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r (fun q => c * v q) q) =
      fun q => c * (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v q) := by
    funext q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrFun (hpow r) q
  have hB1 : predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r (fun q => c * v q) q) k =
      c * predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r v q) k := by
    rw [hsum]
    exact congrFun (predictionBStar_smul J1 I c _) k
  have hBt : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun q => c * v q)) k =
      c * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
    rw [hpow (n - 1)]
    exact congrFun (predictionBStar_smul J1 I c _) k
  change c * v k + predictionBStar J1 I _ k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun q => c * v q)) k =
    c * (v k + predictionBStar J1 I (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r v q) k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k)
  rw [hB1, hBt]
  ring

lemma bareLin_finset_sum {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (v : ι → Fin N → ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0
        (fun q => ∑ a ∈ S, w a * v a q) k =
      ∑ a ∈ S, w a * bareLin row N Φ s n i j Z C0 (v a) k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact bareLin_zero row Φ s n i j Z C0 k
  | insert a S ha ih =>
      have hfun : (fun q => ∑ b ∈ insert a S, w b * v b q) =
          fun q => w a * v a q + (fun q => ∑ b ∈ S, w b * v b q) q := by
        funext q; rw [Finset.sum_insert ha]
      rw [hfun, bareLin_add, ih]
      rw [Finset.sum_insert ha]
      have hsm : bareLin row N Φ s n i j Z C0 (fun q => w a * v a q) k =
          w a * bareLin row N Φ s n i j Z C0 (v a) k :=
        bareLin_smul row Φ s n i j Z C0 (w a) (v a) k
      rw [hsm]

lemma bareLin_eq_sum_basis {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ)
    (v : Fin N → ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0 v k =
      ∑ p : Fin N, v p * bareLin row N Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k := by
  have hv : v = fun q => ∑ p : Fin N, v p *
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
  exact bareLin_finset_sum row Φ s n i j Z C0 Finset.univ v
    (fun p q => if q = p then (1 : ℝ) else 0) k

end RieszChaos.ProofsB.S11.M2
