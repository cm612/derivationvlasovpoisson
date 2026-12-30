module

public import RieszChaos.ProofsB.S11.M2.M2BareLin
public import RieszChaos.ProofsB.S11.Fields.SoftSupport

/-!
# m2: the bare-force coefficient vector of `bare_decomp`

`bareCoeff` is the coefficient of the bare force `|K(x_p - x_j)|` in
`trpredBare`.  This file proves its exact decomposition identity, its
nonnegativity, its `j`-invariance and its measurability.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Explicit form of `bareLin` with `predictionJMatrix`. -/
lemma bareLin_eq_formula {N : ℕ} (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) (v : Fin N → ℝ) (k : Fin N) :
    bareLin row N Φ s n i j Z C0 v k =
      v k + predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
          (predictionIndexSet i j)
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (predictionJMatrix row N (signB row N) Φ s Z)
              (predictionIndexSet i j) r (fun q => v q) p) k
        + C0 * predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) Φ s Z)
            (predictionIndexSet i j) (n - 1) (fun q => v q)) k := rfl

/-- The coefficient of `wbpKPair α (Z p) (Z j)` in `trpredBare`. -/
noncomputable def bareCoeff (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) (p : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ((if p = i then 1 else 0) +
    ∑ k ∈ predictionIndexSet i j,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
        bareLin row N Φ s n i j Z C0 (fun q => if q = p then (1 : ℝ) else 0) k)

lemma bareLin_nonneg {N : ℕ} (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) {C0 : ℝ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hC0 : 0 ≤ C0) {v : Fin N → ℝ} (hv : ∀ q, 0 ≤ v q)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    0 ≤ bareLin row N Φ s n i j Z C0 v k := by
  classical
  rw [bareLin_eq_formula]
  set I := predictionIndexSet i j
  set J0 := predictionJMatrix row N (signB row N) Φ s Z
  set J1 := predictionJMatrix row N (signBPrime row N) Φ s Z
  have hJ0 : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) Φ s a b Z
  have hJ1 : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) Φ s a b Z
  have hvI : ∀ p ∈ I, 0 ≤ v p := fun p _ => hv p
  have hsum_nn : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r v p := by
    intro p hp
    exact Finset.sum_nonneg fun r _ => predictionBStarPow_nonneg hJ0 hvI r p hp
  refine add_nonneg (add_nonneg (hv k) ?_) ?_
  · exact predictionBStar_nonneg hJ1 hsum_nn k hk
  · exact mul_nonneg hC0 (predictionBStar_nonneg hJ1
      (fun p hp => predictionBStarPow_nonneg hJ0 hvI (n - 1) p hp) k hk)

/-- `bareCoeff` is nonnegative. -/
lemma bareCoeff_nonneg {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) {C0 : ℝ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hC0 : 0 ≤ C0) (p : Fin N) :
    0 ≤ bareCoeff α χ row N Φ s n i j Z C0 p := by
  classical
  unfold bareCoeff
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · split_ifs <;> norm_num
  · refine Finset.sum_nonneg fun k hk => ?_
    have hJ0 : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z :=
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) Φ s i k Z
    have hF : 0 ≤ bareLin row N Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k :=
      bareLin_nonneg row Φ s n i j Z hN hrow hC0
        (fun q => by split_ifs <;> norm_num) hk
    exact mul_nonneg hJ0 hF

/-- `bareLin` at an index `k ∈ I` is invariant under updating the `j`-th mark. -/
lemma bareLin_update_of_ne {N : ℕ} (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (W : Config N) (z : Phase) (C0 : ℝ) (v : Fin N → ℝ)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    bareLin row N Φ s n i j (Function.update W j z) C0 v k =
      bareLin row N Φ s n i j W C0 v k := by
  classical
  set I := predictionIndexSet i j
  set J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z k p => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s k p Z
  set J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z k p => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s k p Z
  have hJ0 : ∀ k p, k ∈ I → p ∈ I →
      J0 (Function.update W j z) k p = J0 W k p := by
    intro k p hk hp
    simpa [J0, predictionJMatrix] using
      m2_predictionJMatrix_update_of_ne row (signB row N) Φ s j W z
        (mem_predictionIndexSet.mp hk).2 (mem_predictionIndexSet.mp hp).2
  have hJ1 : ∀ k p, k ∈ I → p ∈ I →
      J1 (Function.update W j z) k p = J1 W k p := by
    intro k p hk hp
    simpa [J1, predictionJMatrix] using
      m2_predictionJMatrix_update_of_ne row (signBPrime row N) Φ s j W z
        (mem_predictionIndexSet.mp hk).2 (mem_predictionIndexSet.mp hp).2
  let vC : Config N → Fin N → ℝ := fun _ q => v q
  have hv : ∀ p, p ∈ I → vC (Function.update W j z) p = vC W p :=
    fun _ _ => rfl
  have hpow : ∀ r : ℕ, ∀ q, q ∈ I →
      predictionBStarPow (J0 (Function.update W j z)) I r
          (vC (Function.update W j z)) q =
        predictionBStarPow (J0 W) I r (vC W) q :=
    fun r => m2_predictionBStarPow_update_of_ne W z hJ0 hv r
  let vSum : Config N → Fin N → ℝ := fun Z q =>
    ∑ r ∈ Finset.range (n - 1), predictionBStarPow (J0 Z) I r (vC Z) q
  have hvSum : ∀ q, q ∈ I → vSum (Function.update W j z) q = vSum W q := by
    intro q hq
    exact Finset.sum_congr rfl fun r _ => hpow r q hq
  let vTail : Config N → Fin N → ℝ := fun Z q =>
    predictionBStarPow (J0 Z) I (n - 1) (vC Z) q
  have hvTail : ∀ q, q ∈ I → vTail (Function.update W j z) q = vTail W q :=
    fun q hq => hpow (n - 1) q hq
  have hB1 := m2_predictionBStar_update_of_ne W z hJ1 hvSum hk
  have hBt := m2_predictionBStar_update_of_ne W z hJ1 hvTail hk
  rw [bareLin_eq_formula, bareLin_eq_formula]
  change v k + predictionBStar (J1 (Function.update W j z)) I
      (vSum (Function.update W j z)) k +
      C0 * predictionBStar (J1 (Function.update W j z)) I
        (vTail (Function.update W j z)) k =
    v k + predictionBStar (J1 W) I (vSum W) k +
      C0 * predictionBStar (J1 W) I (vTail W) k
  rw [hB1, hBt]

/-- `bareCoeff` is invariant under updating the `j`-th mark. -/
lemma bareCoeff_update_of_ne {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (W : Config N) (z : Phase) (C0 : ℝ) (p : Fin N) (hij : i ≠ j) :
    bareCoeff α χ row N Φ s n i j (Function.update W j z) C0 p =
      bareCoeff α χ row N Φ s n i j W C0 p := by
  classical
  unfold bareCoeff
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkne : k ≠ j := (mem_predictionIndexSet.mp hk).2
  have hJ := m2_predictionJMatrix_update_of_ne row (signB row N) Φ s j W z
    hij hkne
  have hF := bareLin_update_of_ne row Φ s n i j W z C0
    (fun q => if q = p then (1 : ℝ) else 0) hk
  simp only [predictionJMatrix] at hJ
  rw [hJ, hF]

/-- Measurability of `bareLin` evaluated on the standard basis vectors. -/
lemma measurable_bareLin_basis {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow)
    (s : ℝ) (n : ℕ) (i j : Fin N) (C0 : ℝ) (p k : Fin N) :
    Measurable (fun Z : Config N => bareLin row N flow.Φ s n i j Z C0
      (fun q => if q = p then (1 : ℝ) else 0) k) := by
  classical
  have hN : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    subst hN0
    exact Fin.elim0 i
  let l0 : ℝ := signB row N
  let l1 : ℝ := signBPrime row N
  have hJ0meas : ∀ a b, Measurable (fun Z : Config N =>
      predictionJMatrix row N l0 flow.Φ s Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1meas : ∀ a b, Measurable (fun Z : Config N =>
      predictionJMatrix row N l1 flow.Φ s Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  set I := predictionIndexSet i j
  let v : Config N → Fin N → ℝ := fun _ q => if q = p then (1 : ℝ) else 0
  have hv : ∀ q, Measurable (fun Z : Config N => v Z q) := fun q => measurable_const
  have hpow : ∀ r : ℕ, ∀ q, Measurable (fun Z : Config N =>
      predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I r (v Z) q) :=
    fun r => m2_measurable_BStarPow (I := I)
      (J := fun Z => predictionJMatrix row N l0 flow.Φ s Z) (v := v) hJ0meas hv r
  have hsum : ∀ q, Measurable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I r (v Z) q) :=
    fun q => Finset.measurable_sum _ fun r _ => hpow r q
  have hB1 : Measurable (fun Z : Config N =>
      predictionBStar (predictionJMatrix row N l1 flow.Φ s Z) I
        (fun q => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I r (v Z) q) k) :=
    m2_measurable_BStar (I := I)
      (J := fun Z => predictionJMatrix row N l1 flow.Φ s Z)
      (v := fun Z q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I r (v Z) q)
      hJ1meas hsum k
  have hpowD : ∀ q, Measurable (fun Z : Config N =>
      predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I (n - 1) (v Z) q) :=
    fun q => hpow (n - 1) q
  have hBt : Measurable (fun Z : Config N =>
      predictionBStar (predictionJMatrix row N l1 flow.Φ s Z) I
        (predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I (n - 1) (v Z)) k) :=
    m2_measurable_BStar (I := I)
      (J := fun Z => predictionJMatrix row N l1 flow.Φ s Z)
      (v := fun Z q => predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I (n - 1) (v Z) q)
      hJ1meas hpowD k
  have hvk : Measurable (fun Z : Config N => v Z k) := hv k
  have hfull : Measurable (fun Z : Config N =>
      v Z k + predictionBStar (predictionJMatrix row N l1 flow.Φ s Z) I
        (fun q => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I r (v Z) q) k +
        C0 * predictionBStar (predictionJMatrix row N l1 flow.Φ s Z) I
          (predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I (n - 1) (v Z)) k) :=
    (hvk.add hB1).add (hBt.const_mul C0)
  have heq : (fun Z : Config N => bareLin row N flow.Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k) =
      fun Z : Config N =>
        v Z k + predictionBStar (predictionJMatrix row N l1 flow.Φ s Z) I
          (fun q => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I r (v Z) q) k +
          C0 * predictionBStar (predictionJMatrix row N l1 flow.Φ s Z) I
            (predictionBStarPow (predictionJMatrix row N l0 flow.Φ s Z) I (n - 1) (v Z)) k := by
    funext Z
    exact (bareLin_eq_formula row flow.Φ s n i j Z C0
      (fun q => if q = p then (1 : ℝ) else 0) k).symm
  rw [heq]
  exact hfull

/-- Measurability of `bareCoeff` in `Z` for fixed `p`. -/
lemma measurable_bareCoeff {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (s : ℝ) (n : ℕ) (i j : Fin N)
    (C0 : ℝ) (p : Fin N) :
    Measurable (fun Z : Config N => bareCoeff α χ row N flow.Φ s n i j Z C0 p) := by
  classical
  have hN : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    subst hN0
    exact Fin.elim0 i
  unfold bareCoeff
  refine measurable_const.mul (Measurable.add measurable_const ?_)
  refine Finset.measurable_sum _ fun k _ => ?_
  have hJ : Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) := by
    have := measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
    simpa [predictionJMatrix] using this
  exact hJ.mul (measurable_bareLin_basis flow row s n i j C0 p k)

lemma predictionVerrBare_eq_bareLin {N : ℕ} (α : ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) :
    predictionVerrBare α χ row N Φ s n i j Z C0 =
      bareLin row N Φ s n i j Z C0
        (fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)) := by
  funext k
  unfold predictionVerrBare bareLin
  rfl

/-- Exact decomposition of `trpredBare` into the `j`-bare forces with
coefficients `bareCoeff`. -/
lemma trpredBare_eq_sum_bareCoeff {N : ℕ} (α : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) :
    trpredBare α f χ row N Φ s n i j Z C0 =
      ∑ p : Fin N, bareCoeff α χ row N Φ s n i j Z C0 p *
        wbpKPair α (Z p) (Z j) := by
  classical
  set I := predictionIndexSet i j
  set K : Fin N → ℝ := fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  set F : Fin N → Fin N → ℝ := fun p k =>
    bareLin row N Φ s n i j Z C0 (fun q => if q = p then (1 : ℝ) else 0) k
  have hL : trpredBare α f χ row N Φ s n i j Z C0 =
      (1 / (N : ℝ)) * wbpKPair α (Z i) (Z j) +
        ∑ k ∈ I, RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
          (∑ p : Fin N, K p * F p k) := by
    unfold trpredBare sourceBare
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [predictionVerrBare_eq_bareLin, bareLin_eq_sum_basis]
  have hcoef : ∀ p : Fin N, bareCoeff α χ row N Φ s n i j Z C0 p *
      wbpKPair α (Z p) (Z j) =
      (if p = i then (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j) else 0) +
        ∑ k ∈ I, (RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
          F p k) * K p := by
    intro p
    unfold bareCoeff
    dsimp only [F, K]
    rw [mul_add, Finset.mul_sum, add_mul, Finset.sum_mul]
    congr 1
    · by_cases hp : p = i
      · subst hp
        simp [mul_assoc]
      · simp [hp]
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hR : (∑ p : Fin N, bareCoeff α χ row N Φ s n i j Z C0 p *
      wbpKPair α (Z p) (Z j)) =
      (1 / (N : ℝ)) * wbpKPair α (Z i) (Z j) +
        ∑ k ∈ I, RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
          (∑ p : Fin N, K p * F p k) := by
    rw [Finset.sum_congr rfl fun p _ => hcoef p,
      Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ i
      (fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j))]
    simp only [Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hL, hR]

/-- The sum of `bareCoeff` reduces to the scalar linear value `bareLin 1`. -/
lemma sum_bareCoeff_eq {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) :
    ∑ p : Fin N, bareCoeff α χ row N Φ s n i j Z C0 p =
      (1 / (N : ℝ)) * (1 + ∑ k ∈ predictionIndexSet i j,
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
          bareLin row N Φ s n i j Z C0 (fun _ => (1 : ℝ)) k) := by
  classical
  set I := predictionIndexSet i j
  set F : Fin N → Fin N → ℝ := fun p k =>
    bareLin row N Φ s n i j Z C0 (fun q => if q = p then (1 : ℝ) else 0) k
  have hlin : ∀ k : Fin N, bareLin row N Φ s n i j Z C0 (fun _ => (1 : ℝ)) k =
      ∑ p : Fin N, F p k := by
    intro k
    have h := bareLin_eq_sum_basis row Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
    simpa [F] using h
  calc ∑ p : Fin N, bareCoeff α χ row N Φ s n i j Z C0 p
      = ∑ p : Fin N, (1 / (N : ℝ)) * ((if p = i then 1 else 0) +
          ∑ k ∈ I, RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
            F p k) := rfl
    _ = (1 / (N : ℝ)) * ∑ p : Fin N, ((if p = i then 1 else 0) +
          ∑ k ∈ I, RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
            F p k) := by
        rw [Finset.mul_sum]
    _ = (1 / (N : ℝ)) * (1 + ∑ k ∈ I,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
            (∑ p : Fin N, F p k)) := by
        congr 1
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_eq']
          simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mul_sum]
    _ = (1 / (N : ℝ)) * (1 + ∑ k ∈ I,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s i k Z *
            bareLin row N Φ s n i j Z C0 (fun _ => (1 : ℝ)) k) := by
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hlin k]

end RieszChaos.ProofsB.S11.M2
