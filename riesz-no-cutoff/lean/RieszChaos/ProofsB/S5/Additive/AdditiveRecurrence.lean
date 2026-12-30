module

public import RieszChaos.ProofsB.S5.Additive.AdditiveDefs
public import RieszChaos.ProofsB.S10.S10Trpred

/-!
# Generalized S10 recurrence with additive initial remainders

This file proves the algebraic S10 recurrence with the remainders
`Rdelta`, `Rtau` of `S5VariationInputAdd`:

* linearity of `B^*` powers;
* the unrolled background bound with the extra propagated term
  `B_1^* (B_0^*)^{n-1} Rdelta`;
* the generalized tested-particle bound `trpred` with the extra term
  `rowJ^n Rtau`;
* specializations to the old `S5VariationInput` at zero remainder, which
  recover the old S10 bounds (`predictionVerr`, `trpred_of_S5`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Linearity of powers of `B^*` -/

lemma predictionBStar_zero_vec {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N)) :
    predictionBStar J I (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext k
  simp [predictionBStar]

lemma predictionBStarPow_zero_vec {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (r : ℕ) :
    predictionBStarPow J I r (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change predictionBStar J I (predictionBStarPow J I r (fun _ => (0 : ℝ))) =
        fun _ => 0
      rw [ih]
      exact predictionBStar_zero_vec J I

lemma predictionBStarPow_add_vec {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (r : ℕ) (u v : Fin N → ℝ) :
    predictionBStarPow J I r (fun k => u k + v k) =
      fun k => predictionBStarPow J I r u k + predictionBStarPow J I r v k := by
  induction r with
  | zero => rfl
  | succ r ih =>
      funext k
      change predictionBStar J I (predictionBStarPow J I r (fun k => u k + v k)) k = _
      rw [ih]
      exact congrFun (predictionBStar_add J I (predictionBStarPow J I r u)
        (predictionBStarPow J I r v)) k

lemma predictionBStarPow_smul_vec {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (r : ℕ) (c : ℝ) (v : Fin N → ℝ) :
    predictionBStarPow J I r (fun k => c * v k) =
      fun k => c * predictionBStarPow J I r v k := by
  induction r with
  | zero => rfl
  | succ r ih =>
      funext k
      change predictionBStar J I (predictionBStarPow J I r (fun k => c * v k)) k = _
      rw [ih]
      exact congrFun (predictionBStar_smul J I c (predictionBStarPow J I r v)) k

/-! ## Background recurrence with an initial remainder -/

/-- Unrolling `seq (t+1) ≤ Wb + B^* seq t` with initial datum
`seq 0 k ≤ D0 Δ k + R k`. -/
theorem background_recurrence_iterate_add
    {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p)
    (Wb Δ R : Fin N → ℝ) (D0 : ℝ) (seq : ℕ → Fin N → ℝ) (m : ℕ)
    (hzero : ∀ k ∈ I, seq 0 k ≤ D0 * Δ k + R k)
    (hstep : ∀ t < m, ∀ k ∈ I,
      seq (t + 1) k ≤ Wb k + predictionBStar J I (seq t) k)
    (t : ℕ) (ht : t ≤ m) :
    ∀ k ∈ I, seq t k ≤
      (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb k) +
        D0 * predictionBStarPow J I t Δ k +
        predictionBStarPow J I t R k := by
  let Δ' : Fin N → ℝ := fun k => D0 * Δ k + R k
  have hzero' : ∀ k ∈ I, seq 0 k ≤ 1 * Δ' k := by
    intro k hk
    simpa [Δ'] using hzero k hk
  have hmain := background_recurrence_iterate J I hJ Wb Δ' 1 seq m hzero' hstep t ht
  intro k hk
  have hk' := hmain k hk
  have hfun : predictionBStarPow J I t Δ' =
      fun p => D0 * predictionBStarPow J I t Δ p + predictionBStarPow J I t R p := by
    funext p
    have h1 := congrFun (predictionBStarPow_add_vec J I t (fun q => D0 * Δ q) R) p
    have h2 := congrFun (predictionBStarPow_smul_vec J I t D0 Δ) p
    change predictionBStarPow J I t (fun q => D0 * Δ q + R q) p = _
    rw [h1, h2]
  rw [hfun] at hk'
  calc seq t k
      ≤ (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb k) +
          (D0 * predictionBStarPow J I t Δ k +
            predictionBStarPow J I t R k) := by simpa [one_mul] using hk'
    _ = (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb k) +
          D0 * predictionBStarPow J I t Δ k +
          predictionBStarPow J I t R k := by ring

/-- The final background error with the extra propagated remainder
`B_1^* (B_0^*)^{n-1} R`. -/
theorem background_bound_of_iterate_add
    {N : ℕ} {J0 J1 : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p)
    (hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p)
    (Wb Wbp Δ R : Fin N → ℝ) (D0 : ℝ) (seq : ℕ → Fin N → ℝ) (n : ℕ) (_hn : 2 ≤ n)
    (hzero : ∀ k ∈ I, seq 0 k ≤ D0 * Δ k + R k)
    (hstep : ∀ t < n - 1, ∀ k ∈ I,
      seq (t + 1) k ≤ Wb k + predictionBStar J0 I (seq t) k)
    (hfinal : ∀ k ∈ I, seq n k ≤ Wbp k + predictionBStar J1 I (seq (n - 1)) k) :
    ∀ k ∈ I, seq n k ≤
      Wbp k + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
      + D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k
      + predictionBStar J1 I (predictionBStarPow J0 I (n - 1) R) k := by
  let Δ' : Fin N → ℝ := fun k => D0 * Δ k + R k
  have hzero' : ∀ k ∈ I, seq 0 k ≤ 1 * Δ' k := by
    intro k hk
    simpa [Δ'] using hzero k hk
  have hmain := background_bound_of_iterate hJ0 hJ1 Wb Wbp Δ' 1 seq n _hn
    hzero' hstep hfinal
  intro k hk
  have hk' := hmain k hk
  have hfun : predictionBStarPow J0 I (n - 1) Δ' =
      fun p => D0 * predictionBStarPow J0 I (n - 1) Δ p +
        predictionBStarPow J0 I (n - 1) R p := by
    funext p
    have h1 := congrFun (predictionBStarPow_add_vec J0 I (n - 1)
      (fun q => D0 * Δ q) R) p
    have h2 := congrFun (predictionBStarPow_smul_vec J0 I (n - 1) D0 Δ) p
    change predictionBStarPow J0 I (n - 1) (fun q => D0 * Δ q + R q) p = _
    rw [h1, h2]
  rw [hfun] at hk'
  have hfun2 : predictionBStar J1 I
        (fun p => D0 * predictionBStarPow J0 I (n - 1) Δ p +
          predictionBStarPow J0 I (n - 1) R p) =
      fun k => D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k +
        predictionBStar J1 I (predictionBStarPow J0 I (n - 1) R) k := by
    funext k'
    have h1 := congrFun (predictionBStar_add J1 I
      (fun p => D0 * predictionBStarPow J0 I (n - 1) Δ p)
      (predictionBStarPow J0 I (n - 1) R)) k'
    have h2 := congrFun (predictionBStar_smul J1 I D0
      (predictionBStarPow J0 I (n - 1) Δ)) k'
    rw [h1, h2]
  rw [hfun2] at hk'
  simpa [one_mul, add_assoc, add_left_comm, add_comm] using hk'

/-! ## Propagated error vector with the remainder -/

/-- `predictionVerr` plus the propagated remainder
`B_1^* (B_0^*)^{n-1} R`. -/
noncomputable def predictionVerrAdd (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) (R : Fin N → ℝ) : Fin N → ℝ :=
  fun k => predictionVerr α f χ row N Φ s n i j Z Cdelta k
    + predictionBStar (fun k p => predictionJ row N (signBPrime row N) Φ s k p Z)
        (predictionIndexSet i j)
        (predictionBStarPow (fun k p => predictionJ row N (signB row N) Φ s k p Z)
          (predictionIndexSet i j) (n - 1) R) k

theorem predictionVerrAdd_zero (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) :
    predictionVerrAdd α f χ row N Φ s n i j Z Cdelta (fun _ => (0 : ℝ)) =
      predictionVerr α f χ row N Φ s n i j Z Cdelta := by
  funext k
  unfold predictionVerrAdd
  have hpow := predictionBStarPow_zero_vec
    (fun k p => predictionJ row N (signB row N) Φ s k p Z)
    (predictionIndexSet i j) (n - 1)
  rw [hpow, predictionBStar_zero_vec]
  simp

/-- The propagated background error with the remainder dominates the final
background variation. -/
theorem background_bound_of_S5_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j,
      hS5.delta n k ≤
        predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let J1 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z
  let Wb : Fin N → ℝ :=
    fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ :=
    fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p hk hp
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p hk hp
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hzero : ∀ k ∈ I, hS5.delta 0 k ≤ C0 * Δ k + hS5.Rdelta k := by
    intro k hk
    simpa [Δ] using hS5.delta_zero k hk
  have hcoarse : ∀ t < n - 1, ∀ k ∈ I,
      hS5.delta (t + 1) k ≤ Wb k + predictionBStar J0 I (hS5.delta t) k := by
    intro t ht k hk
    simpa [Wb, J0, I] using hS5.delta_coarse t ht k hk
  have hfinal : ∀ k ∈ I,
      hS5.delta n k ≤ Wbp k + predictionBStar J1 I (hS5.delta (n - 1)) k := by
    intro k hk
    simpa [Wbp, J1, I] using hS5.delta_final k hk
  have hbd := background_bound_of_iterate_add hJ0nn hJ1nn Wb Wbp Δ hS5.Rdelta C0
    hS5.delta n hn hzero hcoarse hfinal
  intro k hk
  have hkbd := hbd k hk
  unfold predictionVerrAdd predictionVerr
  simpa [I, J0, J1, Wb, Wbp, Δ] using hkbd

/-- Pointwise bound on the actual final background variation with the
additive remainder. -/
theorem background_variation_le_Verr_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row flow.Φ n s N i j n k u Z) u ≤
        predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
  intro k hk u hu
  exact le_trans (hS5.delta_bounds n k hk u hu)
    (background_bound_of_S5_add hrow hN hn hS5 k hk)

/-! ## Tested recurrence and `trpred` with a remainder -/

lemma tested_recurrence_iterate_add (S tau0 R rowJ : ℝ) (m : ℕ) (tau : ℕ → ℝ)
    (hrowJ : 0 ≤ rowJ) (hzero : tau 0 ≤ tau0 + R)
    (hstep : ∀ t < m, tau (t + 1) ≤ S + rowJ * tau t) :
    ∀ t ≤ m, tau t ≤ (∑ r ∈ Finset.range t, rowJ ^ r) * S +
      rowJ ^ t * tau0 + rowJ ^ t * R := by
  intro t ht
  have h := tested_recurrence_iterate S (tau0 + R) rowJ m tau hrowJ hzero hstep t ht
  rw [mul_add] at h
  linarith

/-- The generalized tested-particle variation bound `eq:trpred` with the
initial remainder `Rtau` propagated as `rowJ^n Rtau`, and the background
remainder propagated in `predictionVerrAdd`. -/
theorem trpred_of_S5_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0')
    (hrowJ_le : predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ 1 / 2)
    (htail : C0' * (predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ))) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
        2 * (predictionSource α χ row N i j Z +
          ∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
        + ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖
        + (predictionRowSum
            (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) ^ n * hS5.Rtau := by
  let I := predictionIndexSet i j
  let Jb : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let rowJ : ℝ := predictionRowSum Jb I i
  let Δi : ℝ := ‖predictionDelta α f s N Z i‖
  have hJrow_nn : 0 ≤ rowJ := by
    unfold rowJ predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hgeom : (∑ r ∈ Finset.range n, rowJ ^ r) ≤ 2 :=
    geom_sum_le_two hJrow_nn hrowJ_le n
  have hsum_delta_nn : 0 ≤ ∑ k ∈ I,
      predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k := by
    refine Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (hS5.delta_nonneg n k hk)
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  have hS_nn : 0 ≤ predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k :=
    add_nonneg hsource_nn hsum_delta_nn
  have hit := tested_recurrence_iterate_add
    (predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k)
    (C0' * Δi) hS5.Rtau rowJ n hS5.tau hJrow_nn
    (by simpa [Δi] using hS5.tau_zero)
    (fun t ht => by
      simpa [rowJ, Jb, I] using hS5.tau_step t ht)
    n le_rfl
  have hdelta_le_verr : ∀ k ∈ I, hS5.delta n k ≤
      predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k :=
    background_bound_of_S5_add hrow hN hn hS5
  have hsum_le : ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hdelta_le_verr k hk)
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
  have hS_le : predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      predictionSource α χ row N i j Z +
        ∑ k ∈ I,
          predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
    linarith [hsum_le]
  have hfirst : (∑ r ∈ Finset.range n, rowJ ^ r) *
        (predictionSource α χ row N i j Z +
          ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k) ≤
      2 * (predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k) := by
    have hm := mul_le_mul_of_nonneg_right hgeom hS_nn
    linarith
  have hsecond : rowJ ^ n * (C0' * Δi) ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
    have hDelta_nn : 0 ≤ Δi := norm_nonneg _
    calc rowJ ^ n * (C0' * Δi)
        = (C0' * rowJ ^ n) * Δi := by ring_nf
      _ ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi :=
          mul_le_mul_of_nonneg_right (by simpa [rowJ, Jb, I] using htail) hDelta_nn
  have hbound_tau : hS5.tau n ≤
      2 * (predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
        + ((N : ℝ) ^ (-100 : ℝ)) * Δi + rowJ ^ n * hS5.Rtau := by
    calc hS5.tau n
        ≤ (∑ r ∈ Finset.range n, rowJ ^ r) *
            (predictionSource α χ row N i j Z +
              ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
                hS5.delta n k) + rowJ ^ n * (C0' * Δi) +
            rowJ ^ n * hS5.Rtau := hit
      _ ≤ 2 * (predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
              hS5.delta n k) + ((N : ℝ) ^ (-100 : ℝ)) * Δi +
            rowJ ^ n * hS5.Rtau := by linarith [hfirst, hsecond]
      _ ≤ 2 * (predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
            + ((N : ℝ) ^ (-100 : ℝ)) * Δi + rowJ ^ n * hS5.Rtau := by
            have h2 := mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 2)
            linarith
  intro u hu
  exact le_trans (hS5.tau_bounds n u hu) hbound_tau

end RieszChaos.ProofsB.S5Additive
