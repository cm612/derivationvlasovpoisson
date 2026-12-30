module

public import RieszChaos.ProofsB.S11.M2.M2BareInt

/-!
# m2: the `i`-free decomposition of `predictionVerrSoft`

`m2WNoIJ` removes both `i` and `j` from the source vector, `m2DeltaNoIJ`
removes both marks from the initial discrepancy, and `m2VerrNoIJ` is the
propagated error built from these.  We record the two pointwise
comparisons

* `VerrSoft ≤ VerrNoIJ + bareLin(force of i)`;
* `VerrNoIJ ≤ VerrNoJ + C0 B1^*(B0^*)^{n-1}(force of i + force of j)`,
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

/-- `W^{l,-i,-j}_k`: the `Q`-closeness source with both `i` and `j` omitted. -/
noncomputable def m2WNoIJ (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ p ∈ (predictionIndexSet i j).erase k,
      ‖rieszKernel α (position (Z k) - position (Z p)) -
        predictionQ α χ row N lval
          (position (Z k) - position (Z p))
          (velocity (Z k) - velocity (Z p))‖

/-- `Δ^{-i,-j}_k`: the initial discrepancy with both `i` and `j` omitted. -/
noncomputable def m2DeltaNoIJ (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ)
    (i j k : Fin N) (Z : Config N) : Pos :=
  (1 / (N : ℝ)) • ∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
      rieszKernel α (position (Z k) - position (Z l)) -
    rieszField α f s (position (Z k))

/-- The propagated error built from the `i`- and `j`-free sources. -/
noncomputable def m2VerrNoIJ (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 := predictionJMatrix row N (signB row N) Φ s Z
  let J1 := predictionJMatrix row N (signBPrime row N) Φ s Z
  let Wb : Fin N → ℝ := fun k => m2WNoIJ α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => m2WNoIJ α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖m2DeltaNoIJ α f s N i j k Z‖
  fun k => Wbp k
    + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
    + C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k

/-- The bare force vector `v_k = N⁻¹ |K(x_k - x_i)|` directed at `i`. -/
noncomputable def m2ForceVI (α : ℝ) (N : ℕ) (i : Fin N) (Z : Config N) : Fin N → ℝ :=
  fun k => (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i)

/-- The bare force vector `v_k = N⁻¹ |K(x_k - x_j)|` directed at `j`. -/
noncomputable def m2ForceVJ (α : ℝ) (N : ℕ) (j : Fin N) (Z : Config N) : Fin N → ℝ :=
  fun k => (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j)

lemma m2_predictionBStarPow_mono {N : ℕ} {J : Fin N → Fin N → ℝ}
    {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p) {u v : Fin N → ℝ}
    (huv : ∀ p ∈ I, u p ≤ v p) (r : ℕ) :
    ∀ k ∈ I, predictionBStarPow J I r u k ≤ predictionBStarPow J I r v k := by
  induction r with
  | zero => intro k hk; exact huv k hk
  | succ r ih =>
      intro k hk
      exact predictionBStar_mono hJ (fun p hp => ih p hp) k hk

lemma m2WNoIJ_add_force
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} (lval : ℝ)
    (i j k : Fin N) (Z : Config N) :
    predictionWNoJ α χ row N lval i j k Z =
      m2WNoIJ α χ row N lval i j k Z +
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by
  unfold predictionWNoJ m2WNoIJ wbpKPair
  ring

lemma m2DeltaNoJ_eq_noIJ_add
    {α : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ) (N : ℕ) (i j k : Fin N)
    (Z : Config N) (hki : k ≠ i) (hij : i ≠ j) :
    predictionDeltaNoJ α f s N j Z k =
      m2DeltaNoIJ α f s N i j k Z +
        (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i)) := by
  unfold predictionDeltaNoJ newtonAccelNoJ m2DeltaNoIJ
  have hmem : i ∈ (Finset.univ.erase k).erase j := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨hij, Ne.symm hki, Finset.mem_univ i⟩
  have hsplit : (∑ l ∈ (Finset.univ.erase k).erase j,
        rieszKernel α (position (Z k) - position (Z l))) =
      rieszKernel α (position (Z k) - position (Z i)) +
        ∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
          rieszKernel α (position (Z k) - position (Z l)) := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsplit, smul_add]
  abel

lemma m2DeltaNoIJ_norm_le_noJ_add
    {α : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ) (N : ℕ) (i j k : Fin N)
    (Z : Config N) (hki : k ≠ i) (hij : i ≠ j) :
    ‖m2DeltaNoIJ α f s N i j k Z‖ ≤
      ‖predictionDeltaNoJ α f s N j Z k‖ +
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by
  have hEq := m2DeltaNoJ_eq_noIJ_add (α := α) (f := f) s N i j k Z hki hij
  have hsub : m2DeltaNoIJ α f s N i j k Z =
      predictionDeltaNoJ α f s N j Z k -
        (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i)) := by
    rw [hEq]; abel
  rw [hsub]
  have hnorm : ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i))‖ =
      (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by
    unfold wbpKPair
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖predictionDeltaNoJ α f s N j Z k -
          (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i))‖
      ≤ ‖predictionDeltaNoJ α f s N j Z k‖ +
          ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i))‖ :=
        norm_sub_le _ _
    _ = ‖predictionDeltaNoJ α f s N j Z k‖ +
          (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by rw [hnorm]

lemma m2DeltaNoJ_norm_le_noIJ_add
    {α : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ) (N : ℕ) (i j k : Fin N)
    (Z : Config N) (hki : k ≠ i) (hij : i ≠ j) :
    ‖predictionDeltaNoJ α f s N j Z k‖ ≤
      ‖m2DeltaNoIJ α f s N i j k Z‖ +
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by
  have hEq := m2DeltaNoJ_eq_noIJ_add (α := α) (f := f) s N i j k Z hki hij
  rw [hEq]
  have hnorm : ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i))‖ =
      (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by
    unfold wbpKPair
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖m2DeltaNoIJ α f s N i j k Z +
          (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i))‖
      ≤ ‖m2DeltaNoIJ α f s N i j k Z‖ +
          ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z i))‖ :=
        norm_add_le _ _
    _ = ‖m2DeltaNoIJ α f s N i j k Z‖ +
          (1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) := by rw [hnorm]

lemma m2DeltaNoIJ_norm_le_full_add
    {α : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ) (N : ℕ) (i j k : Fin N)
    (Z : Config N) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    ‖m2DeltaNoIJ α f s N i j k Z‖ ≤
      ‖predictionDelta α f s N Z k‖ +
        ((1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) +
          (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j)) := by
  have h1 := m2DeltaNoIJ_norm_le_noJ_add (α := α) (f := f) s N i j k Z hki hij
  have h2 : ‖predictionDeltaNoJ α f s N j Z k‖ ≤
      ‖predictionDelta α f s N Z k‖ +
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by
    have hEq := m2_predictionDelta_eq_noJ_add (α := α) (f := f) s N j Z k hkj
    have hsub : predictionDeltaNoJ α f s N j Z k =
        predictionDelta α f s N Z k -
          (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j)) := by
      rw [hEq]; abel
    rw [hsub]
    have hnorm : ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j))‖ =
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by
      unfold wbpKPair
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖predictionDelta α f s N Z k -
            (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j))‖
        ≤ ‖predictionDelta α f s N Z k‖ +
            ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j))‖ :=
          norm_sub_le _ _
      _ = ‖predictionDelta α f s N Z k‖ +
            (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by rw [hnorm]
  linarith

/-- Pointwise comparison of the soft error with the `i`-free part plus the
bare force of `i`. -/
lemma m2VerrSoft_le_noIJ_add_iForce
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    (hij : i ≠ j) {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k ≤
      m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k +
        bareLin row N flow.Φ s n i j Z C0
          (m2ForceVI α N i Z) k := by
  classical
  set I := predictionIndexSet i j
  set J0 := predictionJMatrix row N (signB row N) flow.Φ s Z
  set J1 := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
  have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
  let WbS : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let WbpS : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let WbIJ : Fin N → ℝ := fun p => m2WNoIJ α χ row N (signB row N) i j p Z
  let WbpIJ : Fin N → ℝ := fun p => m2WNoIJ α χ row N (signBPrime row N) i j p Z
  let ΔS : Fin N → ℝ := fun p => ‖predictionDeltaNoJ α f s N j Z p‖
  let ΔIJ : Fin N → ℝ := fun p => ‖m2DeltaNoIJ α f s N i j p Z‖
  let v : Fin N → ℝ := m2ForceVI α N i Z
  have hv : ∀ p, v p = (1 / (N : ℝ)) * wbpKPair α (Z p) (Z i) := fun p => rfl
  have hWb : WbS = fun p => WbIJ p + v p := by
    funext p
    exact m2WNoIJ_add_force (signB row N) i j p Z
  have hWbp : WbpS = fun p => WbpIJ p + v p := by
    funext p
    exact m2WNoIJ_add_force (signBPrime row N) i j p Z
  have hDelta : ∀ p ∈ I, ΔS p ≤ ΔIJ p + v p := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hp).1
    have h := m2DeltaNoJ_norm_le_noIJ_add (α := α) (f := f) s N i j p Z
      hpi hij
    simpa [ΔS, ΔIJ, v, m2ForceVI] using h
  -- powers
  have hpow_add : ∀ r : ℕ, predictionBStarPow J0 I r WbS =
      fun q => predictionBStarPow J0 I r WbIJ q + predictionBStarPow J0 I r v q := by
    intro r
    rw [hWb, m2_predictionBStarPow_add_vec J0 I WbIJ v r]
  have hsum_split : (fun q => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r WbS q) =
      fun q => (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbIJ q) +
        (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v q) := by
    funext q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => congrFun (hpow_add r) q
  have hB1split : predictionBStar J1 I
        (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbS q) k =
      predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbIJ q) k +
        predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v q) k := by
    rw [hsum_split]
    exact congrFun (predictionBStar_add J1 I _ _) k
  have htail_le : ∀ q ∈ I, predictionBStarPow J0 I (n - 1) ΔS q ≤
      (fun q => predictionBStarPow J0 I (n - 1) ΔIJ q +
        predictionBStarPow J0 I (n - 1) v q) q := by
    intro q hq
    have hmono := m2_predictionBStarPow_mono hJ0nn hDelta (n - 1) q hq
    have hadd := m2_predictionBStarPow_add_vec J0 I ΔIJ v (n - 1)
    rwa [hadd] at hmono
  have hB1tail_le : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔS) k ≤
      predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔIJ) k +
        predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
    have hmono := predictionBStar_mono hJ1nn htail_le k hk
    have hadd := congrFun (predictionBStar_add J1 I
      (predictionBStarPow J0 I (n - 1) ΔIJ)
      (predictionBStarPow J0 I (n - 1) v)) k
    rw [hadd] at hmono
    exact hmono
  -- unfold both sides
  have hLIJ : m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k =
      WbpIJ k +
        predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbIJ q) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔIJ) k := rfl
  have hLSoft : predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k =
      WbpS k + predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbS q) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔS) k := rfl
  have hBL : bareLin row N flow.Φ s n i j Z C0 v k =
      v k + predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v q) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k := by
    rw [bareLin_eq_formula]
  have hWbp_le : WbpS k ≤ WbpIJ k + v k := by
    have := congrFun hWbp k
    linarith
  have htail_mul := mul_le_mul_of_nonneg_left hB1tail_le hC0
  linarith [hWbp_le, hB1split, htail_mul, hBL, hLIJ, hLSoft]

/-- Pointwise comparison of the `i`-free propagated error with `VerrNoJ`
plus the bare-force tails of `i` and `j`. -/
lemma m2VerrNoIJ_le_noJ_add_tailForce
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    (hij : i ≠ j) {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k ≤
      predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k +
        C0 * predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow
            (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) (n - 1)
            (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p)) k := by
  classical
  set I := predictionIndexSet i j
  set J0 := predictionJMatrix row N (signB row N) flow.Φ s Z
  set J1 := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
  have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
  let WbS : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let WbpS : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let WbIJ : Fin N → ℝ := fun p => m2WNoIJ α χ row N (signB row N) i j p Z
  let WbpIJ : Fin N → ℝ := fun p => m2WNoIJ α χ row N (signBPrime row N) i j p Z
  let ΔFull : Fin N → ℝ := fun p => ‖predictionDelta α f s N Z p‖
  let ΔIJ : Fin N → ℝ := fun p => ‖m2DeltaNoIJ α f s N i j p Z‖
  let fsum : Fin N → ℝ := fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p
  have hWb_le : ∀ p ∈ I, WbIJ p ≤ WbS p := by
    intro p _
    have h := m2WNoIJ_add_force (α := α) (χ := χ) (row := row) (signB row N) i j p Z
    have hnn : 0 ≤ (1 / (N : ℝ)) * wbpKPair α (Z p) (Z i) := by
      unfold wbpKPair; positivity
    linarith
  have hWbp_le : ∀ p ∈ I, WbpIJ p ≤ WbpS p := by
    intro p _
    have h := m2WNoIJ_add_force (α := α) (χ := χ) (row := row) (signBPrime row N) i j p Z
    have hnn : 0 ≤ (1 / (N : ℝ)) * wbpKPair α (Z p) (Z i) := by
      unfold wbpKPair; positivity
    linarith
  have hDelta : ∀ p ∈ I, ΔIJ p ≤ ΔFull p + fsum p := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hp).1
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hp).2
    have h := m2DeltaNoIJ_norm_le_full_add (α := α) (f := f) s N i j p Z
      hpi hpj hij
    simpa [ΔIJ, ΔFull, fsum, m2ForceVI, m2ForceVJ] using h
  -- monotonicity in the sources
  have hWbpow : ∀ r : ℕ, ∀ q ∈ I,
      predictionBStarPow J0 I r WbIJ q ≤ predictionBStarPow J0 I r WbS q :=
    fun r => m2_predictionBStarPow_mono hJ0nn hWb_le r
  have hWbp_le_k : WbpIJ k ≤ WbpS k := hWbp_le k hk
  have hB1Wb : predictionBStar J1 I
        (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbIJ q) k ≤
      predictionBStar J1 I
        (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbS q) k := by
    refine predictionBStar_mono hJ1nn (fun q hq => ?_) k hk
    exact Finset.sum_le_sum fun r _ => hWbpow r q hq
  have htail_le : ∀ q ∈ I, predictionBStarPow J0 I (n - 1) ΔIJ q ≤
      (fun q => predictionBStarPow J0 I (n - 1) ΔFull q +
        predictionBStarPow J0 I (n - 1) fsum q) q := by
    intro q hq
    have hmono := m2_predictionBStarPow_mono hJ0nn hDelta (n - 1) q hq
    have hadd := m2_predictionBStarPow_add_vec J0 I ΔFull fsum (n - 1)
    rwa [hadd] at hmono
  have hB1tail : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔIJ) k ≤
      predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔFull) k +
        predictionBStar J1 I (predictionBStarPow J0 I (n - 1) fsum) k := by
    have hmono := predictionBStar_mono hJ1nn htail_le k hk
    have hadd := congrFun (predictionBStar_add J1 I
      (predictionBStarPow J0 I (n - 1) ΔFull)
      (predictionBStarPow J0 I (n - 1) fsum)) k
    rw [hadd] at hmono
    exact hmono
  have hLIJ : m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k =
      WbpIJ k + predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbIJ q) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔIJ) k := rfl
  have hLNoJ : predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k =
      WbpS k + predictionBStar J1 I
          (fun q => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r WbS q) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) ΔFull) k := rfl
  have htail_mul := mul_le_mul_of_nonneg_left hB1tail hC0
  linarith [hWbp_le_k, hB1Wb, htail_mul, hLIJ, hLNoJ]

end RieszChaos.ProofsB.S11.M2
