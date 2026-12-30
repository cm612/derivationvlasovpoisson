module

public import RieszChaos.ProofsB.S11.M2.M2CoordRegCore

/-!
# m2: regularity of the `i`-free error `m2VerrNoIJ`

Nonnegativity, measurability, `i`- and `j`-independence and integrability
of `m2WNoIJ`, `m2DeltaNoIJ` and `m2VerrNoIJ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Integrability of each component of `m2VerrNoIJ`. -/
lemma m2VerrNoIJ_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) (hij : i ≠ j) :
    ∀ k, k ∈ predictionIndexSet i j →
      Integrable (fun Z : Config N =>
        m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
        (productLaw f s N) := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z k =>
    m2WNoIJ α χ row N (signBPrime row N) i j k Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖m2DeltaNoIJ α f s N i j p Z‖
  have hJ0 : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1 : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let Cj1 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))))
  have hCj00 : 0 ≤ Cj0 := m2CJ_nonneg' row hN (signB_pos' row hN)
  have hCj10 : 0 ≤ Cj1 := m2CJ_nonneg' row hN (signBPrime_pos' row hN)
  have hJ0bd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := fun a b Z =>
    RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound (flow := flow) (s := s)
      hframe hrow hN (Or.inl rfl) hs a b Z
  have hJ1bd : ∀ a b (Z : Config N), ‖J1 Z a b‖ ≤ Cj1 := fun a b Z =>
    RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound (flow := flow) (s := s)
      hframe hrow hN (Or.inr rfl) hs a b Z
  have hWbInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wb Z p)
      (productLaw f s N) := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    have hWNoJ := integrable_predictionWNoJ_productLaw hbase hframe hχ row hrow hα
      hs hN i j p hpi
    have hmeas : AEStronglyMeasurable (fun Z : Config N => Wb Z p)
        (productLaw f s N) :=
      (m2WNoIJ_measurable hχ row N (signB row N) i j p).aestronglyMeasurable
    refine Integrable.mono' hWNoJ hmeas (Eventually.of_forall fun Z => ?_)
    have hnn : 0 ≤ Wb Z p := m2WNoIJ_nonneg _ _ _ _ _ i j p Z
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hEq := m2WNoIJ_add_force (α := α) (χ := χ) (row := row) (signB row N) i j p Z
    have hforce : 0 ≤ (1 / (N : ℝ)) * wbpKPair α (Z p) (Z i) := by
      unfold wbpKPair; positivity
    linarith
  have hWbpInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wbp Z p)
      (productLaw f s N) := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    have hWNoJ := integrable_wbp_noJ (α := α) (T := T) (f := f)
      hbase hχ (row := row) hrow hα hα2 hN i j hsprof hpI
    have hmeas : AEStronglyMeasurable (fun Z : Config N => Wbp Z p)
        (productLaw f s N) :=
      (m2WNoIJ_measurable hχ row N (signBPrime row N) i j p).aestronglyMeasurable
    refine Integrable.mono' hWNoJ hmeas (Eventually.of_forall fun Z => ?_)
    have hnn : 0 ≤ Wbp Z p := m2WNoIJ_nonneg _ _ _ _ _ i j p Z
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hEq := m2WNoIJ_add_force (α := α) (χ := χ) (row := row)
      (signBPrime row N) i j p Z
    have hforce : 0 ≤ (1 / (N : ℝ)) * wbpKPair α (Z p) (Z i) := by
      unfold wbpKPair; positivity
    linarith
  have hDInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => D Z p)
      (productLaw f s N) := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hpI).2
    exact m2DeltaNoIJ_integrable hbase hα hα2 hs N i j p
      hpi hpj hij
  have hpowWb : ∀ r : ℕ, ∀ q, q ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (Wb Z) q) (productLaw f s N) :=
    fun r => m2_integrable_BStarPow (I := I) (J := J0) (v := Wb)
      hJ0 Cj0 hCj00 hJ0bd hWbInt r
  have hsumInt : ∀ p, p ∈ I → Integrable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (Wb Z) p)
      (productLaw f s N) := by
    intro p hp
    exact integrable_finset_sum' (Finset.range (n - 1))
      (fun r _ => hpowWb r p hp)
  have hB1Int := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (Wb Z) p)
    hJ1 Cj1 hCj10 hJ1bd hsumInt hk
  have hpowD := m2_integrable_BStarPow (I := I) (J := J0) (v := D)
    hJ0 Cj0 hCj00 hJ0bd hDInt (n - 1)
  have hBtInt := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (D Z) p)
    hJ1 Cj1 hCj10 hJ1bd (fun p hp => hpowD p hp) hk
  have hWbpK : Integrable (fun Z : Config N => Wbp Z k) (productLaw f s N) :=
    hWbpInt k hk
  have hint : Integrable (fun Z : Config N =>
      Wbp Z k +
        predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (Wb Z) p) k +
        C0 * predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (D Z)) k)
      (productLaw f s N) :=
    (hWbpK.add hB1Int).add (hBtInt.const_mul C0)
  have hEqfun : (fun Z : Config N => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k) =
      fun Z : Config N =>
        Wbp Z k +
          predictionBStar (J1 Z) I
            (fun p => ∑ r ∈ Finset.range (n - 1),
              predictionBStarPow (J0 Z) I r (Wb Z) p) k +
          C0 * predictionBStar (J1 Z) I
            (predictionBStarPow (J0 Z) I (n - 1) (D Z)) k := rfl
  rw [hEqfun]
  exact hint

/-- `m2VerrNoIJ` at an index of `I` is invariant under updating mark `i`. -/
lemma m2VerrNoIJ_update_i
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (W : Config N) (z : Phase) {C0 : ℝ} :
    ∀ k, k ∈ predictionIndexSet i j →
      m2VerrNoIJ α f χ row N flow.Φ s n i j (Function.update W i z) C0 k =
        m2VerrNoIJ α f χ row N flow.Φ s n i j W C0 k := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signBPrime row N) i j p Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖m2DeltaNoIJ α f s N i j p Z‖
  have hJ0 : ∀ a b, a ∈ I → b ∈ I →
      J0 (Function.update W i z) a b = J0 W a b := by
    intro a b ha hb
    have haI : a ∈ predictionIndexSet i j := by simpa [I] using ha
    have hbI : b ∈ predictionIndexSet i j := by simpa [I] using hb
    exact m2_predictionJMatrix_update_of_ne row (signB row N) flow.Φ s i W z
      (mem_predictionIndexSet.mp haI).1 (mem_predictionIndexSet.mp hbI).1
  have hJ1 : ∀ a b, a ∈ I → b ∈ I →
      J1 (Function.update W i z) a b = J1 W a b := by
    intro a b ha hb
    have haI : a ∈ predictionIndexSet i j := by simpa [I] using ha
    have hbI : b ∈ predictionIndexSet i j := by simpa [I] using hb
    exact m2_predictionJMatrix_update_of_ne row (signBPrime row N) flow.Φ s i W z
      (mem_predictionIndexSet.mp haI).1 (mem_predictionIndexSet.mp hbI).1
  have hWb : ∀ p, p ∈ I →
      Wb (Function.update W i z) p = Wb W p := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    exact m2WNoIJ_update_i hpi W z
  have hWbp : ∀ p, p ∈ I →
      Wbp (Function.update W i z) p = Wbp W p := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    exact m2WNoIJ_update_i hpi W z
  have hD : ∀ p, p ∈ I →
      D (Function.update W i z) p = D W p := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    dsimp [D]
    rw [m2DeltaNoIJ_update_i (i := i) (j := j) (k := p) hpi W z]
  have hpow : ∀ r : ℕ, ∀ q, q ∈ I →
      predictionBStarPow (J0 (Function.update W i z)) I r
          (fun p => Wb (Function.update W i z) p) q =
        predictionBStarPow (J0 W) I r (fun p => Wb W p) q := by
    intro r
    have := m2_predictionBStarPow_update_of_ne (I := I) (j := i) W z hJ0 hWb r
    intro q hq
    exact this q hq
  let vSum : Config N → Fin N → ℝ := fun Z q =>
    ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (fun p => Wb Z p) q
  have hvSum : ∀ q, q ∈ I → vSum (Function.update W i z) q = vSum W q := by
    intro q hq
    exact Finset.sum_congr rfl fun r _ => hpow r q hq
  let vTail : Config N → Fin N → ℝ := fun Z q =>
    predictionBStarPow (J0 Z) I (n - 1) (fun p => D Z p) q
  have hpowD : ∀ r : ℕ, ∀ q, q ∈ I →
      predictionBStarPow (J0 (Function.update W i z)) I r
          (fun p => D (Function.update W i z) p) q =
        predictionBStarPow (J0 W) I r (fun p => D W p) q := by
    intro r
    have := m2_predictionBStarPow_update_of_ne (I := I) (j := i) W z hJ0 hD r
    intro q hq
    exact this q hq
  have hvTail : ∀ q, q ∈ I →
      vTail (Function.update W i z) q = vTail W q :=
    fun q hq => hpowD (n - 1) q hq
  have hB1 := m2_predictionBStar_update_of_ne (I := I) (j := i) W z hJ1 hvSum hk
  have hBt := m2_predictionBStar_update_of_ne (I := I) (j := i) W z hJ1 hvTail hk
  have hWbpK : Wbp (Function.update W i z) k = Wbp W k := hWbp k hk
  have hEqfun : ∀ Z : Config N,
      m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k =
        Wbp Z k +
          predictionBStar (J1 Z) I
            (fun p => ∑ r ∈ Finset.range (n - 1),
              predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p) k +
          C0 * predictionBStar (J1 Z) I
            (predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q)) k :=
    fun Z => rfl
  rw [hEqfun (Function.update W i z), hEqfun W]
  change Wbp (Function.update W i z) k +
      predictionBStar (J1 (Function.update W i z)) I (vSum (Function.update W i z)) k +
      C0 * predictionBStar (J1 (Function.update W i z)) I
        (vTail (Function.update W i z)) k =
    Wbp W k + predictionBStar (J1 W) I (vSum W) k +
      C0 * predictionBStar (J1 W) I (vTail W) k
  rw [hB1, hBt, hWbpK]

end RieszChaos.ProofsB.S11.M2
