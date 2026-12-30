module

public import RieszChaos.ProofsB.S11.M2.M2RowSums

/-!
# m2: auxiliary basis/invariance/integrability lemmas for the force terms
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_predictionJKernel_offDiag_comm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernelOffDiag row N lval Φ s z z' =
      predictionJKernelOffDiag row N lval Φ s z' z :=
  RieszChaos.ProofsB.S10.R1.predictionJKernelOffDiag_comm row N lval Φ s z z'

lemma m2_bareLin_basis_eq_zero_of_not_mem {N : ℕ} (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) {p : Fin N} (hp : p ∉ predictionIndexSet i j)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    bareLin row N Φ s n i j Z C0 (fun q => if q = p then (1 : ℝ) else 0) k = 0 := by
  classical
  set I := predictionIndexSet i j with hI
  set J0 : Fin N → Fin N → ℝ := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s a b Z
  set J1 : Fin N → Fin N → ℝ := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s a b Z
  have hkI : k ∈ I := by simpa [I] using hk
  have hpI : p ∉ I := by simpa [I] using hp
  have hv_k : (if k = p then (1 : ℝ) else 0) = 0 := by
    have hkp : k ≠ p := fun h => hpI (h ▸ hkI)
    simp [hkp]
  have h0 : ∀ q ∈ I,
      predictionBStarPow J0 I (n - 1) (fun q => if q = p then (1 : ℝ) else 0) q = 0 := by
    intro q hq
    exact m2_BStarPow_basis_zero_of_not_mem J0 I (n - 1) hpI hq
  have hsum : ∀ (r : ℕ) (q : Fin N), q ∈ I → (∑ r' ∈ Finset.range r,
      predictionBStarPow J0 I r' (fun q => if q = p then (1 : ℝ) else 0) q) = 0 := by
    intro r q hq
    refine Finset.sum_eq_zero fun r' _ => ?_
    exact m2_BStarPow_basis_zero_of_not_mem J0 I r' hpI hq
  have hB1 : predictionBStar J1 I
      (fun q => ∑ r' ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r' (fun q => if q = p then (1 : ℝ) else 0) q) k = 0 := by
    unfold predictionBStar
    refine Finset.sum_eq_zero fun q hq => ?_
    dsimp only
    rw [hsum (n - 1) k hkI, hsum (n - 1) q hq]
    ring
  have hBt : predictionBStar J1 I
      (predictionBStarPow J0 I (n - 1) (fun q => if q = p then (1 : ℝ) else 0)) k = 0 := by
    unfold predictionBStar
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [h0 q hq, h0 k hkI]
    ring
  rw [bareLin_eq_formula]
  change (if k = p then (1 : ℝ) else 0) + predictionBStar J1 I
      (fun q => ∑ r' ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r' (fun q => if q = p then (1 : ℝ) else 0) q) k +
      C0 * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) (fun q => if q = p then (1 : ℝ) else 0)) k = 0
  rw [hv_k, hB1, hBt]
  ring

lemma m2_bareLin_update_left {N : ℕ} (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (W : Config N) (z : Phase) (C0 : ℝ) (v : Fin N → ℝ)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    bareLin row N Φ s n i j (Function.update W i z) C0 v k =
      bareLin row N Φ s n i j W C0 v k := by
  classical
  set I := predictionIndexSet i j with hI
  set J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s a b Z
  set J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s a b Z
  have hJ0 : ∀ a b, a ∈ I → b ∈ I → J0 (Function.update W i z) a b = J0 W a b := by
    intro a b ha hb
    have haI : a ∈ predictionIndexSet i j := by simpa [I] using ha
    have hbI : b ∈ predictionIndexSet i j := by simpa [I] using hb
    simpa [J0, predictionJMatrix] using
      m2_predictionJMatrix_update_of_ne row (signB row N) Φ s i W z
        (mem_predictionIndexSet.mp haI).1 (mem_predictionIndexSet.mp hbI).1
  have hJ1 : ∀ a b, a ∈ I → b ∈ I → J1 (Function.update W i z) a b = J1 W a b := by
    intro a b ha hb
    have haI : a ∈ predictionIndexSet i j := by simpa [I] using ha
    have hbI : b ∈ predictionIndexSet i j := by simpa [I] using hb
    simpa [J1, predictionJMatrix] using
      m2_predictionJMatrix_update_of_ne row (signBPrime row N) Φ s i W z
        (mem_predictionIndexSet.mp haI).1 (mem_predictionIndexSet.mp hbI).1
  let vC : Config N → Fin N → ℝ := fun _ q => v q
  have hv : ∀ p, p ∈ I → vC (Function.update W i z) p = vC W p := fun _ _ => rfl
  have hpow : ∀ r : ℕ, ∀ q, q ∈ I →
      predictionBStarPow (J0 (Function.update W i z)) I r
          (vC (Function.update W i z)) q =
        predictionBStarPow (J0 W) I r (vC W) q :=
    fun r => m2_predictionBStarPow_update_of_ne W z hJ0 hv r
  let vSum : Config N → Fin N → ℝ := fun Z q =>
    ∑ r ∈ Finset.range (n - 1), predictionBStarPow (J0 Z) I r (vC Z) q
  have hvSum : ∀ q, q ∈ I → vSum (Function.update W i z) q = vSum W q :=
    fun q hq => Finset.sum_congr rfl fun r _ => hpow r q hq
  let vTail : Config N → Fin N → ℝ := fun Z q =>
    predictionBStarPow (J0 Z) I (n - 1) (vC Z) q
  have hvTail : ∀ q, q ∈ I → vTail (Function.update W i z) q = vTail W q :=
    fun q hq => hpow (n - 1) q hq
  have hkI : k ∈ I := by simpa [I] using hk
  have hB1 := m2_predictionBStar_update_of_ne (I := I) (j := i) W z hJ1 hvSum hkI
  have hBt := m2_predictionBStar_update_of_ne (I := I) (j := i) W z hJ1 hvTail hkI
  rw [bareLin_eq_formula, bareLin_eq_formula]
  change vC (Function.update W i z) k +
      predictionBStar (J1 (Function.update W i z)) I (vSum (Function.update W i z)) k +
      C0 * predictionBStar (J1 (Function.update W i z)) I (vTail (Function.update W i z)) k =
    vC W k + predictionBStar (J1 W) I (vSum W) k +
      C0 * predictionBStar (J1 W) I (vTail W) k
  rw [hB1, hBt]

lemma m2_B1B0pow_basis_expand' {N : ℕ} (J0 J1 : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) (v : Fin N → ℝ) (k : Fin N) :
    predictionBStar J1 I (predictionBStarPow J0 I r v) k =
      ∑ p : Fin N, v p *
        predictionBStar J1 I
          (predictionBStarPow J0 I r (fun q => if q = p then (1 : ℝ) else 0)) k :=
  m2_B1B0pow_basis_expand J0 J1 I r v k

lemma m2_B1B0pow_basis_zero_of_not_mem {N : ℕ} (J0 J1 : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (r : ℕ) {p : Fin N} (hp : p ∉ I)
    {k : Fin N} (hk : k ∈ I) :
    predictionBStar J1 I
      (predictionBStarPow J0 I r (fun q => if q = p then (1 : ℝ) else 0)) k = 0 := by
  unfold predictionBStar
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [m2_BStarPow_basis_zero_of_not_mem J0 I r hp hq,
    m2_BStarPow_basis_zero_of_not_mem J0 I r hp hk]
  ring

lemma m2_wbpKPair_swap_norm (α : ℝ) (z z' : Phase) :
    wbpKPair α z z' = wbpKPair α z' z := by
  unfold wbpKPair
  have h : position z - position z' = -(position z' - position z) := by abel
  rw [h, rieszKernel_neg, norm_neg]

lemma m2_integral_wbpKPair_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ ζ : Phase,
      Integrable (fun z : Phase => wbpKPair α ζ z) (oneParticleMeasure (f s)) ∧
        (∫ z : Phase, wbpKPair α ζ z ∂(oneParticleMeasure (f s))) ≤ Kr := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  refine ⟨Kr, hKr0, fun ζ => ?_⟩
  have hInt := (hKr s hsprof (position ζ)).1
  have h1 : Integrable (fun z : Phase => wbpKPair α ζ z) (oneParticleMeasure (f s)) := by
    refine hInt.congr ?_
    filter_upwards with z
    unfold wbpKPair
    have hsub : position ζ - position z = -(position z - position ζ) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
    simp [position]
  refine ⟨h1, ?_⟩
  have h2 := (hKr s hsprof (position ζ)).2
  have heq : (∫ z : Phase, wbpKPair α ζ z ∂(oneParticleMeasure (f s))) =
      ∫ z : Phase, ‖rieszKernel α (position z - position ζ)‖
        ∂(oneParticleMeasure (f s)) := by
    apply integral_congr_ae
    filter_upwards with z
    unfold wbpKPair
    have hsub : position ζ - position z = -(position z - position ζ) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
  rw [heq]
  simpa [vlasovMeasure, oneParticleMeasure, position] using h2

end RieszChaos.ProofsB.S11.M2
