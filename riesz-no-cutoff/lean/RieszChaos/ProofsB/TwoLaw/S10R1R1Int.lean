module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1Int
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Integrable
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Decomp
public import RieszChaos.ProofsB.TwoLaw.S10R1R1LeafJ

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1Int`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma norm_Jker_config_le_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (a b : Fin N) (Z : Config N) :
    ‖Jker row N lval flow.Φ s (Z a) (Z b)‖ ≤ 130 * (N : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Jker_nonneg hrow hN hl flow.Φ s _ _)]
  exact Jker_le_poly_gen hframe hrow hN hl hs _ _

lemma integrable_Jker_mul_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hframe : IsVlasovFrame α T f flow.Φ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {lval : ℝ} (hl : IsS2Radius row N lval) (a b : Fin N)
    {g : Config N → ℝ} (hg : Integrable g (productLaw (lawN N) s N)) :
    Integrable (fun Z : Config N =>
      Jker row N lval flow.Φ s (Z a) (Z b) * g Z) (productLaw (lawN N) s N) := by
  have hlpos : 0 < lval := by
    rcases hl with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hmeas := measurable_config_Jker_real flow s hrow hN hlpos a b
  exact hg.bdd_mul (c := 130 * (N : ℝ)) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun Z => norm_Jker_config_le_gen hframe hrow hN hl hs a b Z)

lemma integrable_config_Qdiff_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    {a b : Fin N} (hab : a ≠ b) :
    Integrable (fun Z : Config N => Qdiff α χ row N (signB row N) (Z a) (Z b))
      (productLaw (lawN N) s N) := by
  have h := integrable_predictionQSubKernelPair_productLaw_gen (f := f) (χ := χ)
    hbase hframe hχ row hrow hα hs hN hab
  refine h.congr (Eventually.of_forall fun Z => ?_)
  simp [Qdiff, predictionQSubKernelPair]

lemma integrable_config_Kforce_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    Integrable (fun Z : Config N => Kforce α (Z a) (Z b)) (productLaw (lawN N) s N) := by
  have h := integrable_rieszKernelPair_productLaw_gen (f := f) hbase hframe hα hs hab
  refine h.congr (Eventually.of_forall fun Z => ?_)
  simp [Kforce, rieszKernelPair]

lemma integrable_tA1_config_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b p : Fin N) (hpv : p ≠ v) :
    Integrable (fun Z : Config N => tA1 α χ row N flow.Φ s k v b p Z)
      (productLaw (lawN N) s N) := by
  have hQ := integrable_config_Qdiff_gen (f := f) (χ := χ) (flow := flow) (row := row)
    hrow hbase hframe hχ hα hs hN (a := v) (b := p) (Ne.symm hpv)
  have hJ0 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hQ
  have hJ1 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA1
  ring

lemma integrable_tA2_config_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b p : Fin N) (hpb : p ≠ b) :
    Integrable (fun Z : Config N => tA2 α χ row N flow.Φ s k v b p Z)
      (productLaw (lawN N) s N) := by
  have hQ := integrable_config_Qdiff_gen (f := f) (χ := χ) (flow := flow) (row := row)
    hrow hbase hframe hχ hα hs hN (a := b) (b := p) (Ne.symm hpb)
  have hJ0 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hQ
  have hJ1 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA2
  ring

lemma integrable_tA3_config_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b i : Fin N) (hvi : v ≠ i) :
    Integrable (fun Z : Config N => tA3 α row N flow.Φ s k v b i Z)
      (productLaw (lawN N) s N) := by
  have hK := integrable_config_Kforce_gen (f := f) (flow := flow) hbase hframe hα hs
    (N := N) (a := v) (b := i) hvi
  have hJ0 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hK
  have hJ1 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA3
  ring

lemma integrable_tA4_config_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b i : Fin N) (hbi : b ≠ i) :
    Integrable (fun Z : Config N => tA4 α row N flow.Φ s k v b i Z)
      (productLaw (lawN N) s N) := by
  have hK := integrable_config_Kforce_gen (f := f) (flow := flow) hbase hframe hα hs
    (N := N) (a := b) (b := i) hbi
  have hJ0 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hK
  have hJ1 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA4
  ring

lemma integrable_nA1_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA1 α χ row N flow.Φ s i j Z)
      (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase v,
      Integrable (fun Z : Config N => tA1 α χ row N flow.Φ s k v b p Z)
        (productLaw (lawN N) s N) := by
    intro k hk v hv b hb p hp
    exact integrable_tA1_config_gen (f := f) (χ := χ) (flow := flow)
      hbase hframe hχ hrow hα hs hN k v b p (Finset.mem_erase.mp hp).1
  have hsum := integrable_finset_sum4_dep I (fun v _ => I.erase v)
    (fun k v b p Z => tA1 α χ row N flow.Φ s k v b p Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA1
  dsimp only
  simp only [tA1]
  ring

lemma integrable_nA2_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA2 α χ row N flow.Φ s i j Z)
      (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase b,
      Integrable (fun Z : Config N => tA2 α χ row N flow.Φ s k v b p Z)
        (productLaw (lawN N) s N) := by
    intro k hk v hv b hb p hp
    exact integrable_tA2_config_gen (f := f) (χ := χ) (flow := flow)
      hbase hframe hχ hrow hα hs hN k v b p (Finset.mem_erase.mp hp).1
  have hsum := integrable_finset_sum4_dep I (fun _ b => I.erase b)
    (fun k v b p Z => tA2 α χ row N flow.Φ s k v b p Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA2
  dsimp only
  simp only [tA2]
  ring

lemma integrable_nA3_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA3 α χ row N flow.Φ s i j Z)
      (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      Integrable (fun Z : Config N => tA3 α row N flow.Φ s k v b i Z)
        (productLaw (lawN N) s N) := by
    intro k hk v hv b hb
    exact integrable_tA3_config_gen (f := f) (flow := flow)
      hbase hframe hrow hα hs hN k v b i (mem_predictionIndexSet.mp hv).1
  have hsum := integrable_finset_sum3_dep I
    (fun k v b Z => tA3 α row N flow.Φ s k v b i Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA3
  dsimp only
  simp only [tA3]
  ring

lemma integrable_nA4_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA4 α χ row N flow.Φ s i j Z)
      (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      Integrable (fun Z : Config N => tA4 α row N flow.Φ s k v b i Z)
        (productLaw (lawN N) s N) := by
    intro k hk v hv b hb
    have hbi : b ≠ i := (mem_predictionIndexSet.mp (Finset.mem_erase.mp hb).2).1
    exact integrable_tA4_config_gen (f := f) (flow := flow)
      hbase hframe hrow hα hs hN k v b i hbi
  have hsum := integrable_finset_sum3_dep I
    (fun k v b Z => tA4 α row N flow.Φ s k v b i Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA4
  dsimp only
  simp only [tA4]
  ring

lemma integrable_diagPart_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => diagPart α χ row N flow.Φ s i j Z)
      (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  let W : Fin N → Config N → ℝ :=
    fun p Z => predictionWNoJ α χ row N (signB row N) i j p Z
  have hWint : ∀ p ∈ I, Integrable (W p) (productLaw (lawN N) s N) := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hp).1
    exact integrable_predictionWNoJ_productLaw_gen (f := f) (χ := χ) (flow := flow)
      hbase hframe hχ row hrow hα hs hN i j p hpi
  have hterm : ∀ k ∈ I, ∀ v ∈ I,
      Integrable (fun Z : Config N =>
        Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
          Jker row N (signB row N) flow.Φ s (Z v) (Z k) *
            (W v Z + W k Z)) (productLaw (lawN N) s N) := by
    intro k hk v hv
    have hsumW : Integrable (fun Z : Config N => W v Z + W k Z)
        (productLaw (lawN N) s N) := (hWint v hv).add (hWint k hk)
    have hJ0 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signB row N)
      (Or.inl rfl) v k hsumW
    have hJ1 := integrable_Jker_mul_gen (lawN := lawN) hframe hrow hN hs (lval := signBPrime row N)
      (Or.inr rfl) k v hJ0
    refine hJ1.congr (Eventually.of_forall fun Z => ?_)
    ring
  have hsum := integrable_finset_sum' I fun k hk =>
    integrable_finset_sum' I fun v hv => hterm k hk v hv
  have h := hsum.const_mul (2 / (N : ℝ))
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold diagPart
  dsimp only [W, I]

lemma integrable_r1RowMeanK_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z)
      (productLaw (lawN N) s N) := by
  have hd := integrable_diagPart_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have h1 := integrable_nA1_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have h2 := integrable_nA2_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have h3 := integrable_nA3_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have h4 := integrable_nA4_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have hEq : (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z) =
      fun Z => diagPart α χ row N flow.Φ s i j Z +
        (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z +
          nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z) := by
    funext Z
    rw [rowMeanK_eq_diagPart_add_nodiagPart,
      nodiagPart_eq_nA1_add_nA2_add_nA3_add_nA4]
  have hsum : Integrable (fun Z => diagPart α χ row N flow.Φ s i j Z +
        (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z +
          nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z))
      (productLaw (lawN N) s N) := hd.add (((h1.add h2).add h3).add h4)
  have hae : (fun Z : Config N => diagPart α χ row N flow.Φ s i j Z +
        (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z +
          nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z)) =ᵐ[productLaw (lawN N) s N]
      (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z) :=
    Eventually.of_forall fun Z => (congrFun hEq Z).symm
  exact hsum.congr hae

theorem B1B0W_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ (N : ℕ), 1 ≤ N → ∀ i j : Fin N,
      Integrable (fun Z => r1RowMean α χ row N flow.Φ s i j Z)
        (productLaw (lawN N) s N) := by
  intro N hN i j
  have hK := integrable_r1RowMeanK_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have hae := r1RowMean_ae_eq_r1RowMeanK_gen (α := α) (T := T) (f := f)
    hbase (flow := flow) hframe row N hs χ i j
  have hae' : (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z) =ᵐ[productLaw (lawN N) s N]
      (fun Z : Config N => r1RowMean α χ row N flow.Φ s i j Z) := by
    filter_upwards [hae] with Z hZ
    exact hZ.symm
  exact hK.congr hae'

end RieszChaos.ProofsB.S10.R1
