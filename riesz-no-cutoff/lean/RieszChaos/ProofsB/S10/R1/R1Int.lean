module

public import RieszChaos.ProofsB.S10.R1.R1SumB
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Integrable

@[expose] public section
/-!
# Integrability of the `r = 1` row mean and of its pieces

All results here are unconditional in `N ≥ 1`: they use only the
polynomial bound on `J^l`, the integrability of `W^{b,-j}` and the
pair integrability of the bare kernels.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma Kforce_measurable (α : ℝ) :
    Measurable (fun q : Phase × Phase => Kforce α q.1 q.2) := by
  unfold Kforce
  have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
  have hpos : Measurable (fun q : Phase × Phase => position q.1 - position q.2) := by
    have h := (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    convert h using 1
    funext q
    rfl
  exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm

lemma measurable_config_Jker_real
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (a b : Fin N) :
    Measurable (fun Z : Config N =>
      Jker row N lval flow.Φ s (Z a) (Z b)) := by
  let φ : Config N → Phase × Phase := fun Z => (Z a, Z b)
  have hφ : Measurable φ :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have h := (Jker_measurable flow s hrow hN hl).comp hφ
  simpa [φ, Function.comp_def] using h

lemma measurable_config_Kforce_real (α : ℝ) {N : ℕ} (a b : Fin N) :
    Measurable (fun Z : Config N => Kforce α (Z a) (Z b)) := by
  let φ : Config N → Phase × Phase := fun Z => (Z a, Z b)
  have hφ : Measurable φ :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have h := (Kforce_measurable α).comp hφ
  simpa [φ, Function.comp_def] using h

lemma norm_Jker_config_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (a b : Fin N) (Z : Config N) :
    ‖Jker row N lval flow.Φ s (Z a) (Z b)‖ ≤ 130 * (N : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Jker_nonneg hrow hN hl flow.Φ s _ _)]
  exact Jker_le_poly hframe hrow hN hl hs _ _

lemma integrable_Jker_mul
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hframe : IsVlasovFrame α T f flow.Φ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {lval : ℝ} (hl : IsS2Radius row N lval) (a b : Fin N)
    {g : Config N → ℝ} (hg : Integrable g (productLaw f s N)) :
    Integrable (fun Z : Config N =>
      Jker row N lval flow.Φ s (Z a) (Z b) * g Z) (productLaw f s N) := by
  have hlpos : 0 < lval := by
    rcases hl with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hmeas := measurable_config_Jker_real flow s hrow hN hlpos a b
  exact hg.bdd_mul (c := 130 * (N : ℝ)) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun Z => norm_Jker_config_le hframe hrow hN hl hs a b Z)

lemma integrable_config_Qdiff
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    {a b : Fin N} (hab : a ≠ b) :
    Integrable (fun Z : Config N => Qdiff α χ row N (signB row N) (Z a) (Z b))
      (productLaw f s N) := by
  have h := integrable_predictionQSubKernelPair_productLaw (f := f) (χ := χ)
    hbase hframe hχ row hrow hα hs hN hab
  refine h.congr (Eventually.of_forall fun Z => ?_)
  simp [Qdiff, predictionQSubKernelPair]

lemma integrable_config_Kforce
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    Integrable (fun Z : Config N => Kforce α (Z a) (Z b)) (productLaw f s N) := by
  have h := integrable_rieszKernelPair_productLaw (f := f) hbase hframe hα hs hab
  refine h.congr (Eventually.of_forall fun Z => ?_)
  simp [Kforce, rieszKernelPair]

lemma integrable_finset_sum4_dep {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (I : Finset (Fin N)) (J : Fin N → Fin N → Finset (Fin N))
    (F : Fin N → Fin N → Fin N → Fin N → Ω → ℝ)
    (hF : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ J v b, Integrable (F k v b p) μ) :
    Integrable (fun ω => ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
      ∑ p ∈ J v b, F k v b p ω) μ := by
  classical
  refine integrable_finset_sum' I fun k hk => ?_
  refine integrable_finset_sum' I fun v hv => ?_
  refine integrable_finset_sum' (I.erase k) fun b hb => ?_
  exact integrable_finset_sum' (J v b) fun p hp => hF k hk v hv b hb p hp

lemma integrable_finset_sum3_dep {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (I : Finset (Fin N))
    (F : Fin N → Fin N → Fin N → Ω → ℝ)
    (hF : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, Integrable (F k v b) μ) :
    Integrable (fun ω => ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, F k v b ω) μ := by
  classical
  refine integrable_finset_sum' I fun k hk => ?_
  refine integrable_finset_sum' I fun v hv => ?_
  exact integrable_finset_sum' (I.erase k) fun b hb => hF k hk v hv b hb

lemma integrable_tA1_config
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b p : Fin N) (hpv : p ≠ v) :
    Integrable (fun Z : Config N => tA1 α χ row N flow.Φ s k v b p Z)
      (productLaw f s N) := by
  have hQ := integrable_config_Qdiff (f := f) (χ := χ) (flow := flow) (row := row)
    hrow hbase hframe hχ hα hs hN (a := v) (b := p) (Ne.symm hpv)
  have hJ0 := integrable_Jker_mul hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hQ
  have hJ1 := integrable_Jker_mul hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA1
  ring

lemma integrable_tA2_config
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b p : Fin N) (hpb : p ≠ b) :
    Integrable (fun Z : Config N => tA2 α χ row N flow.Φ s k v b p Z)
      (productLaw f s N) := by
  have hQ := integrable_config_Qdiff (f := f) (χ := χ) (flow := flow) (row := row)
    hrow hbase hframe hχ hα hs hN (a := b) (b := p) (Ne.symm hpb)
  have hJ0 := integrable_Jker_mul hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hQ
  have hJ1 := integrable_Jker_mul hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA2
  ring

lemma integrable_tA3_config
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b i : Fin N) (hvi : v ≠ i) :
    Integrable (fun Z : Config N => tA3 α row N flow.Φ s k v b i Z)
      (productLaw f s N) := by
  have hK := integrable_config_Kforce (f := f) (flow := flow) hbase hframe hα hs
    (N := N) (a := v) (b := i) hvi
  have hJ0 := integrable_Jker_mul hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hK
  have hJ1 := integrable_Jker_mul hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA3
  ring

lemma integrable_tA4_config
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k v b i : Fin N) (hbi : b ≠ i) :
    Integrable (fun Z : Config N => tA4 α row N flow.Φ s k v b i Z)
      (productLaw f s N) := by
  have hK := integrable_config_Kforce (f := f) (flow := flow) hbase hframe hα hs
    (N := N) (a := b) (b := i) hbi
  have hJ0 := integrable_Jker_mul hframe hrow hN hs (lval := signB row N)
    (Or.inl rfl) v b hK
  have hJ1 := integrable_Jker_mul hframe hrow hN hs (lval := signBPrime row N)
    (Or.inr rfl) k v hJ0
  refine hJ1.congr (Eventually.of_forall fun Z => ?_)
  unfold tA4
  ring

lemma integrable_nA1
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA1 α χ row N flow.Φ s i j Z)
      (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase v,
      Integrable (fun Z : Config N => tA1 α χ row N flow.Φ s k v b p Z)
        (productLaw f s N) := by
    intro k hk v hv b hb p hp
    exact integrable_tA1_config (f := f) (χ := χ) (flow := flow)
      hbase hframe hχ hrow hα hs hN k v b p (Finset.mem_erase.mp hp).1
  have hsum := integrable_finset_sum4_dep I (fun v _ => I.erase v)
    (fun k v b p Z => tA1 α χ row N flow.Φ s k v b p Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA1
  dsimp only
  simp only [tA1]
  ring

lemma integrable_nA2
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA2 α χ row N flow.Φ s i j Z)
      (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase b,
      Integrable (fun Z : Config N => tA2 α χ row N flow.Φ s k v b p Z)
        (productLaw f s N) := by
    intro k hk v hv b hb p hp
    exact integrable_tA2_config (f := f) (χ := χ) (flow := flow)
      hbase hframe hχ hrow hα hs hN k v b p (Finset.mem_erase.mp hp).1
  have hsum := integrable_finset_sum4_dep I (fun _ b => I.erase b)
    (fun k v b p Z => tA2 α χ row N flow.Φ s k v b p Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA2
  dsimp only
  simp only [tA2]
  ring

lemma integrable_nA3
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA3 α χ row N flow.Φ s i j Z)
      (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      Integrable (fun Z : Config N => tA3 α row N flow.Φ s k v b i Z)
        (productLaw f s N) := by
    intro k hk v hv b hb
    exact integrable_tA3_config (f := f) (flow := flow)
      hbase hframe hrow hα hs hN k v b i (mem_predictionIndexSet.mp hv).1
  have hsum := integrable_finset_sum3_dep I
    (fun k v b Z => tA3 α row N flow.Φ s k v b i Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA3
  dsimp only
  simp only [tA3]
  ring

lemma integrable_nA4
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => nA4 α χ row N flow.Φ s i j Z)
      (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      Integrable (fun Z : Config N => tA4 α row N flow.Φ s k v b i Z)
        (productLaw f s N) := by
    intro k hk v hv b hb
    have hbi : b ≠ i := (mem_predictionIndexSet.mp (Finset.mem_erase.mp hb).2).1
    exact integrable_tA4_config (f := f) (flow := flow)
      hbase hframe hrow hα hs hN k v b i hbi
  have hsum := integrable_finset_sum3_dep I
    (fun k v b Z => tA4 α row N flow.Φ s k v b i Z) hterm
  have h := hsum.const_mul (2 / (N : ℝ) ^ 2)
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold nA4
  dsimp only
  simp only [tA4]
  ring

lemma integrable_diagPart
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => diagPart α χ row N flow.Φ s i j Z)
      (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  let W : Fin N → Config N → ℝ :=
    fun p Z => predictionWNoJ α χ row N (signB row N) i j p Z
  have hWint : ∀ p ∈ I, Integrable (W p) (productLaw f s N) := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hp).1
    exact integrable_predictionWNoJ_productLaw (f := f) (χ := χ) (flow := flow)
      hbase hframe hχ row hrow hα hs hN i j p hpi
  have hterm : ∀ k ∈ I, ∀ v ∈ I,
      Integrable (fun Z : Config N =>
        Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
          Jker row N (signB row N) flow.Φ s (Z v) (Z k) *
            (W v Z + W k Z)) (productLaw f s N) := by
    intro k hk v hv
    have hsumW : Integrable (fun Z : Config N => W v Z + W k Z)
        (productLaw f s N) := (hWint v hv).add (hWint k hk)
    have hJ0 := integrable_Jker_mul hframe hrow hN hs (lval := signB row N)
      (Or.inl rfl) v k hsumW
    have hJ1 := integrable_Jker_mul hframe hrow hN hs (lval := signBPrime row N)
      (Or.inr rfl) k v hJ0
    refine hJ1.congr (Eventually.of_forall fun Z => ?_)
    ring
  have hsum := integrable_finset_sum' I fun k hk =>
    integrable_finset_sum' I fun v hv => hterm k hk v hv
  have h := hsum.const_mul (2 / (N : ℝ))
  refine h.congr (Eventually.of_forall fun Z => ?_)
  unfold diagPart
  dsimp only [W, I]

lemma integrable_r1RowMeanK
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z)
      (productLaw f s N) := by
  have hd := integrable_diagPart (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have h1 := integrable_nA1 (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have h2 := integrable_nA2 (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have h3 := integrable_nA3 (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have h4 := integrable_nA4 (f := f) (χ := χ) (flow := flow)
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
      (productLaw f s N) := hd.add (((h1.add h2).add h3).add h4)
  have hae : (fun Z : Config N => diagPart α χ row N flow.Φ s i j Z +
        (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z +
          nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z)) =ᵐ[productLaw f s N]
      (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z) :=
    Eventually.of_forall fun Z => (congrFun hEq Z).symm
  exact hsum.congr hae

/-- Integrability field for the `r = 1` row mean (all `N ≥ 1`). -/
theorem B1B0W_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ (N : ℕ), 1 ≤ N → ∀ i j : Fin N,
      Integrable (fun Z => r1RowMean α χ row N flow.Φ s i j Z)
        (productLaw f s N) := by
  intro N hN i j
  have hK := integrable_r1RowMeanK (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have hae := r1RowMean_ae_eq_r1RowMeanK (α := α) (T := T) (f := f)
    hbase (flow := flow) hframe row N hs χ i j
  have hae' : (fun Z : Config N => r1RowMeanK α χ row N flow.Φ s i j Z) =ᵐ[productLaw f s N]
      (fun Z : Config N => r1RowMean α χ row N flow.Φ s i j Z) := by
    filter_upwards [hae] with Z hZ
    exact hZ.symm
  exact hK.congr hae'

end RieszChaos.ProofsB.S10.R1
