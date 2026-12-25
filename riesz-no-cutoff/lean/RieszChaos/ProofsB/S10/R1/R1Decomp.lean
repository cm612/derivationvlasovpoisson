module

public import RieszChaos.ProofsB.S10.R1.R1Bad

@[expose] public section
/-!
# Algebraic decomposition of the `r = 1` row and almost-everywhere
# passage from `predictionJ` to the zero-diagonal kernel `Jker`
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-- For distinct labels the phases differ almost surely under `productLaw`. -/
lemma productLaw_phase_eq_zero {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {a b : Fin N} (hab : a ≠ b) :
    (productLaw f s N) {Z : Config N | Z a = Z b} = 0 := by
  let μ := vlasovMeasure f s
  let g : Fin 2 → Fin N := ![a, b]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let T : Config N → (Fin 2 → Phase) := fun Z j => Z (g j)
  have hT : Measurable T :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  have hmapT : Measure.map T (productLaw f s N) = Measure.pi (fun _ : Fin 2 => μ) := by
    rw [productLaw_eq_pi' f s N]
    exact inda_pi_map_comp_injective μ g hg
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Phase)
  have hfun : (fun Z : Config N => (Z a, Z b)) = e ∘ T := by
    funext Z
    simp [e, T, g, MeasurableEquiv.piFinTwo_apply]
  have hmap : Measure.map (fun Z : Config N => (Z a, Z b)) (productLaw f s N) = μ.prod μ := by
    rw [hfun, ← Measure.map_map e.measurable hT, hmapT]
    exact (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).map_eq
  have hDmeas : MeasurableSet {p : Phase × Phase | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hZm : Measurable (fun Z : Config N => (Z a, Z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  calc (productLaw f s N) {Z : Config N | Z a = Z b}
      = (Measure.map (fun Z : Config N => (Z a, Z b)) (productLaw f s N))
          {p : Phase × Phase | p.1 = p.2} := by
        rw [Measure.map_apply hZm hDmeas]
        rfl
    _ = (μ.prod μ) {p : Phase × Phase | p.1 = p.2} := by rw [hmap]
    _ = 0 := by
        rw [Measure.prod_apply hDmeas]
        have hslice : ∀ z : Phase,
            μ {w : Phase | (z, w) ∈ {p : Phase × Phase | p.1 = p.2}} = 0 := by
          intro z
          have hset : {w : Phase | (z, w) ∈ {p : Phase × Phase | p.1 = p.2}} = {z} := by
            ext w
            simp [eq_comm]
          rw [hset]
          exact vlasovMeasure_singleton_eq_zero (f := f) s z
        have hzero : (fun z : Phase =>
            μ {w : Phase | (z, w) ∈ {p : Phase × Phase | p.1 = p.2}}) = fun _ => 0 := by
          funext z; exact hslice z
        change ∫⁻ z : Phase, μ {w : Phase | (z, w) ∈ {p : Phase × Phase | p.1 = p.2}} ∂μ = 0
        rw [hzero]
        simp

lemma ae_phase_pair_ne {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    ∀ᵐ Z ∂(productLaw f s N), ∀ a b : Fin N, a ≠ b → Z a ≠ Z b := by
  rw [ae_iff]
  have hset : {Z : Config N | ¬ ∀ a b : Fin N, a ≠ b → Z a ≠ Z b} =
      ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, {Z : Config N | Z p.1.1 = Z p.1.2} := by
    ext Z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      push_neg at h
      obtain ⟨a, b, hab, heq⟩ := h
      exact ⟨⟨(a, b), hab⟩, heq⟩
    · rintro ⟨⟨⟨a, b⟩, hab⟩, heq⟩
      intro h
      exact h a b hab heq
  rw [hset]
  exact measure_iUnion_null (fun p => productLaw_phase_eq_zero p.2)

/-- The `r = 1` row mean `rowMean_I (B_1^* B_0^* W^{b,-j})` of `S10RowInputs`. -/
noncomputable def r1RowMean (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionBStar
      (predictionJMatrix row N (signBPrime row N) Φ s Z)
      (predictionIndexSet i j)
      (predictionBStar
        (predictionJMatrix row N (signB row N) Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)

/-- The `r = 1` row mean with `predictionJ` replaced by the zero-diagonal
kernel `Jker`. -/
noncomputable def r1RowMeanK (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionBStar
      (fun a b => Jker row N (signBPrime row N) Φ s (Z a) (Z b))
      (predictionIndexSet i j)
      (predictionBStar
        (fun a b => Jker row N (signB row N) Φ s (Z a) (Z b))
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)

lemma predictionJMatrix_eq_Jker_of_distinct
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N)
    (hdist : ∀ a b : Fin N, a ≠ b → Z a ≠ Z b) (k v : Fin N) :
    predictionJMatrix row N lval Φ s Z k v =
      Jker row N lval Φ s (Z k) (Z v) := by
  unfold predictionJMatrix predictionJ Jker predictionJKernelOffDiag
  by_cases hkv : k = v
  · subst hkv
    simp
  · have hphase : Z v ≠ Z k := Ne.symm (hdist k v hkv)
    simp [hkv, hphase]

lemma r1RowMean_ae_eq_r1RowMeanK
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {flow : IndependentVlasovFlow α T f} (hframe : IsVlasovFrame α T f flow.Φ)
    (row : ScalesRow) (N : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (χ : ℝ → ℝ) (i j : Fin N) :
    ∀ᵐ Z ∂(productLaw f s N),
      r1RowMean α χ row N flow.Φ s i j Z =
        r1RowMeanK α χ row N flow.Φ s i j Z := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob
  have hprob1 : IsProbabilityMeasure (oneParticleMeasure (f s)) := hprob
  haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) := hprob1
  have hprobP : IsProbabilityMeasure (productLaw f s N) := by
    unfold productLaw productMeasure
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprobP
  filter_upwards [ae_phase_pair_ne (f := f) (s := s) (N := N)] with Z hZ
  simp only [r1RowMean, r1RowMeanK]
  have hmat1 : predictionJMatrix row N (signBPrime row N) flow.Φ s Z =
      fun a b => Jker row N (signBPrime row N) flow.Φ s (Z a) (Z b) := by
    funext a b
    exact predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hZ a b
  have hmat0 : predictionJMatrix row N (signB row N) flow.Φ s Z =
      fun a b => Jker row N (signB row N) flow.Φ s (Z a) (Z b) := by
    funext a b
    exact predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hZ a b
  rw [hmat1, hmat0]

/-- Symmetry-only algebraic expansion of `rowMean (B_1^*(B_0^*W))`. -/
lemma rowMean_bstar_bstar_eq {N : ℕ} (I : Finset (Fin N))
    (J1 J0 : Fin N → Fin N → ℝ) (W : Fin N → ℝ)
    (hsym1 : ∀ k v, J1 k v = J1 v k) :
    predictionRowMean I (predictionBStar J1 I (predictionBStar J0 I W)) =
      (2 / (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I,
        J1 k v * J0 v b * (W v + W b) := by
  classical
  let V : Fin N → ℝ := fun p => ∑ b ∈ I, J0 p b * (W p + W b)
  have hV : predictionBStar J0 I W = V := by
    funext p
    rfl
  have hexp : predictionBStar J1 I (predictionBStar J0 I W) =
      fun k => ∑ p ∈ I, J1 k p * (V k + V p) := by
    rw [hV]
    rfl
  have hsumsplit : (∑ k ∈ I, ∑ p ∈ I, J1 k p * (V k + V p)) =
      (∑ k ∈ I, ∑ p ∈ I, J1 k p * V k) + (∑ k ∈ I, ∑ p ∈ I, J1 k p * V p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    ring
  have hS1eq : (∑ k ∈ I, ∑ p ∈ I, J1 k p * V k) =
      ∑ k ∈ I, ∑ p ∈ I, J1 k p * V p := by
    calc ∑ k ∈ I, ∑ p ∈ I, J1 k p * V k
        = ∑ p ∈ I, ∑ k ∈ I, J1 k p * V k := Finset.sum_comm
      _ = ∑ k ∈ I, ∑ p ∈ I, J1 p k * V p := by
          refine Finset.sum_congr rfl fun k hk => ?_
          exact Finset.sum_congr rfl fun p hp => rfl
      _ = ∑ k ∈ I, ∑ p ∈ I, J1 k p * V p := by
          refine Finset.sum_congr rfl fun k hk => ?_
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hsym1 k p]
  have hVsum : (∑ k ∈ I, ∑ p ∈ I, J1 k p * V p) =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, J1 k v * J0 v b * (W v + W b) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [V]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    ring
  unfold predictionRowMean
  rw [hexp]
  change (1 / (N : ℝ)) * (∑ k ∈ I, ∑ p ∈ I, J1 k p * (V k + V p)) =
      (2 / (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I,
        J1 k v * J0 v b * (W v + W b)
  rw [hsumsplit, hS1eq, hVsum]
  ring

lemma predictionWNoJ_eq_Qdiff_Kforce (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j : Fin N) (Z : Config N) (k : Fin N) :
    predictionWNoJ α χ row N lval i j k Z =
      (1 / (N : ℝ)) *
        ((∑ p ∈ (predictionIndexSet i j).erase k, Qdiff α χ row N lval (Z k) (Z p)) +
          Kforce α (Z k) (Z i)) := by
  unfold predictionWNoJ Qdiff Kforce
  rfl

/-- The diagonal (`k = b`) part of the `r = 1` row. -/
noncomputable def diagPart (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  let I := predictionIndexSet i j
  (2 / (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I,
    Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
      Jker row N (signB row N) Φ s (Z v) (Z k) *
      (predictionWNoJ α χ row N (signB row N) i j v Z +
        predictionWNoJ α χ row N (signB row N) i j k Z)

/-- The non-diagonal part (`k ≠ b`) of the `r = 1` row. -/
noncomputable def nodiagPart (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  let I := predictionIndexSet i j
  (2 / (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
    Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
      Jker row N (signB row N) Φ s (Z v) (Z b) *
      (predictionWNoJ α χ row N (signB row N) i j v Z +
        predictionWNoJ α χ row N (signB row N) i j b Z)

lemma rowMeanK_eq_diagPart_add_nodiagPart
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) :
    r1RowMeanK α χ row N Φ s i j Z =
      diagPart α χ row N Φ s i j Z + nodiagPart α χ row N Φ s i j Z := by
  classical
  let I := predictionIndexSet i j
  let J1 : Fin N → Fin N → ℝ := fun k v =>
    Jker row N (signBPrime row N) Φ s (Z k) (Z v)
  let J0 : Fin N → Fin N → ℝ := fun v b =>
    Jker row N (signB row N) Φ s (Z v) (Z b)
  let W : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  have hsym1 : ∀ k v, J1 k v = J1 v k := fun k v => Jker_comm _ _ _ Φ s _ _
  have hmain := rowMean_bstar_bstar_eq I J1 J0 W hsym1
  have hdef : r1RowMeanK α χ row N Φ s i j Z =
      predictionRowMean I (predictionBStar J1 I (predictionBStar J0 I W)) := rfl
  rw [hdef, hmain]
  have hsum_split : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I,
        J1 k v * J0 v b * (W v + W b)) =
      (∑ k ∈ I, ∑ v ∈ I, J1 k v * J0 v k * (W v + W k)) +
      (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        J1 k v * J0 v b * (W v + W b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact (Finset.add_sum_erase I (fun b => J1 k v * J0 v b * (W v + W b)) hk).symm
  rw [hsum_split, mul_add]
  rfl

end RieszChaos.ProofsB.S10.R1
