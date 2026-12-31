module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1Decomp
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Meas
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Wrappers

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1Decomp`:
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

lemma productLaw_phase_eq_zero_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)] {a b : Fin N} (hab : a ≠ b) :
    (productLaw (lawN N) s N) {Z : Config N | Z a = Z b} = 0 := by
  let μ := vlasovMeasure (lawN N) s
  let g : Fin 2 → Fin N := ![a, b]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let T : Config N → (Fin 2 → Phase) := fun Z j => Z (g j)
  have hT : Measurable T :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  have hmapT : Measure.map T (productLaw (lawN N) s N) = Measure.pi (fun _ : Fin 2 => μ) := by
    rw [productLaw_eq_pi'_gen (lawN := lawN) s N]
    exact inda_pi_map_comp_injective μ g hg
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Phase)
  have hfun : (fun Z : Config N => (Z a, Z b)) = e ∘ T := by
    funext Z
    simp [e, T, g, MeasurableEquiv.piFinTwo_apply]
  have hmap : Measure.map (fun Z : Config N => (Z a, Z b)) (productLaw (lawN N) s N) = μ.prod μ := by
    rw [hfun, ← Measure.map_map e.measurable hT, hmapT]
    exact (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).map_eq
  have hDmeas : MeasurableSet {p : Phase × Phase | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hZm : Measurable (fun Z : Config N => (Z a, Z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  calc (productLaw (lawN N) s N) {Z : Config N | Z a = Z b}
      = (Measure.map (fun Z : Config N => (Z a, Z b)) (productLaw (lawN N) s N))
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
          exact vlasovMeasure_singleton_eq_zero_gen (lawD := lawN N) s z
        have hzero : (fun z : Phase =>
            μ {w : Phase | (z, w) ∈ {p : Phase × Phase | p.1 = p.2}}) = fun _ => 0 := by
          funext z; exact hslice z
        change ∫⁻ z : Phase, μ {w : Phase | (z, w) ∈ {p : Phase × Phase | p.1 = p.2}} ∂μ = 0
        rw [hzero]
        simp

lemma ae_phase_pair_ne_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)] :
    ∀ᵐ Z ∂(productLaw (lawN N) s N), ∀ a b : Fin N, a ≠ b → Z a ≠ Z b := by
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
  exact measure_iUnion_null (fun p => productLaw_phase_eq_zero_gen (lawN := lawN) p.2)

lemma r1RowMean_ae_eq_r1RowMeanK_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {flow : IndependentVlasovFlow α T f} (hframe : IsVlasovFrame α T f flow.Φ)
    (row : ScalesRow) (N : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (χ : ℝ → ℝ) (i j : Fin N) :
    ∀ᵐ Z ∂(productLaw (lawN N) s N),
      r1RowMean α χ row N flow.Φ s i j Z =
        r1RowMeanK α χ row N flow.Φ s i j Z := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := hprob
  have hprob1 : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) := hprob
  haveI : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) := hprob1
  have hprobP : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    unfold productLaw productMeasure
    infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprobP
  filter_upwards [ae_phase_pair_ne_gen (lawN := lawN) (s := s) (N := N)] with Z hZ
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

end RieszChaos.ProofsB.S10.R1
