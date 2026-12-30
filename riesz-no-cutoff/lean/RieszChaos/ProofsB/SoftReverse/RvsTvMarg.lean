module

public import RieszChaos.ProofsB.SoftReverse.RvsTv
public import RieszChaos.Infra.TV
public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The first-`k` coordinate restriction `Z ↦ (Z (castLE hk i))_{i<k}`. -/
def rvsRestrict {X : Type*} {N k : ℕ} (hk : k ≤ N) (Z : Fin N → X) : Fin k → X :=
  fun i => Z (Fin.castLE hk i)

lemma rvsRestrict_measurable {X : Type*} [MeasurableSpace X] {N k : ℕ} (hk : k ≤ N) :
    Measurable (rvsRestrict (X := X) hk) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (Fin.castLE hk i))

/-- The first-`k` marginal of a product of probability measures is the product of `k` copies. -/
lemma rvs_pi_marginal {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k ≤ N) :
    (Measure.pi fun _ : Fin N => μ).map (rvsRestrict (X := X) hk)
      = Measure.pi fun _ : Fin k => μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (rvsRestrict_measurable hk) (MeasurableSet.univ_pi hs)]
  have hpre : rvsRestrict hk ⁻¹' (univ.pi s)
      = univ.pi (fun j : Fin (k + m) =>
          if h : j.val < k then s ⟨j.val, h⟩ else univ) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_univ_pi, rvsRestrict]
    constructor
    · intro hZ j
      split_ifs with h
      · have := hZ ⟨j.val, h⟩
        convert this using 3 <;> simp
      · exact mem_univ _
    · intro hZ i
      have h := hZ (Fin.castLE (Nat.le_add_right k m) i)
      rw [dif_pos (by simp)] at h
      convert h using 3 <;> simp
  rw [hpre, Measure.pi_pi]
  rw [Fin.prod_univ_add]
  have h2 : ∀ i : Fin m, μ (if h : (Fin.natAdd k i).val < k then
      s ⟨(Fin.natAdd k i).val, h⟩ else univ) = 1 := fun i => by simp
  simp only [h2, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dif_pos (by simp)]
  congr 2


/-- Real measure of a preimage under a measurable map. -/
lemma rvs_real_map {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {f : Ω → X} (hf : Measurable f) (μ : Measure Ω) {s : Set X} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp only [Measure.real, Measure.map_apply hf hs]

/-- Real measure of a set measurable for a sub-σ-algebra after trimming. -/
lemma rvs_real_trim {Ω : Type*} {m m0 : MeasurableSpace Ω} (h : m ≤ m0) (μ : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    (μ.trim h).real s = μ.real s := by
  simp only [Measure.real, trim_measurableSet_eq h hs]

/-- Trimming a probability measure gives a probability measure. -/
lemma rvs_trim_isProb {Ω : Type*} {m m0 : MeasurableSpace Ω} (h : m ≤ m0) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.trim h) := by
  constructor
  rw [trim_measurableSet_eq h (MeasurableSet.univ : MeasurableSet[m] Set.univ)]
  exact measure_univ

/-- Bounded difference of two real probabilities on a common σ-algebra. -/
lemma rvs_abs_real_le_one {Ω : Type*} {m : MeasurableSpace Ω} (a b : @Measure Ω m)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (t : Set Ω) :
    |a.real t - b.real t| ≤ 1 := by
  have := measureReal_nonneg (μ := a) (s := t)
  have := measureReal_nonneg (μ := b) (s := t)
  have := measureReal_le_one (μ := a) (s := t)
  have := measureReal_le_one (μ := b) (s := t)
  rw [abs_le]; constructor <;> linarith

/-- Total variation of two pushforwards equals total variation on the comap σ-algebra. -/
lemma rvs_tv_map_eq_trim {Ω X : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X]
    {f : Ω → X} (hf : Measurable f) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistPaper (μ.map f) (ν.map f)
      = @tvDistPaper Ω (MeasurableSpace.comap f mX) (μ.trim hf.comap_le) (ν.trim hf.comap_le) := by
  haveI := rvs_trim_isProb hf.comap_le μ
  haveI := rvs_trim_isProb hf.comap_le ν
  rw [tvDistPaper_eq_iSup_measurableSet (μ.map f) (ν.map f),
    tvDistPaper_eq_iSup_measurableSet (μ.trim hf.comap_le) (ν.trim hf.comap_le)
      (mα := MeasurableSpace.comap f mX)]
  have hval : ∀ s : Set X, MeasurableSet s →
      |(μ.map f).real s - (ν.map f).real s|
        = |(μ.trim hf.comap_le).real (f ⁻¹' s) - (ν.trim hf.comap_le).real (f ⁻¹' s)| := by
    intro s hs
    have hc : MeasurableSet[MeasurableSpace.comap f mX] (f ⁻¹' s) :=
      MeasurableSpace.measurableSet_comap.2 ⟨s, hs, rfl⟩
    rw [rvs_real_map hf μ hs, rvs_real_map hf ν hs,
      rvs_real_trim hf.comap_le μ hc, rvs_real_trim hf.comap_le ν hc]
  apply le_antisymm
  · refine ciSup_le fun s => ?_
    have hb1 : BddAbove (Set.range (fun t : {t : Set Ω // MeasurableSet[MeasurableSpace.comap f mX] t} =>
        |(μ.trim hf.comap_le).real t.1 - (ν.trim hf.comap_le).real t.1|)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact rvs_abs_real_le_one _ _ _⟩
    rw [hval s.1 s.2]
    exact le_ciSup hb1 (⟨f ⁻¹' s.1, MeasurableSpace.measurableSet_comap.2 ⟨s.1, s.2, rfl⟩⟩ :
      {t : Set Ω // MeasurableSet[MeasurableSpace.comap f mX] t})
  · refine ciSup_le fun t => ?_
    obtain ⟨s', hs', hpre⟩ := MeasurableSpace.measurableSet_comap.1 t.2
    have hb2 : BddAbove (Set.range (fun s : {s : Set X // MeasurableSet s} =>
        |(μ.map f).real s.1 - (ν.map f).real s.1|)) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; exact rvs_abs_real_le_one _ _ _⟩
    have h2 := hval s' hs'
    rw [hpre] at h2
    rw [← h2]
    exact le_ciSup hb2 (⟨s', hs'⟩ : {s : Set X // MeasurableSet s})

set_option maxHeartbeats 800000 in
/-- Total variation of the image of a tilted product law under a measurable map,
written on the comap σ-algebra (the abstract form of `rvs_tv`). -/
theorem rvs_tv_marg {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {f : Ω → X} (hf : Measurable f) (G : Measure Ω) [IsProbabilityMeasure G]
    (R : Ω → ℝ) (hR : Measurable R) (hR0 : ∀ ω, 0 ≤ R ω) (hR1 : ∫ ω, R ω ∂G = 1)
    [IsProbabilityMeasure (G.withDensity fun ω => ENNReal.ofReal (R ω))] :
    tvDistPaper ((G.withDensity fun ω => ENNReal.ofReal (R ω)).map f) (G.map f)
      = ∫ ω, max (1 - condExp (MeasurableSpace.comap f ‹MeasurableSpace X›) G R ω) 0 ∂G := by
  rw [tvDistPaper_comm, rvs_tv_map_eq_trim hf]
  exact rvs_tv (MeasurableSpace.comap f ‹MeasurableSpace X›) G hf.comap_le R hR hR0 hR1

set_option maxHeartbeats 800000 in
/-- Soft-regime TV identity (T4): the first-`k` marginal of the particle law `F_t`, against
the `k`-fold product `(f_t)^{⊗k}`, is the expectation under the product law `G_t` of
`max(1 - E[R | first-k σ-algebra], 0)`, where `F_t = G_t.withDensity R`. -/
theorem rvs_tv_marginal {N : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (fd : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ N)
    [IsProbabilityMeasure (oneParticleMeasure (fd t))]
    (R : Config N → ℝ) (hR : Measurable R) (hR0 : ∀ Z, 0 ≤ R Z)
    (hR1 : ∫ Z, R Z ∂(productLaw fd t N) = 1)
    (hF : particleLaw S fin t = (productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z))
    [IsProbabilityMeasure (particleLaw S fin t)] :
    tvDistPaper (marginalLaw S fin t k hk) (productLaw fd t k)
      = ∫ Z, max (1 - condExp (MeasurableSpace.comap (rvsRestrict (X := Phase) hk) inferInstance)
          (productLaw fd t N) R Z) 0 ∂(productLaw fd t N) := by
  haveI hG : IsProbabilityMeasure (productLaw fd t N) := by
    unfold productLaw productMeasure; infer_instance
  have hmarg : (productLaw fd t N).map (rvsRestrict (X := Phase) hk) = productLaw fd t k := by
    unfold productLaw productMeasure; exact rvs_pi_marginal _ hk
  haveI hP : IsProbabilityMeasure ((productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z)) := by
    rw [← hF]; infer_instance
  have hm : marginalLaw S fin t k hk
      = ((productLaw fd t N).withDensity fun Z => ENNReal.ofReal (R Z)).map
          (rvsRestrict (X := Phase) hk) := by
    rw [← hF]; rfl
  rw [hm, ← hmarg]
  exact rvs_tv_marg (rvsRestrict_measurable hk) _ R hR hR0 hR1

end RieszChaos.ProofsB
