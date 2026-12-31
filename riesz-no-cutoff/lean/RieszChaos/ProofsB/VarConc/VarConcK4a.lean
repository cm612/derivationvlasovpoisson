module

public import RieszChaos.ProofsB.VarConc.VarConcK2

/-! # K4a: width slack, radii sums, time-cut profile `concF`, probability laws -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The set of admissible radii in the definition of `concWidth`, for a general law. -/
def concRadii {α : Type*} [MeasurableSpace α] (m : α → ℝ) (lam : ℝ) (μ : Measure α) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ, 1 - lam ≤ μ.real {z | |m z - c| ≤ r}}

/-- The infimum of admissible radii is nonnegative. -/
lemma conc_radii_sInf_nonneg {α : Type*} [MeasurableSpace α] (m : α → ℝ) (lam : ℝ)
    (μ : Measure α) : 0 ≤ sInf (concRadii m lam μ) :=
  Real.sInf_nonneg fun r hr => hr.1

/-- Slack: for a probability law and `|m| ≤ 1`, there is an admissible interval whose radius
is below the infimum plus any positive slack `η`. -/
lemma conc_radii_slack {α : Type*} [MeasurableSpace α] (m : α → ℝ) (hm1 : ∀ z, |m z| ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ : Measure α) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    ∃ c r : ℝ, 0 ≤ r ∧ r < sInf (concRadii m lam μ) + η ∧
      1 - lam ≤ μ.real {z | |m z - c| ≤ r} := by
  have hne : (concRadii m lam μ).Nonempty := by
    refine ⟨1, zero_le_one, 0, ?_⟩
    have : {z | |m z - 0| ≤ 1} = Set.univ := by
      ext z; simp only [sub_zero, mem_setOf_eq, mem_univ, iff_true]; exact hm1 z
    rw [this, probReal_univ]
    linarith
  have hlt : sInf (concRadii m lam μ) < sInf (concRadii m lam μ) + η := by linarith
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨hr0, c, hc⟩ := hr
  exact ⟨c, r, hr0, hrlt, hc⟩

/-- Sums of radii along a chain: `∑_{j<n} (r_j + r_{j+1}) ≤ 2 ∑_{j ≤ n} r_j`. -/
lemma conc_sum_radii (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (n : ℕ) :
    ∑ j ∈ Finset.range n, (r j + r (j + 1)) ≤ 2 * ∑ j ∈ Finset.range (n + 1), r j := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range n, r j ≤ ∑ j ∈ Finset.range (n + 1), r j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ n))
      (fun j _ _ => hr j)
  have h2 : ∑ j ∈ Finset.range n, r (j + 1) ≤ ∑ j ∈ Finset.range (n + 1), r j := by
    rw [Finset.sum_range_succ' r n]
    have : 0 ≤ ∑ j ∈ Finset.range n, r j := Finset.sum_nonneg fun j _ => hr j
    linarith [hr 0]
  linarith

/-- A single radius is bounded by the sum of the radii over a range containing it. -/
lemma conc_single_le_sum (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (j n : ℕ) (hj : j ≤ n) :
    r j ≤ ∑ i ∈ Finset.range (n + 1), r i :=
  Finset.single_le_sum (f := r) (fun i _ => hr i) (Finset.mem_range.2 (by omega))

/-- Final-time particle law: `particleLaw S fin (t - t)` is the initial product law. -/
lemma conc_particleLaw_self {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (fin : Phase → ℝ) (t : ℝ) :
    particleLaw S fin (t - t) = initialProductLaw fin N := by
  rw [sub_self]
  unfold particleLaw pushforwardLaw
  rw [show S 0 = id from funext hS.zero, Measure.map_id]

open Classical in
/-- The time-cut profile: equal to `f` on `[0, T+1]` and to `f 0` outside, so that all its
time slices are probability densities and it is jointly measurable. -/
noncomputable def concF (T : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  if s ∈ profileTimeInterval T then f s z else f 0 z

/-- On the time interval, `concF` is `f`. -/
lemma concF_eq_of_mem {T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    concF T f s = f s := by
  funext z
  simp [concF, hs]

/-- Joint continuity of the profile on `[0, T+1] × Phase` gives continuity of each slice. -/
lemma conc_slice_continuous {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) : Continuous (f s) := by
  have hcont := hf.toBaseProfile.classical.contDiffOn.continuousOn
  have h := hcont.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z : Phase => (mem_prod.2 ⟨hs, mem_univ z⟩ : ((s, z) : ℝ × Phase) ∈ profileTimeInterval T ×ˢ univ))
  exact h

/-- `concF` is jointly measurable. -/
lemma concF_measurable {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f) :
    Measurable (fun p : ℝ × Phase => concF T f p.1 p.2) := by
  classical
  have hcont := hf.toBaseProfile.classical.contDiffOn.continuousOn
  have h0 : Continuous (fun z : Phase => f 0 z) := conc_slice_continuous hf (s := 0)
    ⟨le_rfl, by linarith [hf.toBaseProfile.hT]⟩
  have hs : MeasurableSet (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hg : ContinuousOn (fun p : ℝ × Phase => f 0 p.2) (profileTimeInterval T ×ˢ univ)ᶜ :=
    (h0.comp continuous_snd).continuousOn
  have key := ContinuousOn.measurable_piecewise (f := fun p : ℝ × Phase => f p.1 p.2)
    (g := fun p : ℝ × Phase => f 0 p.2) hcont hg hs
  convert key using 1
  funext p
  by_cases hp : p.1 ∈ profileTimeInterval T
  · simp [concF, Set.piecewise, hp]
  · simp [concF, Set.piecewise, hp]

/-- Every time slice of `concF` is a probability density, so every particle law of `concF`
is a probability measure. -/
lemma conc_concF_particle_isProb {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) (s : ℝ) (τ : ℝ) :
    IsProbabilityMeasure (particleLaw S (concF T f s) τ) := by
  by_cases hs : s ∈ profileTimeInterval T
  · rw [concF_eq_of_mem hs]
    exact conc_particleLaw_isProb hf hS hs τ
  · have h0 : concF T f s = f 0 := by
      funext z
      simp [concF, hs]
    rw [h0]
    have hmem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.toBaseProfile.hT]⟩
    exact conc_particleLaw_isProb hf hS hmem τ

end RieszChaos.ProofsB
