module
public import RepulsiveChaos.Stress.Rest.Growing.PairPieces
public import RepulsiveChaos.Stress.Rest.Growing.KDerivInt

/-! # Growing work: membership sets of a growing list and the per-pair transfer of `G7` (helpers of `G11`).

For a pair `i < j`, the set `growingPairSet m T i j = {t ∈ [0,T] | i ∈ m t ∧ j ∈ m t}` is measurable and, `m` being monotone,
an up-interval of `[0,T]`: it is `Icc t₀ T` up to the null set `{t₀}` with `t₀ = sInf` (`pair_transfer`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- The times in `[0,T]` at which the pair `(i,j)` is in the growing list. -/
def growingPairSet {n : ℕ} (m : ℝ → Finset (Fin n)) (T : ℝ) (i j : Fin n) : Set ℝ :=
  {t | t ∈ Icc 0 T ∧ i ∈ m t ∧ j ∈ m t}

/-- Finset form to indicator form over the labels (pure finset algebra). -/
theorem memSum_eq {n : ℕ} (M : Finset (Fin n)) (x : Fin n → Fin n → ℝ) :
    ∑ i ∈ M, ∑ j ∈ M.filter (fun j => i < j), x i j =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if i ∈ M ∧ j ∈ M then x i j else 0 := by
  have h1 : ∀ i ∈ M, ∑ j ∈ M.filter (fun j => i < j), x i j =
      ∑ j ∈ Finset.Ioi i, if i ∈ M ∧ j ∈ M then x i j else 0 := by
    intro i hi
    simp only [hi, true_and]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [Finset.mem_filter, Finset.mem_Ioi, and_comm]
  have h2 : ∀ i ∉ M, ∑ j ∈ Finset.Ioi i, (if i ∈ M ∧ j ∈ M then x i j else 0) = 0 := by
    intro i hi
    simp [hi]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_subset (Finset.subset_univ M) (fun i _ hi => h2 i hi)

/-- The growing set is measurable. -/
theorem growingPairSet_measurable {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (i j : Fin n) : MeasurableSet (growingPairSet m p.T i j) := by
  have : growingPairSet m p.T i j = {t | t ∈ Icc 0 p.T ∧ i ∈ m t} ∩ {t | t ∈ Icc 0 p.T ∧ j ∈ m t} := by
    ext t
    simp only [growingPairSet, mem_setOf_eq, mem_inter_iff]
    tauto
  rw [this]
  exact (hm.2 i).inter (hm.2 j)

/-- Finset form to indicator form, pointwise on `[0,T]`. -/
theorem memSum_eq_indicator {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (x : Fin n → Fin n → ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), x i j t =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (growingPairSet m p.T i j).indicator (fun s => x i j s) t := by
  rw [memSum_eq (m t) (fun i j => x i j t)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Set.indicator_apply, growingPairSet, mem_setOf_eq, ht, true_and]

/-- Integrability of a membership sum of pair functions which are continuous on `[0,T]`. -/
theorem memSum_integrableOn {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (x : Fin n → Fin n → ℝ → ℝ) (hx : ∀ i j, i < j → ContinuousOn (x i j) (Icc 0 p.T)) :
    IntegrableOn (fun t => ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), x i j t) (Icc 0 p.T) := by
  have hI : IntegrableOn (fun t => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (growingPairSet m p.T i j).indicator (fun s => x i j s) t) (Icc 0 p.T) := by
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => ?_))
    have hij : i < j := Finset.mem_Ioi.1 hj
    exact ((hx i j hij).integrableOn_compact isCompact_Icc).indicator (growingPairSet_measurable hm i j)
  refine hI.congr_fun (fun t ht => ?_) measurableSet_Icc
  exact (memSum_eq_indicator x ht).symm

/-- The endpoint of an up-interval: `sInf` of a nonempty growing pair set lies in `[0,T]`, the set is `Icc t₀ T`
up to `{t₀}`. -/
theorem growingPairSet_structure {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (i j : Fin n) (hne : (growingPairSet m p.T i j).Nonempty) :
    sInf (growingPairSet m p.T i j) ∈ Icc 0 p.T ∧
      growingPairSet m p.T i j ⊆ Icc (sInf (growingPairSet m p.T i j)) p.T ∧
      Icc (sInf (growingPairSet m p.T i j)) p.T ⊆ growingPairSet m p.T i j ∪ {sInf (growingPairSet m p.T i j)} := by
  set S := growingPairSet m p.T i j with hSdef
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hsub0 : ∀ s ∈ S, s ∈ Icc (0:ℝ) p.T := fun s hs => hs.1
  have hlo : ∀ s ∈ S, sInf S ≤ s := fun s hs => csInf_le hbdd hs
  obtain ⟨s₀, hs₀⟩ := id hne
  have ht₀0 : 0 ≤ sInf S := le_csInf hne (fun s hs => (hsub0 s hs).1)
  have ht₀T : sInf S ≤ p.T := (hlo s₀ hs₀).trans (hsub0 s₀ hs₀).2
  refine ⟨⟨ht₀0, ht₀T⟩, fun s hs => ⟨hlo s hs, (hsub0 s hs).2⟩, ?_⟩
  intro t ht
  by_cases h : t = sInf S
  · exact Or.inr (mem_singleton_iff.2 h)
  · left
    have hlt : sInf S < t := lt_of_le_of_ne ht.1 (fun e => h e.symm)
    obtain ⟨s, hsS, hst⟩ := exists_lt_of_csInf_lt hne hlt
    have htI : t ∈ Icc (0:ℝ) p.T := ⟨ht₀0.trans ht.1, ht.2⟩
    have hsI := hsub0 s hsS
    have hmono := hm.1 s t hsI htI hst.le
    exact ⟨htI, hmono hsS.2.1, hmono hsS.2.2⟩

/-- The transfer of an indicator integral to a set integral over `Icc t₀ T`. -/
theorem indicator_setIntegral_eq {S : Set ℝ} {T t₀ : ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Icc 0 T)
    (hSsub : S ⊆ Icc t₀ T) (hcov : Icc t₀ T ⊆ S ∪ {t₀}) (g : ℝ → ℝ) :
    ∫ t in Icc 0 T, S.indicator g t = ∫ t in Icc t₀ T, g t := by
  rw [setIntegral_indicator hS, inter_eq_right.2 hS0]
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  constructor
  · have : S \ Icc t₀ T = ∅ := by
      ext s
      simp only [mem_diff, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hs => hSsub hs
    rw [this, measure_empty]
  · have hsub' : Icc t₀ T \ S ⊆ {t₀} := fun t ht => (hcov ht.1).resolve_left ht.2
    exact measure_mono_null hsub' (measure_singleton t₀)

/-- Per-pair transfer of `G7` (the blueprint's `radial_ibp`) to indicator integrals over `[0,T]`: with the endpoint
term `E = c(r t₀) K(t₀) - c(r T) K(T)` (`growing_endpoint_cost`), `|E| ≤ 24 λ C_g`. -/
theorem pair_transfer {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ E : ℝ, |E| ≤ 24 * ProfileFamily.Cg * p.lam * Cs ∧
      ∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) t =
        E + (∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) t) +
        (corrC0 p) * p.lam * (∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) t) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl, hT⟩ 0)
  have hSm : MeasurableSet (growingPairSet m p.T i j) := growingPairSet_measurable hm i j
  have hS0 : growingPairSet m p.T i j ⊆ Icc 0 p.T := fun s hs => hs.1
  by_cases hne : (growingPairSet m p.T i j).Nonempty
  · obtain ⟨hmem, hsub, hcov⟩ := growingPairSet_structure hm i j hne
    have hG7 := radial_ibp p a ha g hg i j hij hmem
    have hE1 := growing_endpoint_cost p a ha g hg i j hmem
    have hE2 := growing_endpoint_cost p a ha g hg i j (⟨hT, le_rfl⟩ : p.T ∈ Icc 0 p.T)
    refine ⟨correctionC p 1 (relR a (sInf (growingPairSet m p.T i j)) i j) *
        scalarK g a (sInf (growingPairSet m p.T i j)) i j -
      correctionC p 1 (relR a p.T i j) * scalarK g a p.T i j, ?_, ?_⟩
    · have h := abs_sub (correctionC p 1 (relR a (sInf (growingPairSet m p.T i j)) i j) *
          scalarK g a (sInf (growingPairSet m p.T i j)) i j)
        (correctionC p 1 (relR a p.T i j) * scalarK g a p.T i j)
      linarith
    · have e1 := indicator_setIntegral_eq hSm hS0 hsub hcov
        (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j)
      have e2 := indicator_setIntegral_eq hSm hS0 hsub hcov
        (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j)
      have e3 := indicator_setIntegral_eq hSm hS0 hsub hcov
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j)
      rw [e1, e2, e3, hG7]
  · have hSe : growingPairSet m p.T i j = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    refine ⟨0, ?_, ?_⟩
    · simp only [abs_zero]
      have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hlam) hCs
    · simp [hSe]
