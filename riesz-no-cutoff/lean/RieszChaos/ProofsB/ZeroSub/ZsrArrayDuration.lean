module

public import RieszChaos.ProofsB.ZeroSub.ZsrSeedFamily
public import RieszChaos.ProofsB.ZeroSub.ZsrDataDuration
public import RieszChaos.ProofsB.ZeroSub.ZsbFixed

/-! # Duration estimate for the common mixture backward array -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

set_option maxHeartbeats 650000 in
/-- First conjunct of the small-cutoff estimates for the same backward
array used in the fixed-cutoff approximation. -/
theorem zsr_array_duration_core {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {D : LinearisedData α T f} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (hχ : SmoothCutoff χ)
    {P : ZsbArray D F χ} (hP : ZsbRealisation P) (hfixed : ZsbFixed P)
    (hrow : ∀ n t, t ∈ profileTimeInterval T → ∀ z, F n t (D.Φ t 0 z) = F n 0 z)
    (hgen : ∀ R : ℝ, 0 < R → ∀ l : ℝ, 0 < l → l < 1/8 →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ z y,
        |regularisedPulledBackKernel α χ R (F n) D.Φ t z y| ≤
          A * (F n 0 z)^(-(2*l)) * (F n 0 y)^(-(2*l)))
    (hc : ∀ l : ℝ, 0 < l → l < 1/8 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ y,
        (∫ z, (F n 0 z)^(-(2*l)) * |regularisedPulledBackKernel α χ R (F n) D.Φ t z y|
          ∂vlasovMeasure (F n) 0) ≤ C * (F n 0 y)^(-(2*l))) :
    ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 → ∀ l : ℝ, 0 < l → l < 1/8 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
        ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
        ∀ t ∈ processTimeInterval T, s ≤ t → ∀ z w,
        |(P R hR N hN).P s t z w| ≤ C * R^(-1+d) *
          (F N 0 z)^(-(2*l)) * (F N 0 w)^(-(2*l)) := by
  intro d _ hd _ l hl hu
  obtain ⟨C, hC, hcol⟩ := hc l hl hu
  have hcont (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 1 ≤ n) (a b : Phase) :
      ContinuousOn (fun r => regularisedPulledBackKernel α χ R (F n) D.Φ r a b)
        (processTimeInterval T) := by
    obtain ⟨_, _, _, hK, _⟩ := hP R hR n hn
    have hmap : MapsTo (fun r : ℝ => (r, (a,b))) (processTimeInterval T)
        (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := fun r hr =>
      ⟨⟨hr.1, hr.2.trans (le_add_of_nonneg_right zero_le_one)⟩, mem_univ (a,b)⟩
    have hp : Continuous (fun r : ℝ => (r, (a,b))) := continuous_id.prodMk continuous_const
    have hv := ContinuousOn.comp
      (g := fun x : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel α χ R (F n) D.Φ x.1 x.2.1 x.2.2)
      (f := fun r : ℝ => (r, (a,b))) hK.cont hp.continuousOn hmap
    exact hv
  obtain ⟨S, hS, hseed⟩ := zsr_seed_weighted hα hf H D hχ hrow hcont hl hu
  obtain ⟨W, _, hw⟩ := zsb_weight_norm H hl hu
  refine ⟨S * Real.exp (4 * C * T), by positivity, fun R hR hR1 n hn s hs t ht _ z y => ?_⟩
  obtain ⟨hc, hprob, hT, hK, hrepr⟩ := hP R hR n hn
  letI := hprob
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hpos z : 0 < F n 0 z := (H.trans n hn).positive 0 h0 z
  have hcont : Continuous (F n 0) := by
    have hm : MapsTo (fun z : Phase => ((0 : ℝ), z)) (univ : Set Phase)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      fun z _ => ⟨h0, mem_univ z⟩
    have hp : Continuous (fun z : Phase => ((0 : ℝ), z)) :=
      continuous_const.prodMk continuous_id
    have hv := ContinuousOn.comp (g := fun x : ℝ × Phase => F n x.1 x.2)
      (f := fun z : Phase => ((0 : ℝ), z)) (H.trans n hn).contDiffOn.continuousOn hp.continuousOn hm
    exact continuousOn_univ.1 hv
  letI : (vlasovMeasure (F n) 0).IsOpenPosMeasure := be_openPos_of_pos hcont.measurable hpos
  let w := fun z => F n 0 z ^ (-(2*l))
  have hwc : Continuous w := hcont.rpow_const (fun z => Or.inl (hpos z).ne')
  have hw0 z : 0 < w z := Real.rpow_pos_of_pos (hpos z) _
  have hwi := (memLp_two_iff_integrable_sq (hw n hn 0 h0).1.aestronglyMeasurable).1 (hw n hn 0 h0).1
  obtain ⟨B, hB, hb⟩ := hfixed R hR l hl hu
  have hKbP (s : ℝ) (hs : s ∈ profileTimeInterval T)
      (t : ℝ) (ht : t ∈ profileTimeInterval T) (z y : Phase) :
      |(P R hR n hn).P s t z y| ≤ B * w z * w y := by
    have h := ((hb n hn).2 s hs t ht).2.2 z y
    have hn1 := norm_nonneg (fderiv ℝ (Function.uncurry ((P R hR n hn).P s t)) (z,y))
    let J := fun p : Phase × Phase => derivWithin (fun u => (P R hR n hn).P s u p.1 p.2)
      (profileTimeInterval T) t
    have hn2 := abs_nonneg (J (z,y))
    have hn3 := norm_nonneg (fderiv ℝ J (z,y))
    have hsum := h.2.2
    change |(P R hR n hn).P s t z y| + _ + |J (z,y)| + _ ≤ B * w z * w y at hsum
    linarith only [hsum, hn1, hn2, hn3]
  obtain ⟨A, hA, hgenR⟩ := hgen R hR l hl hu
  have hKb (r : ℝ) (hr : r ∈ profileTimeInterval T) (z y : Phase) :
      |regularisedPulledBackKernel α χ R (F n) D.Φ r z y| ≤ A * w z * w y :=
    hgenR n hn r hr z y
  have hsub : processTimeInterval T ⊆ profileTimeInterval T :=
    fun _ hr => ⟨hr.1, hr.2.trans (by linarith)⟩
  have hsharp := zsr_backwardData_duration hT hK (P R hR n hn) hc hrepr
    hwc hw0 hwi hA hB hC (mul_nonneg hS (Real.rpow_nonneg hR.le _)) hKb hKbP
    (fun r hr => hcol R hR n hn r (hsub hr)) (hseed R hR hR1 n hn) s hs t ht z y
  refine hsharp.trans ?_
  apply mul_le_mul_of_nonneg_right _ (hw0 y).le
  apply mul_le_mul_of_nonneg_right _ (hw0 z).le
  rw [mul_right_comm S]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hS (Real.exp_pos _).le)
  exact Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)

set_option maxHeartbeats 500000 in
theorem zsr_array_duration {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hχ : SmoothCutoff χ)
    {P : ZsbArray D (zsbF hα hf g) χ} (hP : ZsbRealisation P) (hfixed : ZsbFixed P) :
    ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 → ∀ l : ℝ, 0 < l → l < 1/8 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
        ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
        ∀ t ∈ processTimeInterval T, s ≤ t → ∀ z w,
        |(P R hR N hN).P s t z w| ≤ C * R^(-1+d) *
          (zsbF hα hf g N 0 z)^(-(2*l)) * (zsbF hα hf g N 0 w)^(-(2*l)) := by
  refine zsr_array_duration_core (F := zsbF hα hf g) hα hf (zsb_family hα hf hg) hχ hP hfixed
    (fun n t ht z => zsb_row_eq hα hf D.frame.characteristics g (zovEta n) ht z)
    ?_ (fun l hl hu => zsb_col hα hf hg D hχ hl hu)
  intro R hR l hl hu
  obtain ⟨A, hA, hgen⟩ := zsb_gen_jets hα hf hg D.frame.characteristics hχ hR hl hu
  exact ⟨A, hA, fun n hn t ht z y =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hgen n hn t ht (z,y))⟩

#print axioms zsr_array_duration_core
#print axioms zsr_array_duration

end RieszChaos.ProofsB
