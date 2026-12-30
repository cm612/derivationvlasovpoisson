module

public import RieszChaos.ProofsB.SoftReverse.Sds1Bd
public import RieszChaos.ProofsB.SoftReverse.Sde3Gen
public import RieszChaos.ProofsB.SoftReverse.Sde3Pdiff

/-! # Continuity of `t ↦ sdeErr s (P s t) ξ` on `[s,T]` (prefix `sds1_`, step F2)

For a two-point kernel `P` jointly continuous on `[0,T]² × Phase²` and bounded, the functional
`t ↦ sdeErr s (P s t) ξ` is continuous on `[0,T]`, provided that the first-mark derivative
`t ↦ sdeD1 (P s t) z w` is continuous (hypothesis `hDt`; its sup-norm version is the item
`sdg_grad_inc` / the differentiated Volterra equation, not yet available). The remaining pieces
(the symmetrised kernel, the double integral with `W`) are proved here. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- The symmetrised kernel `sdeTQ μ W s (P s t)` is continuous in `t`. -/
lemma sds1_TQ_contOn_t {T s B Cp : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hs : s ∈ softTimeInterval T) (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWc : Continuous (fun q : Phase × Phase => W s q.1 q.2)) (hWB : ∀ a b, |W s a b| ≤ B)
    (hPc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))))
    (hPb : ∀ t ∈ softTimeInterval T, ∀ a b, |P s t a b| ≤ Cp) (z z' : Phase) :
    ContinuousOn (fun t => sdeTQ μ W s (P s t) z z') (softTimeInterval T) := by
  have hP1 : ContinuousOn (fun p : ℝ × Phase => P s p.1 p.2 z') (softTimeInterval T ×ˢ univ) :=
    hPc.comp (f := fun p : ℝ × Phase => ((s, p.1), (p.2, z')))
      (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨⟨hs, hp.1⟩, mem_univ _⟩)
  have hP2 : ContinuousOn (fun p : ℝ × Phase => P s p.1 z p.2) (softTimeInterval T ×ˢ univ) :=
    hPc.comp (f := fun p : ℝ × Phase => ((s, p.1), (z, p.2)))
      (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨⟨hs, hp.1⟩, mem_univ _⟩)
  have hW1 : ContinuousOn (fun p : ℝ × Phase => W s p.2 z) (softTimeInterval T ×ˢ univ) :=
    (hWc.comp (f := fun p : ℝ × Phase => (p.2, z)) (by fun_prop)).continuousOn
  have hW2 : ContinuousOn (fun p : ℝ × Phase => W s p.2 z') (softTimeInterval T ×ˢ univ) :=
    (hWc.comp (f := fun p : ℝ × Phase => (p.2, z')) (by fun_prop)).continuousOn
  have hF : ContinuousOn (fun p : ℝ × Phase =>
      W s p.2 z * P s p.1 p.2 z' + P s p.1 z p.2 * W s p.2 z') (softTimeInterval T ×ˢ univ) :=
    (hW1.mul hP1).add (hP2.mul hW2)
  have hb : ∀ x ∈ softTimeInterval T, ∀ w : Phase,
      |W s w z * P s x w z' + P s x z w * W s w z'| ≤ B * Cp + Cp * B := by
    intro x hx w
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (sds1_abs_mul_le (hWB w z) (hPb x hx w z'))
      (sds1_abs_mul_le (hPb x hx z w) (hWB w z'))
  have hc := sde3_continuousOn_integral (X := ℝ) (softTimeInterval T) μ
    (F := fun t w => W s w z * P s t w z' + P s t z w * W s w z') (M := B * Cp + Cp * B) hF hb
  unfold sdeTQ
  exact hc

/-- Pair statistics of a family of kernels that is pointwise continuous in `t`. -/
lemma sds1_pKA_contOn_t {N : ℕ} {S : Set ℝ} {G : ℝ → Phase → Phase → ℝ}
    (hG : ∀ a b : Phase, ContinuousOn (fun t => G t a b) S) (Z : Config N) :
    ContinuousOn (fun t => pairKernelAverage (G t) Z) S := by
  unfold pairKernelAverage
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact hG _ _
  · simp only [hij, ite_false]
    exact continuousOn_const

/-- The double integral `t ↦ ∫∫ P_{s,t}(z,z') W_s(z,z')` is continuous in `t`. -/
lemma sds1_dbl_contOn_t {T s B Cp : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hs : s ∈ softTimeInterval T) (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWc : Continuous (fun q : Phase × Phase => W s q.1 q.2)) (hWB : ∀ a b, |W s a b| ≤ B)
    (hPc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))))
    (hPb : ∀ t ∈ softTimeInterval T, ∀ a b, |P s t a b| ≤ Cp) :
    ContinuousOn (fun t => ∫ z, (∫ z', P s t z z' * W s z z' ∂μ) ∂μ) (softTimeInterval T) := by
  have hPa : ContinuousOn (fun q : (ℝ × Phase) × Phase => P s q.1.1 q.1.2 q.2)
      ((softTimeInterval T ×ˢ univ) ×ˢ (univ : Set Phase)) :=
    hPc.comp (f := fun q : (ℝ × Phase) × Phase => ((s, q.1.1), (q.1.2, q.2)))
      (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨⟨hs, hq.1.1⟩, mem_univ _⟩)
  have hWa : ContinuousOn (fun q : (ℝ × Phase) × Phase => W s q.1.2 q.2)
      ((softTimeInterval T ×ˢ univ) ×ˢ (univ : Set Phase)) :=
    (hWc.comp (f := fun q : (ℝ × Phase) × Phase => (q.1.2, q.2)) (by fun_prop)).continuousOn
  have hF : ContinuousOn (fun q : (ℝ × Phase) × Phase => P s q.1.1 q.1.2 q.2 * W s q.1.2 q.2)
      ((softTimeInterval T ×ˢ univ) ×ˢ (univ : Set Phase)) := hPa.mul hWa
  have hb : ∀ x ∈ softTimeInterval T ×ˢ (univ : Set Phase), ∀ w : Phase,
      |P s x.1 x.2 w * W s x.2 w| ≤ Cp * B := by
    intro x hx w
    rw [abs_mul]
    exact sds1_abs_mul_le (hPb x.1 hx.1 x.2 w) (hWB x.2 w)
  have hin := sde3_continuousOn_integral (X := ℝ × Phase) (softTimeInterval T ×ˢ (univ : Set Phase)) μ
    (F := fun x w => P s x.1 x.2 w * W s x.2 w) (M := Cp * B) hF hb
  have hout := sde3_continuousOn_integral (X := ℝ) (softTimeInterval T) μ
    (F := fun t z => ∫ z', P s t z z' * W s z z' ∂μ) (M := Cp * B)
    (by
      have h : ContinuousOn (fun p : ℝ × Phase => ∫ w, P s p.1 p.2 w * W s p.2 w ∂μ)
          (softTimeInterval T ×ˢ (univ : Set Phase)) := hin
      exact h)
    (fun t ht z => sde3_abs_integral_le μ (fun w => hb (t, z) ⟨ht, mem_univ _⟩ w))
  exact hout

/-- **F2 (conditional).** Continuity of `t ↦ sdeErr s (P s t) ξ` on `[0,T]` for `s ∈ [0,T]`, assuming the
continuity of the first-mark derivatives `t ↦ sdeD1 (P s t) z w` (hypothesis `hDt`). -/
theorem sds1_sdeErr_contOn_t {N : ℕ} {T s B Cp : ℝ} {χ : ℝ → ℝ} {d : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hs : s ∈ softTimeInterval T) (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWc : Continuous (fun q : Phase × Phase => W s q.1 q.2)) (hWB : ∀ a b, |W s a b| ≤ B)
    (hPc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))))
    (hPb : ∀ t ∈ softTimeInterval T, ∀ a b, |P s t a b| ≤ Cp)
    (hDt : ∀ a b : Phase, ContinuousOn (fun t => sdeD1 (P s t) a b) (Set.Icc s T))
    (ξ : Config N) :
    ContinuousOn (fun t => sdeErr χ d g Φ μ W s (P s t) ξ) (Set.Icc s T) := by
  unfold sdeErr
  have t1 : ContinuousOn (fun t => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.univ.erase i, sdeD1 (P s t) (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k)))
      (Set.Icc s T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ =>
        (hDt (ξ i) (ξ j)).clm_apply continuousOn_const
  have t2 : ContinuousOn (fun t => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 (P s t) (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))) (Set.Icc s T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hDt (ξ i) (ξ j)).clm_apply continuousOn_const
  have hsub : Set.Icc s T ⊆ softTimeInterval T := fun t ht => ⟨hs.1.trans ht.1, ht.2⟩
  have t3 : ContinuousOn (fun t => pairKernelAverage (sdeTQ μ W s (P s t)) ξ) (softTimeInterval T) :=
    sds1_pKA_contOn_t (fun a b => sds1_TQ_contOn_t hs hB hCp hWc hWB hPc hPb a b) ξ
  have t4 := sds1_dbl_contOn_t (μ := μ) hs hB hCp hWc hWB hPc hPb
  exact ((((continuousOn_const.mul t1).sub (continuousOn_const.mul t2)).add (t3.mono hsub))).add (t4.mono hsub)

end RieszChaos.ProofsB
