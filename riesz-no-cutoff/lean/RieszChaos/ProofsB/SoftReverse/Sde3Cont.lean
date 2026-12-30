module

public import RieszChaos.ProofsB.SoftReverse.Sde3Gen
public import RieszChaos.ProofsB.SoftReverse.SdeDefs

/-! # Continuity and bounds of the kernel integrals (prefix `sde3_`, steps T2 and T5)

Abstract kernels `W : ℝ → Phase → Phase → ℝ` and `P : ℝ → ℝ → Phase → Phase → ℝ` with
`W` jointly continuous on `[0,T] × Phase²` and bounded by `B`, and `P_{s,t}` jointly continuous
on `[0,T]² × Phase²` and bounded by `Cp`, for a fixed time `t ∈ [0,T]`.
* `sde3_TQ_contOn`: `(s,z,z') ↦ sdeTQ μ W s (P s t) z z'` is continuous on `[0,T] × Phase²`;
* `sde3_H_contOn`: `H = W + W^T - sdeTQ` is continuous and bounded;
* `sde3_C_contOn`: `s ↦ ∫∫ P_{s,t} W_s` is continuous on `[0,T]`;
* `sde3_pKA_contOn`: `s ↦ pairKernelAverage (G s) (ξ s)` is continuous for a jointly continuous `G`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 800000 in
/-- Joint continuity of the symmetrised transported kernel `sdeTQ μ W s (P s t)` on `[0,T]×Phase²`. -/
lemma sde3_TQ_contOn {T t B Cp : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (ht : t ∈ softTimeInterval T) (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |W s a b| ≤ B)
    (hPc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))))
    (hPb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |P s t a b| ≤ Cp) :
    ContinuousOn (fun p : ℝ × (Phase × Phase) => sdeTQ μ W p.1 (P p.1 t) p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  set S : Set (ℝ × (Phase × Phase)) := softTimeInterval T ×ˢ (univ : Set (Phase × Phase)) with hS
  have hW1 : ContinuousOn (fun q : (ℝ × (Phase × Phase)) × Phase => W q.1.1 q.2 q.1.2.1) (S ×ˢ univ) :=
    hWc.comp (f := fun q : (ℝ × (Phase × Phase)) × Phase => (q.1.1, (q.2, q.1.2.1)))
      (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.1.1, mem_univ _⟩)
  have hW2 : ContinuousOn (fun q : (ℝ × (Phase × Phase)) × Phase => W q.1.1 q.2 q.1.2.2) (S ×ˢ univ) :=
    hWc.comp (f := fun q : (ℝ × (Phase × Phase)) × Phase => (q.1.1, (q.2, q.1.2.2)))
      (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.1.1, mem_univ _⟩)
  have hP1 : ContinuousOn (fun q : (ℝ × (Phase × Phase)) × Phase => P q.1.1 t q.2 q.1.2.2) (S ×ˢ univ) :=
    hPc.comp (f := fun q : (ℝ × (Phase × Phase)) × Phase => ((q.1.1, t), (q.2, q.1.2.2)))
      (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨⟨hq.1.1, ht⟩, mem_univ _⟩)
  have hP2 : ContinuousOn (fun q : (ℝ × (Phase × Phase)) × Phase => P q.1.1 t q.1.2.1 q.2) (S ×ˢ univ) :=
    hPc.comp (f := fun q : (ℝ × (Phase × Phase)) × Phase => ((q.1.1, t), (q.1.2.1, q.2)))
      (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨⟨hq.1.1, ht⟩, mem_univ _⟩)
  have hF : ContinuousOn (fun q : (ℝ × (Phase × Phase)) × Phase =>
      W q.1.1 q.2 q.1.2.1 * P q.1.1 t q.2 q.1.2.2 + P q.1.1 t q.1.2.1 q.2 * W q.1.1 q.2 q.1.2.2)
      (S ×ˢ univ) :=
    (hW1.mul hP1).add (hP2.mul hW2)
  have hb : ∀ x ∈ S, ∀ w : Phase, |W x.1 w x.2.1 * P x.1 t w x.2.2 + P x.1 t x.2.1 w * W x.1 w x.2.2|
      ≤ B * Cp + Cp * B := by
    intro x hx w
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (hWb x.1 hx.1 w x.2.1) (hPb x.1 hx.1 w x.2.2) (abs_nonneg _) hB)
      (mul_le_mul (hPb x.1 hx.1 x.2.1 w) (hWb x.1 hx.1 w x.2.2) (abs_nonneg _) hCp)
  have hc := sde3_continuousOn_integral (X := ℝ × (Phase × Phase)) S μ
    (F := fun x w => W x.1 w x.2.1 * P x.1 t w x.2.2 + P x.1 t x.2.1 w * W x.1 w x.2.2) hF hb
  exact hc

set_option maxHeartbeats 800000 in
/-- Joint continuity of the kernel `H = W(z,z') + W(z',z) - sdeTQ` on `[0,T]×Phase²`. -/
lemma sde3_H_contOn {T t B Cp : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (ht : t ∈ softTimeInterval T) (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |W s a b| ≤ B)
    (hPc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))))
    (hPb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |P s t a b| ≤ Cp) :
    ContinuousOn (fun p : ℝ × (Phase × Phase) =>
        W p.1 p.2.1 p.2.2 + W p.1 p.2.2 p.2.1 - sdeTQ μ W p.1 (P p.1 t) p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hT := sde3_TQ_contOn (μ := μ) ht hB hCp hWc hWb hPc hPb
  have hWs : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.2 p.2.1)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    hWc.comp (f := fun p : ℝ × (Phase × Phase) => (p.1, (p.2.2, p.2.1)))
      (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.1, mem_univ _⟩)
  exact ((hWc.add hWs).sub hT)

set_option maxHeartbeats 800000 in
/-- The pointwise bound `|sdeTQ| ≤ B Cp + Cp B`. -/
lemma sde3_TQ_abs_le {T t B Cp : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |W s a b| ≤ B)
    (hPb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |P s t a b| ≤ Cp)
    {s : ℝ} (hs : s ∈ softTimeInterval T) (z z' : Phase) :
    |sdeTQ μ W s (P s t) z z'| ≤ B * Cp + Cp * B := by
  unfold sdeTQ
  refine sde3_abs_integral_le μ (fun w => ?_)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hWb s hs w z) (hPb s hs w z') (abs_nonneg _) hB)
    (mul_le_mul (hPb s hs z w) (hWb s hs w z') (abs_nonneg _) hCp)

set_option maxHeartbeats 800000 in
/-- Continuity of `s ↦ ∫∫ P_{s,t}(z,z') W_s(z,z')`. -/
lemma sde3_C_contOn {T t B Cp : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (ht : t ∈ softTimeInterval T) (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |W s a b| ≤ B)
    (hPc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (univ : Set (Phase × Phase))))
    (hPb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |P s t a b| ≤ Cp) :
    ContinuousOn (fun s : ℝ => ∫ z, (∫ z', P s t z z' * W s z z' ∂μ) ∂μ) (softTimeInterval T) := by
  set S : Set (ℝ × Phase) := softTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hF1 : ContinuousOn (fun q : (ℝ × Phase) × Phase => P q.1.1 t q.1.2 q.2 * W q.1.1 q.1.2 q.2)
      (S ×ˢ univ) := by
    have hP : ContinuousOn (fun q : (ℝ × Phase) × Phase => P q.1.1 t q.1.2 q.2) (S ×ˢ univ) :=
      hPc.comp (f := fun q : (ℝ × Phase) × Phase => ((q.1.1, t), (q.1.2, q.2)))
        (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨⟨hq.1.1, ht⟩, mem_univ _⟩)
    have hW : ContinuousOn (fun q : (ℝ × Phase) × Phase => W q.1.1 q.1.2 q.2) (S ×ˢ univ) :=
      hWc.comp (f := fun q : (ℝ × Phase) × Phase => (q.1.1, (q.1.2, q.2)))
        (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.1.1, mem_univ _⟩)
    exact hP.mul hW
  have hb1 : ∀ x ∈ S, ∀ w : Phase, |P x.1 t x.2 w * W x.1 x.2 w| ≤ Cp * B := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul (hPb x.1 hx.1 x.2 w) (hWb x.1 hx.1 x.2 w) (abs_nonneg _) hCp
  have hin : ContinuousOn (fun x : ℝ × Phase => ∫ w, P x.1 t x.2 w * W x.1 x.2 w ∂μ) S :=
    sde3_continuousOn_integral S μ (F := fun x w => P x.1 t x.2 w * W x.1 x.2 w) hF1 hb1
  have hout := sde3_continuousOn_integral (X := ℝ) (softTimeInterval T) μ
    (F := fun s z => ∫ z', P s t z z' * W s z z' ∂μ) (M := Cp * B)
    (by
      have : ContinuousOn (fun p : ℝ × Phase => ∫ w, P p.1 t p.2 w * W p.1 p.2 w ∂μ) S := hin
      exact this)
    (fun s hs z => by
      refine (sde3_abs_integral_le μ (fun w => ?_))
      exact hb1 (s, z) ⟨hs, mem_univ _⟩ w)
  exact hout

set_option maxHeartbeats 800000 in
/-- Continuity of the pair statistic of a jointly continuous kernel along the Vlasov coordinates. -/
lemma sde3_pKA_contOn {T : ℝ} {N : ℕ} {G : ℝ → Phase → Phase → ℝ} (ξ : ℝ → Config N)
    (hG : ContinuousOn (fun p : ℝ × (Phase × Phase) => G p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hξ : ContinuousOn ξ (softTimeInterval T)) :
    ContinuousOn (fun s => pairKernelAverage (G s) (ξ s)) (softTimeInterval T) := by
  unfold pairKernelAverage
  refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hξi : ContinuousOn (fun s => ξ s i) (softTimeInterval T) :=
      (continuous_apply i).comp_continuousOn hξ
    have hξj : ContinuousOn (fun s => ξ s j) (softTimeInterval T) :=
      (continuous_apply j).comp_continuousOn hξ
    have hmap : ContinuousOn (fun s : ℝ => (s, (ξ s i, ξ s j))) (softTimeInterval T) :=
      continuousOn_id.prodMk (hξi.prodMk hξj)
    exact hG.comp hmap (fun s hs => ⟨hs, mem_univ _⟩)
  · simp only [hij, if_false]
    exact continuousOn_const

end RieszChaos.ProofsB
