module

public import ChaosF.Section7.Proofs.SignedColourJensen

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Decouple the tuple weights from outside sources, then group by the
single receiver. The colour-restricted receiver weight sees only marks
in the first colour. Its impulse sum uses every mark in the second. -/
theorem signed_grouped_colour {N m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (w : (Fin (m+1) → Fin N) → ℝ)
    (hw : ∀ t, 0 ≤ w t)
    (X : Fin N → Fin N → V) (Φ : V → ℝ)
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ) :
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let π := fun (c : Fin N → Bool) (i : Fin N) =>
      ∑ t∈E, if t 0=i ∧ (∀ j∈T t, c j=true) then w t else 0
    let Y := fun (c : Fin N → Bool) (i : Fin N) =>
      ∑ j, if c j=false then (2:ℝ) • X i j else 0
    (∑ t∈E, w t*Φ (∑ j∈Finset.univ \ T t, X (t 0) j)) ≤
      (2:ℝ)^(m+1) * ∫ c, ∑ i, π c i*Φ (Y c i) ∂signedColourLaw (Fin N) := by
  classical
  let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
  let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let π := fun (c : Fin N → Bool) (i : Fin N) =>
    ∑ t∈E, if t 0=i ∧ (∀ j∈T t, c j=true) then w t else 0
  let Y := fun (c : Fin N → Bool) (i : Fin N) =>
    ∑ j, if c j=false then (2:ℝ) • X i j else 0
  let μ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure μ := by unfold μ signedColourLaw; infer_instance
  let K := fun t : Fin (m+1) → Fin N => {c : Fin N → Bool | ∀ j∈T t, c j=true}
  let L := ∑ t∈E, w t*Φ (∑ j∈Finset.univ \ T t, X (t 0) j)
  have hK (t) : MeasurableSet (K t) := MeasurableSet.of_discrete
  have hcard (t) (ht : t∈E) : (T t).card=m+1 := by
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp ht).2,Finset.card_univ,Fintype.card_fin]
  have hweight (t) (ht : t∈E) : (μ (K t)).toReal = ((2:ℝ)⁻¹)^(m+1) := by
    change (signedColourLaw (Fin N) {c | ∀ j∈T t, c j=true}).toReal = _
    rw [signed_colour_cylinder (T t) (fun _ => true),hcard t ht,ENNReal.toReal_pow,ENNReal.toReal_inv]
    norm_num
  have hY (t) (c) (hc : c∈K t) :
      (∑ j∈Finset.univ \ T t, if c j=false then (2:ℝ) • X (t 0) j else 0) = Y c (t 0) := by
    unfold Y
    refine Finset.sum_subset Finset.sdiff_subset (fun j hj hj' => ?_)
    have hT : j∈T t := by
      by_contra! he
      exact hj' (Finset.mem_sdiff.mpr ⟨hj,he⟩)
    simp [hc j hT]
  have hJ (t) (ht : t∈E) : ((2:ℝ)⁻¹)^(m+1) *
      (w t*Φ (∑ j∈Finset.univ \ T t, X (t 0) j)) ≤
      ∫ c, if c∈K t then w t*Φ (Y c (t 0)) else 0 ∂μ := by
    have hDis : Disjoint (T t) (Finset.univ \ T t) :=
      Finset.disjoint_left.mpr fun j hj hj' => (Finset.mem_sdiff.mp hj').2 hj
    have hj := signed_colour_jensen (T t) (Finset.univ \ T t) hDis (X (t 0)) Φ hΦ hcΦ
    change (μ (K t)).toReal*Φ (∑ j∈Finset.univ \ T t, X (t 0) j) ≤
      ∫ c in K t, Φ (∑ j∈Finset.univ \ T t, if c j=false then (2:ℝ) • X (t 0) j else 0) ∂μ at hj
    rw [hweight t ht,setIntegral_congr_fun (hK t) (fun c hc => congrArg Φ (hY t c hc))] at hj
    have he : (fun c => if c∈K t then w t*Φ (Y c (t 0)) else 0) =
        (K t).indicator (fun c => w t*Φ (Y c (t 0))) := by
      funext c
      by_cases hc : c∈K t <;> simp [Set.indicator,hc]
    rw [he,integral_indicator (hK t),integral_const_mul]
    exact (by ring : ((2:ℝ)⁻¹)^(m+1)*(w t*Φ _) = w t*(((2:ℝ)⁻¹)^(m+1)*Φ _)).le.trans
      (mul_le_mul_of_nonneg_left hj (hw t))
  have hGroup (c) : (∑ i, π c i*Φ (Y c i)) =
      ∑ t∈E, if c∈K t then w t*Φ (Y c (t 0)) else 0 := by
    simp only [π,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    change (∑ i, (if t 0=i ∧ (∀ j∈T t, c j=true) then w t else 0)*Φ (Y c i)) = _
    by_cases hc : c∈K t
    · rw [if_pos hc]
      have hc' : ∀ j∈T t, c j=true := hc
      rw [Finset.sum_eq_single (t 0)]
      · rw [if_pos (And.intro rfl hc')]
      · intro i _ hi
        have hnot : ¬ (t 0=i ∧ (∀ j∈T t, c j=true)) := fun H => hi H.1.symm
        rw [if_neg hnot,zero_mul]
      · simp
    · rw [if_neg hc]
      have hc' : ¬∀ j∈T t, c j=true := hc
      apply Finset.sum_eq_zero
      intro i _
      have hnot : ¬ (t 0=i ∧ (∀ j∈T t, c j=true)) := fun H => hc' H.2
      rw [if_neg hnot,zero_mul]
  change L ≤ (2:ℝ)^(m+1)*∫ c, ∑ i, π c i*Φ (Y c i) ∂μ
  have h := Finset.sum_le_sum hJ
  rw [←Finset.mul_sum,←integral_finsetSum E (fun _ _ => Integrable.of_finite)] at h
  simp_rw [←hGroup] at h
  have he : ((2:ℝ)^(m+1))*(((2:ℝ)⁻¹)^(m+1)) = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ (by norm_num),one_pow]
  have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2^(m+1) by positivity)
  rwa [←mul_assoc,he,one_mul] at h'

end ChaosF.S7
