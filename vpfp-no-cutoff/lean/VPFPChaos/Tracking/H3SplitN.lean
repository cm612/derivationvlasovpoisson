module

public import VPFPChaos.Tracking.H3ProjectionCore
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Splitting `Fin n` coordinates into the first `k` and the remaining `n - k`

This file supplies the coordinate split used by the H3 initial density
comparison, with the same measure-preserving Fubini API as `Fin.append` but for
an arbitrary pair `k ≤ n`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Split a configuration of `n` phases into its first `k` and remaining `n - k`
coordinates. -/
noncomputable def trkH3_appendN {k n : ℕ} (hk : k ≤ n)
    (p : (Fin k → Phase) × (Fin (n - k) → Phase)) : Fin n → Phase :=
  fun i =>
    if h : i.val < k then p.1 ⟨i.val, h⟩
    else p.2 ⟨i.val - k, by omega⟩

/-- `trkH3_appendN` is measurable. -/
lemma trkH3_appendN_measurable {k n : ℕ} (hk : k ≤ n) :
    Measurable (trkH3_appendN hk) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i.val < k
  · simp only [trkH3_appendN, h, dif_pos]
    exact (measurable_pi_apply (⟨i.val, h⟩ : Fin k)).comp measurable_fst
  · simp only [trkH3_appendN, h, dif_neg, not_false_eq_true]
    exact (measurable_pi_apply (⟨i.val - k, by omega⟩ : Fin (n - k))).comp measurable_snd

/-- `trkH3_appendN` preserves the product Lebesgue measure. -/
lemma trkH3_measurePreserving_appendN {k n : ℕ} (hk : k ≤ n) :
    MeasurePreserving (trkH3_appendN hk)
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin (n - k) → Phase)))
      (volume : Measure (Fin n → Phase)) := by
  haveI hPhaseSF : SigmaFinite (volume : Measure Phase) := inferInstance
  haveI hkSF : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    rw [volume_pi]; infer_instance
  haveI hjSF : SigmaFinite (volume : Measure (Fin (n - k) → Phase)) := by
    rw [volume_pi]; infer_instance
  haveI hnSF : SigmaFinite (volume : Measure (Fin n → Phase)) := by
    rw [volume_pi]; infer_instance
  refine ⟨trkH3_appendN_measurable hk, ?_⟩
  have hvol : (volume : Measure (Fin n → Phase)) =
      Measure.pi (fun _ : Fin n => (volume : Measure Phase)) := volume_pi
  rw [hvol]
  refine (Measure.pi_eq (μ := fun _ : Fin n => (volume : Measure Phase))
    (μ' := Measure.map (trkH3_appendN hk)
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin (n - k) → Phase)))) ?_).symm
  intro s hs
  rw [Measure.map_apply (trkH3_appendN_measurable hk) (MeasurableSet.univ_pi hs)]
  have hpre : (trkH3_appendN hk) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i : Fin k => s (Fin.castLE hk i))) ×ˢ
        (Set.univ.pi (fun i : Fin (n - k) => s (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i)))) := by
    ext p
    constructor
    · intro hp
      constructor
      · intro i _
        have h := hp (Fin.castLE hk i) trivial
        simp only [trkH3_appendN, Fin.val_castLE, i.isLt, dif_pos] at h
        simpa using h
      · intro i _
        have h := hp (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i)) trivial
        simp only [trkH3_appendN, Fin.val_cast, Fin.val_natAdd] at h
        have hnot : ¬ k + i.val < k := by omega
        simp only [hnot, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left] at h
        simpa using h
    · intro hp i _
      have hi := i.isLt
      by_cases hlt : i.val < k
      · have h := hp.1 ⟨i.val, hlt⟩ trivial
        have heq : i = Fin.castLE hk ⟨i.val, hlt⟩ := by ext; simp
        rw [heq]
        simp only [trkH3_appendN, Fin.val_castLE, hlt, dif_pos]
        simpa using h
      · have hge : k ≤ i.val := le_of_not_gt hlt
        have h := hp.2 ⟨i.val - k, by omega⟩ trivial
        have heq : i = Fin.cast (Nat.add_sub_of_le hk)
            (Fin.natAdd k ⟨i.val - k, by omega⟩) := by
          ext; simp; omega
        rw [heq]
        simp only [trkH3_appendN, Fin.val_cast, Fin.val_natAdd]
        have hnot : ¬ k + (i.val - k) < k := by omega
        simp only [hnot, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left]
        simpa using h
  rw [hpre, Measure.prod_prod]
  have hkvol : (volume : Measure (Fin k → Phase)) =
      Measure.pi (fun _ : Fin k => (volume : Measure Phase)) := volume_pi
  have hjvol : (volume : Measure (Fin (n - k) → Phase)) =
      Measure.pi (fun _ : Fin (n - k) => (volume : Measure Phase)) := volume_pi
  rw [hkvol, hjvol]
  rw [Measure.pi_pi, Measure.pi_pi]
  -- identify the product with the product over `Fin (k + (n - k))`
  let hkj : k + (n - k) = n := Nat.add_sub_of_le hk
  let s' : Fin (k + (n - k)) → Set Phase := fun i => s (Fin.cast hkj i)
  have hprod := Fin.prod_univ_add (fun i : Fin (k + (n - k)) =>
    (volume : Measure Phase) (s' i))
  have hprodR : (∏ i : Fin (k + (n - k)), (volume : Measure Phase) (s' i)) =
      ∏ i : Fin n, (volume : Measure Phase) (s i) := by
    refine Fintype.prod_equiv (finCongr hkj) _ _ fun i => ?_
    simp only [s']
    have heq : Fin.cast hkj i = finCongr hkj i := by ext; simp
    rw [heq]
  rw [← hprodR, hprod]
  congr 1
/-- The first `k` coordinates of `trkH3_appendN` are the left input. -/
lemma trkH3_appendN_castLE {k n : ℕ} (hk : k ≤ n)
    (z : Fin k → Phase) (y : Fin (n - k) → Phase) (i : Fin k) :
    trkH3_appendN hk (z, y) (Fin.castLE hk i) = z i := by
  simp only [trkH3_appendN, Fin.val_castLE, i.isLt, dif_pos]

/-- The remaining `n - k` coordinates of `trkH3_appendN` are the right input. -/
lemma trkH3_appendN_natAdd {k n : ℕ} (hk : k ≤ n)
    (z : Fin k → Phase) (y : Fin (n - k) → Phase) (i : Fin (n - k)) :
    trkH3_appendN hk (z, y) (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i)) = y i := by
  have hnot : ¬ k + i.val < k := by omega
  simp only [trkH3_appendN, Fin.val_cast, Fin.val_natAdd, hnot, dif_neg, not_false_eq_true,
    Nat.add_sub_cancel_left]

/-- Fubini splitting of a measurable `lintegral` on `Fin n → Phase`. -/
lemma trkH3_lintegral_appendN {k n : ℕ} (hk : k ≤ n)
    (f : (Fin n → Phase) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X : Fin n → Phase, f X ∂(volume : Measure (Fin n → Phase))) =
      ∫⁻ z : Fin k → Phase,
        ∫⁻ y : Fin (n - k) → Phase,
          f (trkH3_appendN hk (z, y))
          ∂(volume : Measure (Fin (n - k) → Phase))
        ∂(volume : Measure (Fin k → Phase)) := by
  haveI hPhaseSF : SigmaFinite (volume : Measure Phase) := inferInstance
  haveI hjSF : SigmaFinite (volume : Measure (Fin (n - k) → Phase)) := by
    rw [volume_pi]; infer_instance
  let μk : Measure (Fin k → Phase) := volume
  let μj : Measure (Fin (n - k) → Phase) := volume
  let μn : Measure (Fin n → Phase) := volume
  have hmp : MeasurePreserving (trkH3_appendN hk) (μk.prod μj) μn :=
    trkH3_measurePreserving_appendN hk
  have h1 : (∫⁻ X : Fin n → Phase, f X ∂μn) =
      ∫⁻ p : (Fin k → Phase) × (Fin (n - k) → Phase),
        f (trkH3_appendN hk p) ∂(μk.prod μj) :=
    (hmp.lintegral_comp' hf.aemeasurable).symm
  rw [h1]
  exact lintegral_prod _ (hf.comp (trkH3_appendN_measurable hk)).aemeasurable

/-- A coordinate product over `Fin n` splits along `trkH3_appendN`. -/
lemma trkH3_prod_appendN {k n : ℕ} (hk : k ≤ n) (h : Phase → ℝ≥0∞)
    (z : Fin k → Phase) (y : Fin (n - k) → Phase) :
    (∏ i : Fin n, h (trkH3_appendN hk (z, y) i)) =
      (∏ i : Fin k, h (z i)) * (∏ i : Fin (n - k), h (y i)) := by
  let hkj : k + (n - k) = n := Nat.add_sub_of_le hk
  let e : Fin (k + (n - k)) ≃ Fin n := finCongr hkj
  have hprodR : (∏ i : Fin n, h (trkH3_appendN hk (z, y) i)) =
      ∏ i : Fin (k + (n - k)), h (trkH3_appendN hk (z, y) (Fin.cast hkj i)) := by
    symm
    refine Fintype.prod_equiv e
      (fun i : Fin (k + (n - k)) => h (trkH3_appendN hk (z, y) (Fin.cast hkj i)))
      (fun i : Fin n => h (trkH3_appendN hk (z, y) i)) ?_
    intro i
    have heq : Fin.cast hkj i = e i := by ext; simp [e]
    rw [heq]
  rw [hprodR]
  rw [Fin.prod_univ_add (fun i : Fin (k + (n - k)) =>
    h (trkH3_appendN hk (z, y) (Fin.cast hkj i)))]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hcast : Fin.cast hkj (Fin.castAdd (n - k) i) = Fin.castLE hk i := by
      ext; simp [Fin.castLE]
    rw [hcast]
    exact congrArg h (trkH3_appendN_castLE hk z y i)
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg h (trkH3_appendN_natAdd hk z y i)

/-- Coordinate product with index-dependent factors splits along `trkH3_appendN`. -/
lemma trkH3_prod_appendN_ite {k n : ℕ} (hk : k ≤ n) (E : Phase → ℝ≥0∞)
    (z : Fin k → Phase) (y : Fin (n - k) → Phase) :
    (∏ i : Fin n, if k ≤ (i : ℕ) then E (trkH3_appendN hk (z, y) i) else 1) =
      ∏ i : Fin (n - k), E (y i) := by
  let hkj : k + (n - k) = n := Nat.add_sub_of_le hk
  let e : Fin (k + (n - k)) ≃ Fin n := finCongr hkj
  have hprodR : (∏ i : Fin n,
        if k ≤ (i : ℕ) then E (trkH3_appendN hk (z, y) i) else 1) =
      ∏ i : Fin (k + (n - k)),
        if k ≤ (i : ℕ) then E (trkH3_appendN hk (z, y) (Fin.cast hkj i)) else 1 := by
    symm
    refine Fintype.prod_equiv e
      (fun i : Fin (k + (n - k)) =>
        if k ≤ (i : ℕ) then E (trkH3_appendN hk (z, y) (Fin.cast hkj i)) else 1)
      (fun i : Fin n =>
        if k ≤ (i : ℕ) then E (trkH3_appendN hk (z, y) i) else 1) ?_
    intro i
    have heq : Fin.cast hkj i = e i := by ext; simp [e]
    have hval : (i : ℕ) = (e i : ℕ) := by simp [e]
    rw [heq, hval]
  rw [hprodR]
  rw [Fin.prod_univ_add (fun i : Fin (k + (n - k)) =>
    if k ≤ (i : ℕ) then E (trkH3_appendN hk (z, y) (Fin.cast hkj i)) else 1)]
  have hleft : (∏ i : Fin k,
      (if k ≤ ((Fin.castAdd (n - k) i : Fin (k + (n - k))) : ℕ) then
        E (trkH3_appendN hk (z, y) (Fin.cast hkj (Fin.castAdd (n - k) i))) else 1)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hnot : ¬ k ≤ ((Fin.castAdd (n - k) i : Fin (k + (n - k))) : ℕ) := by
      simp
    simp [hnot]
  rw [hleft, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hge : k ≤ ((Fin.natAdd k i : Fin (k + (n - k))) : ℕ) := by simp
  simp only [hge, if_true]
  exact congrArg E (trkH3_appendN_natAdd hk z y i)

end VPFPChaos.Tracking.H3
