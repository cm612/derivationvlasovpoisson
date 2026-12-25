module

public import ChaosF.Section3.Proofs.GtChain
public import ChaosF.Setting.Basic

/-! # Part F, Section 9: mass of an ordered tree with an unspecified earlier parent -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

def lngA_stree (R : Set (Phase × Phase)) (d : ℕ) : Set (Fin (d + 1) → Phase) :=
  {y | ∀ i : Fin d, ∃ j : Fin (d + 1), j.val < i.val + 1 ∧ (y j, y i.succ) ∈ R}

lemma lngA_stree_meas (R : Set (Phase × Phase)) (hR : MeasurableSet R) (d : ℕ) :
    MeasurableSet (lngA_stree R d) := by
  have he : lngA_stree R d =
      ⋂ i : Fin d, ⋃ j : Fin (d + 1), ⋃ (_ : j.val < i.val + 1),
        (fun y : Fin (d + 1) → Phase => (y j, y i.succ)) ⁻¹' R := by
    ext y
    simp only [lngA_stree, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, exists_prop]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    hR.preimage ((measurable_pi_apply j).prodMk (measurable_pi_apply i.succ))

lemma lngA_stree_mean (ν : Measure Phase) [IsProbabilityMeasure ν] (R : Set (Phase × Phase))
    (hR : MeasurableSet R) (b : ℝ≥0∞) (hb : ∀ z, ν {y | (z, y) ∈ R} ≤ b) (d : ℕ) :
    Measure.pi (fun _ : Fin (d + 1) => ν) (lngA_stree R d) ≤ (d.factorial : ℝ≥0∞) * b ^ d := by
  induction d with
  | zero =>
    have he : lngA_stree R 0 = Set.univ := by ext y; simp [lngA_stree]
    rw [he]
    simp
  | succ n ih =>
    let A := lngA_stree R n
    let B : Set (Phase × (Fin (n + 1) → Phase)) :=
      {p | p.2 ∈ A ∧ ∃ j : Fin (n + 1), (p.2 j, p.1) ∈ R}
    have hA : MeasurableSet A := lngA_stree_meas R hR n
    have hB : MeasurableSet B := by
      have hBeq : B = Prod.snd ⁻¹' A ∩ ⋃ j : Fin (n + 1),
          (fun p : Phase × (Fin (n + 1) → Phase) => (p.2 j, p.1)) ⁻¹' R := by
        ext p
        simp only [B, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion]
      rw [hBeq]
      exact (hA.preimage measurable_snd).inter (MeasurableSet.iUnion fun j =>
        hR.preimage (((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst))
    let iso := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Phase) (Fin.last (n + 1))
    have hiso (y : Fin (n + 2) → Phase) :
        iso y = (y (Fin.last (n + 1)), fun j => y j.castSucc) := by
      show (y _, fun j => y ((Fin.last (n + 1)).succAbove j)) = _
      rw [Fin.succAbove_last]
    have hkey : lngA_stree R (n + 1) = iso ⁻¹' B := by
      ext y
      rw [mem_preimage, hiso]
      simp only [lngA_stree, B, A, mem_ofPred_eq]
      constructor
      · intro hp
        constructor
        · intro i
          obtain ⟨j, hj, hjR⟩ := hp i.castSucc
          let k : Fin (n + 1) := ⟨j.val, by have := i.isLt; simp only [Fin.val_castSucc] at hj; omega⟩
          have hk : k.castSucc = j := Fin.ext rfl
          exact ⟨k, hj, by simpa only [hk, Fin.succ_castSucc] using hjR⟩
        · obtain ⟨j, hj, hjR⟩ := hp (Fin.last n)
          let k : Fin (n + 1) := ⟨j.val, by simpa only [Fin.val_last] using hj⟩
          have hk : k.castSucc = j := Fin.ext rfl
          exact ⟨k, by simpa only [hk, Fin.succ_last] using hjR⟩
      · rintro ⟨hp, hl⟩ i
        induction i using Fin.lastCases with
        | last =>
          obtain ⟨j, hj⟩ := hl
          exact ⟨j.castSucc, by simpa only [Fin.val_castSucc, Fin.val_last] using j.isLt,
            by simpa only [Fin.succ_last] using hj⟩
        | cast i =>
          obtain ⟨j, hj, hjR⟩ := hp i
          exact ⟨j.castSucc, hj, by simpa only [Fin.succ_castSucc] using hjR⟩
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => ν) (Fin.last (n + 1))
    let c : ℝ≥0∞ := (↑(n + 1) : ℝ≥0∞) * b
    have hint (w : Fin (n + 1) → Phase) :
        ν ((fun x => (x, w)) ⁻¹' B) ≤ A.indicator (fun _ => c) w := by
      by_cases hw : w ∈ A
      · rw [indicator_of_mem hw]
        calc
          _ ≤ ν (⋃ j : Fin (n + 1), {z | (w j, z) ∈ R}) := by
            apply measure_mono
            intro z hz
            obtain ⟨_, j, hj⟩ := hz
            exact mem_iUnion.mpr ⟨j, hj⟩
          _ ≤ ∑ j : Fin (n + 1), ν {z | (w j, z) ∈ R} := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _j : Fin (n + 1), b := Finset.sum_le_sum fun j _ => hb (w j)
          _ = c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · have he : (fun x => (x, w)) ⁻¹' B = ∅ := by
          ext x
          simp [B, hw]
        rw [he, measure_empty, indicator_of_notMem hw]
    rw [hkey, hsplit.measure_preimage_equiv B, Measure.prod_apply_symm hB]
    calc
      _ ≤ ∫⁻ w, A.indicator (fun _ => c) w ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        lintegral_mono hint
      _ = c * Measure.pi (fun _ : Fin (n + 1) => ν) A := lintegral_indicator_const hA _
      _ ≤ c * ((n.factorial : ℝ≥0∞) * b ^ n) := by gcongr
      _ = _ := by
        dsimp only [c]
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ac_rfl

end ChaosF.Proofs
