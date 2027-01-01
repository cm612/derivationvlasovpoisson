module

public import VPFPChaos.Tracking.H2.GeneratorBase

/-!
# H2 force split on retained labels

For a retained label `i < k`, the full force is the retained drift
`E_i + N⁻¹ ∑_{j≤k, j≠i} A_ij` plus the projected flux coefficient
`c_i + N⁻¹ ∑_{j>k} A_ij`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- Splitting the force at a retained label into drift and flux coefficients. -/
lemma trkH2_forceN_retained {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (E : ℝ → Pos → Pos) (N : ℕ) {n k : ℕ} (hk : k ≤ n) (s : ℝ) (z : Config n)
    (l : Fin k) :
    trkH2_forceN N z (Fin.castLE hk l) =
      trkH2_drift φ a N E k s (trkH2_sub hk z) l
        + (trkH2_c φ a N E (fun _ => z) s (Fin.castLE hk l)
          + (N : ℝ)⁻¹ • ∑ j : Fin n,
              if k ≤ (j : ℕ) then
                trkH2_A φ a ((z (Fin.castLE hk l)).1 - (z j).1)
              else 0) := by
  have hdecomp := trkH2_forceN_decomp hφ ha E N s z (Fin.castLE hk l)
  have hc : trkH2_c φ a N E (fun _ => z) s (Fin.castLE hk l) =
      trkH2_D φ a N E (fun _ => z) s (z (Fin.castLE hk l)).1 := rfl
  -- Split the erased sum into retained and exterior labels.
  let i : Fin n := Fin.castLE hk l
  have hi_lt : i.val < k := by
    simp [i, Fin.val_castLE, l.isLt]
  have hsplit : (∑ j ∈ Finset.univ.erase i,
        trkH2_A φ a ((z i).1 - (z j).1)) =
      (∑ j ∈ Finset.univ.erase i, if j.val < k then
          trkH2_A φ a ((z i).1 - (z j).1) else 0)
        + (∑ j ∈ Finset.univ.erase i, if ¬ j.val < k then
          trkH2_A φ a ((z i).1 - (z j).1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k <;> simp [hj]
  have hret : (∑ j ∈ Finset.univ.erase i, if j.val < k then
        trkH2_A φ a ((z i).1 - (z j).1) else 0) =
      ∑ l' ∈ Finset.univ.erase l,
        trkH2_A φ a ((z i).1 - (z (Fin.castLE hk l')).1) := by
    let f : Fin n → Pos := fun j =>
      if j.val < k then trkH2_A φ a ((z i).1 - (z j).1) else 0
    have hfilt : (Finset.univ.erase i).filter (fun j : Fin n => j.val < k) =
        (Finset.univ.erase l).map (Fin.castLEEmb hk) := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter] at hj
        rcases hj with ⟨hje, hjlt⟩
        rw [Finset.mem_map]
        refine ⟨⟨j.val, hjlt⟩, ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          apply (Finset.mem_erase.mp hje).1
          apply Fin.ext
          have hv : j.val = l.val := congrArg Fin.val h
          have hi : i.val = l.val := by
            simp [i, Fin.val_castLE]
          exact hv.trans hi.symm
        · apply Fin.ext
          simp [Fin.castLEEmb_apply]
      · intro hj
        rw [Finset.mem_map] at hj
        rcases hj with ⟨l', hl'e, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_erase] at hl'e ⊢
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          apply hl'e.1
          apply Fin.ext
          have hv : l'.val = l.val := by
            have hval := congrArg Fin.val h
            simpa [i, Fin.castLEEmb_apply, Fin.val_castLE] using hval
          exact hv
        · simp [Fin.castLEEmb_apply, l'.isLt]
    have hstep : (∑ j ∈ Finset.univ.erase i, if j.val < k then
          trkH2_A φ a ((z i).1 - (z j).1) else 0) =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin n => j.val < k), f j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      by_cases hj : j.val < k <;> simp [hj]
    rw [hstep, hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun l' _ => ?_
    dsimp only [f]
    simp [Fin.castLEEmb_apply, l'.isLt]
  have hge : (∑ j ∈ Finset.univ.erase i, if ¬ j.val < k then
        trkH2_A φ a ((z i).1 - (z j).1) else 0) =
      ∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH2_A φ a ((z i).1 - (z j).1) else 0 := by
    have hfilt : (Finset.univ.erase i).filter (fun j : Fin n => ¬ j.val < k) =
        Finset.univ.filter (fun j : Fin n => k ≤ (j : ℕ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hk'⟩, hlt⟩
        exact not_lt.mp hlt
      · intro hk'
        refine ⟨⟨?_, trivial⟩, not_lt.mpr hk'⟩
        intro hji
        have hv : j.val = i.val := congrArg Fin.val hji
        omega
    have hstep : (∑ j ∈ Finset.univ.erase i, if ¬ j.val < k then
          trkH2_A φ a ((z i).1 - (z j).1) else 0) =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin n => ¬ j.val < k),
          trkH2_A φ a ((z i).1 - (z j).1) := by
      rw [Finset.sum_filter]
    rw [hstep, hfilt, Finset.sum_filter]
  unfold trkH2_drift
  rw [hdecomp, hc]
  have hdrift_sub : (∑ j' ∈ Finset.univ.erase l,
      trkH2_A φ a ((trkH2_sub hk z l).1 - (trkH2_sub hk z j').1)) =
      ∑ l' ∈ Finset.univ.erase l,
        trkH2_A φ a ((z i).1 - (z (Fin.castLE hk l')).1) := by
    rfl
  rw [hdrift_sub, hsplit, hret, hge]
  simp only [smul_add, trkH2_sub]
  abel

end VPFPChaos.Tracking.H2
