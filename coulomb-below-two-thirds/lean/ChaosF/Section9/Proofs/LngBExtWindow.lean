module

public import ChaosF.Section9.Proofs.LngBExtShell
public import ChaosF.Section9.Proofs.LngBExtShellScale
public import ChaosF.Section9.Proofs.LngAClosed
public import ChaosF.Section9.Proofs.OmiMixedInt

/-! # Part F, Section 9: integrated exterior annulus bound (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eb)
open S9 Set MeasureTheory

theorem lngB_ext_window (P : Pm) (hp : 0 < P.C) (hr : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N),
        Ready P D T pad Cf cf f → Cutoff D.ζ →
        ∀ (H : Entries N) (n : ℕ) (t : ℝ), Current D H n t →
          ((before D H n).card : ℝ) ≤ D.k →
          (∀ u ∈ Icc 0 t, ∀ j ∉ before D H n,
            ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j) →
          ∀ i, ∀ s ∈ Icc 0 t,
            (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter
              (fun j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤ s := by
  classical
  obtain ⟨N₀, hN₀⟩ := lngB_ext_shell_scale P hp hr
  refine ⟨N₀, ?_⟩
  intro N hN' hN T pad Cf cf f D hR hζ H n t ht hk hd i s hs
  let U := before D H n
  let S : Finset (Fin N) := Finset.univ \ U
  have hO : D.O ⊆ U := fun j hj => Finset.mem_union_left _ hj
  have hS (j : Fin N) (hj : j ∈ S) : j ∉ U := (Finset.mem_sdiff.1 hj).2
  have hcard : Finset.univ \ S = U := by
    ext j
    simp [S]
  have hT : 0 ≤ sc xT N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have htmax : t ≤ 3 * sc xT N := by
    linarith [ht.2.2.1, hR.physical.range.2]
  let A := fun u j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N
  let w := fun u => ∑ j ∈ Finset.univ.filter (A u), D.F u i j
  have hw : IntervalIntegrable w volume 0 s := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (IntegrableOn.mono_set ?_ (Icc_subset_Icc_right (hs.2.trans ht.2.2.1)))
    refine omi_filter_cont (fun u j => D.F u i j) A (lngA_phys_F D hR.physical hN i) ?_
    intro j
    have hmeas := (lngA_closed_r D hR.physical i j (sc eb N)).measurableSet.diff
      (lngA_closed_r D hR.physical i j (sc xb N)).measurableSet
    convert hmeas using 1
    ext u
    simp only [A, mem_inter_iff, mem_ofPred_eq, mem_sdiff, not_and, not_le]
    tauto
  have hpoint (u : ℝ) (hu : u ∈ Icc 0 s) : w u ≤ 1 := by
    have hut : u ∈ Icc 0 t := Icc_subset_Icc_right hs.2 hu
    have hub : u ∈ Icc 0 (3 * sc xT N) := Icc_subset_Icc_right htmax hut
    have h := lngB_ext_shell hN D P hp hR.launch hζ hub S
      (fun j hj hjo => hS j hj (hO hjo)) (fun j hj => hd u hut j (hS j hj)) i
    rw [hcard] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) ?_).trans (hN₀ N hN' hN))
    · exact hk.trans hR.k_up
    · unfold charge sc
      positivity
  change (∫ u in (0 : ℝ)..s, w u) ≤ s
  calc
    _ ≤ ∫ _u in (0 : ℝ)..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs.1 hw intervalIntegrable_const hpoint
    _ = s := by simp

#print axioms lngB_ext_window

end ChaosF.Proofs
