module

public import VPFPChaos.Tracking.H2.WeightedTest

/-!
# H2 generator algebra: `genK` on the pulled-back test

The pulled-back test `ψ(Z_{1:k})` is unaffected by the exterior coordinates, so its
`n`-particle generator is the `k`-particle generator of `ψ` with the restricted drift.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The `n`-particle generator of the pulled-back test is the `k`-particle generator. -/
lemma trkH2_genK_psiPre {n k : ℕ} (hk : k ≤ n) (ν : ℝ)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin n → Phase) (β : Fin n → Pos) :
    genK ν (trkH2_psiPre hk ψ) z β =
      genK ν ψ (trkH2_sub hk z) (fun i : Fin k => β (Fin.castLE hk i)) := by
  let termN : Fin n → ℝ := fun i =>
    inner ℝ (z i).2
        (gradient (fun x : Pos => trkH2_psiPre hk ψ (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (β i)
        (gradient (fun v : Pos => trkH2_psiPre hk ψ (Function.update z i ((z i).1, v))) (z i).2)
      + ν * Laplacian.laplacian
        (fun v : Pos => trkH2_psiPre hk ψ (Function.update z i ((z i).1, v))) (z i).2
  let termK : Fin k → ℝ := fun l =>
    inner ℝ ((trkH2_sub hk z) l).2
        (gradient (fun x : Pos => ψ (Function.update (trkH2_sub hk z) l
          (x, ((trkH2_sub hk z) l).2))) ((trkH2_sub hk z) l).1)
      + inner ℝ (β (Fin.castLE hk l))
        (gradient (fun v : Pos => ψ (Function.update (trkH2_sub hk z) l
          (((trkH2_sub hk z) l).1, v))) ((trkH2_sub hk z) l).2)
      + ν * Laplacian.laplacian
        (fun v : Pos => ψ (Function.update (trkH2_sub hk z) l
          (((trkH2_sub hk z) l).1, v))) ((trkH2_sub hk z) l).2
  -- A slice update in a retained coordinate is a `ψ` update with the same value.
  have hupdate_cast : ∀ (i : Fin n) (hi : i.val < k) (w : Phase),
      trkH2_psiPre hk ψ (Function.update z i w) =
        ψ (Function.update (trkH2_sub hk z) ⟨i.val, hi⟩ w) := by
    intro i hi w
    have hcast : Fin.castLE hk (⟨i.val, hi⟩ : Fin k) = i := by
      apply Fin.ext
      simp [Fin.val_castLE]
    unfold trkH2_psiPre trkH2_sub
    congr 1
    funext l
    have hupd := Function.update_apply_of_injective (g := z) (f := Fin.castLE hk)
      (Fin.castLE_injective hk) (⟨i.val, hi⟩ : Fin k) w l
    rw [hcast] at hupd
    exact hupd
  -- Slices in a retained coordinate are the corresponding `ψ` slices.
  have hsliceX : ∀ (i : Fin n) (hi : i.val < k),
      (fun x : Pos => trkH2_psiPre hk ψ (Function.update z i (x, (z i).2))) =
        fun x : Pos => ψ (Function.update (trkH2_sub hk z) ⟨i.val, hi⟩
          (x, ((trkH2_sub hk z) ⟨i.val, hi⟩).2)) := by
    intro i hi
    have hcast : Fin.castLE hk (⟨i.val, hi⟩ : Fin k) = i := by
      apply Fin.ext
      simp [Fin.val_castLE]
    have hsub : trkH2_sub hk z ⟨i.val, hi⟩ = z i := by
      unfold trkH2_sub
      rw [hcast]
    funext x
    rw [hupdate_cast i hi (x, (z i).2)]
    simp only [hsub]
  have hsliceV : ∀ (i : Fin n) (hi : i.val < k),
      (fun v : Pos => trkH2_psiPre hk ψ (Function.update z i ((z i).1, v))) =
        fun v : Pos => ψ (Function.update (trkH2_sub hk z) ⟨i.val, hi⟩
          (((trkH2_sub hk z) ⟨i.val, hi⟩).1, v)) := by
    intro i hi
    have hcast : Fin.castLE hk (⟨i.val, hi⟩ : Fin k) = i := by
      apply Fin.ext
      simp [Fin.val_castLE]
    have hsub : trkH2_sub hk z ⟨i.val, hi⟩ = z i := by
      unfold trkH2_sub
      rw [hcast]
    funext v
    rw [hupdate_cast i hi ((z i).1, v)]
    simp only [hsub]
  -- In an exterior coordinate the pulled-back test is constant.
  have hconstX : ∀ (i : Fin n), ¬ i.val < k →
      (fun x : Pos => trkH2_psiPre hk ψ (Function.update z i (x, (z i).2))) =
        fun _ : Pos => trkH2_psiPre hk ψ z := by
    intro i hi
    funext x
    unfold trkH2_psiPre trkH2_sub
    congr 1
    funext l
    have hne : Fin.castLE hk l ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.val_castLE] at hv
      omega
    rw [Function.update_of_ne hne]
  have hconstV : ∀ (i : Fin n), ¬ i.val < k →
      (fun v : Pos => trkH2_psiPre hk ψ (Function.update z i ((z i).1, v))) =
        fun _ : Pos => trkH2_psiPre hk ψ z := by
    intro i hi
    funext v
    unfold trkH2_psiPre trkH2_sub
    congr 1
    funext l
    have hne : Fin.castLE hk l ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.val_castLE] at hv
      omega
    rw [Function.update_of_ne hne]
  have htermK : ∀ (i : Fin n) (hi : i.val < k), termN i = termK ⟨i.val, hi⟩ := by
    intro i hi
    have hcast : Fin.castLE hk ⟨i.val, hi⟩ = i := by
      apply Fin.ext; simp [Fin.val_castLE]
    have hsub : (trkH2_sub hk z) ⟨i.val, hi⟩ = z i := by
      unfold trkH2_sub
      rw [hcast]
    dsimp only [termN, termK]
    simp only [hsub, hcast, hsliceX i hi, hsliceV i hi]
  have hterm_zero : ∀ (i : Fin n) (hi : ¬ i.val < k), termN i = 0 := by
    intro i hi
    have hx : gradient (fun x : Pos => trkH2_psiPre hk ψ
        (Function.update z i (x, (z i).2))) (z i).1 = 0 := by
      rw [show (fun x : Pos => trkH2_psiPre hk ψ (Function.update z i (x, (z i).2))) =
          fun _ : Pos => trkH2_psiPre hk ψ z by
        funext x
        exact congrFun (hconstX i hi) x]
      unfold gradient
      simp
    have hv : gradient (fun v : Pos => trkH2_psiPre hk ψ
        (Function.update z i ((z i).1, v))) (z i).2 = 0 := by
      rw [hconstV i hi]
      unfold gradient
      simp
    have hl : Laplacian.laplacian (fun v : Pos => trkH2_psiPre hk ψ
        (Function.update z i ((z i).1, v))) (z i).2 = 0 := by
      rw [hconstV i hi]
      have h0 : Laplacian.laplacian (fun _ : Pos => trkH2_psiPre hk ψ z) = (0 : Pos → ℝ) :=
        InnerProductSpace.laplacian_const
      exact congrFun h0 (z i).2
    dsimp only [termN]
    rw [hx, hv, hl]
    simp
  unfold genK
  change (∑ i : Fin n, termN i) = ∑ l : Fin k, termK l
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n => i.val < k) termN
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), termN i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    exact hterm_zero i (Finset.mem_filter.mp hi).2
  have hfilter : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), termN i) =
      ∑ l : Fin k, termK l := by
    have hmap : (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) =
        Finset.univ.filter (fun i : Fin n => i.val < k) := by
      ext i
      constructor
      · intro hi
        rcases Finset.mem_map.mp hi with ⟨l, _hl, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using l.isLt⟩
      · intro hi
        rw [Finset.mem_filter] at hi
        rcases hi with ⟨_h, hlt⟩
        refine Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp [Fin.castLEEmb_apply]
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlt : (Fin.castLEEmb hk l).val < k := by
      simp [Fin.castLEEmb_apply, l.isLt]
    -- `termN (castLEEmb l) = termK l`
    have h := htermK (Fin.castLEEmb hk l) hlt
    have hidx : (⟨(Fin.castLEEmb hk l).val, hlt⟩ : Fin k) = l := by
      apply Fin.ext
      simp [Fin.castLEEmb_apply]
    simpa [hidx] using h
  rw [← hsplit, hfilter, hzero, add_zero]

end VPFPChaos.Tracking.H2
