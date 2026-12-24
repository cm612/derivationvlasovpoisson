module

public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.Linearised

/-!
# Lipschitz and derivative bounds for the Vlasov frame under `PathLossProfile`

`Proofs/RegKernelFlow.lean` proves the corresponding bounds under the
all-order `BaseProfile`.  The finite-order `PathLossProfile` already
contains the uniform bounded-Lipschitz field hypothesis, so the same
Gronwall argument gives uniform Lipschitz and phase-derivative bounds for
both the forward characteristic `Φ t 0` and the backward characteristic
`Φ 0 t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable section

/-! ## Forward characteristic `Φ t 0` -/

lemma bp_flow_dist_le {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField 2 f t z - vlasovField 2 f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' => rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (vlasovField 2 f t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    exact hCo t ht x y
  have hcont : ∀ w : Phase, ContinuousOn (fun r => Φ r 0 w) (profileTimeInterval T) := by
    intro w
    have hc := hframe.characteristics.contDiffOn.continuousOn
    exact hc.comp (f := fun r : ℝ => (r, w))
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, mem_univ _⟩)
  have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r => Φ r 0 w) (vlasovField 2 f r (Φ r 0 w)) (Ici r) r := by
    intro w r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have h := hframe.characteristics.deriv r hrS 0 h0 w
    have hnhds : profileTimeInterval T ∈ 𝓝[Ici r] r := by
      apply Filter.mem_of_superset (Icc_mem_nhdsGE (show r < T + 1 from hr.2))
      exact Icc_subset_Icc_left hr.1
    exact h.mono_of_mem_nhdsWithin hnhds
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have ha : dist (Φ 0 0 z) (Φ 0 0 z') ≤ dist z z' := by
    rw [hframe.characteristics.identity 0 h0 z, hframe.characteristics.identity 0 h0 z']
  have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun r => vlasovField 2 f r) (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := T + 1)
    (f := fun r => Φ r 0 z) (g := fun r => Φ r 0 z') (δ := dist z z')
    (fun r hr => hvLip r ⟨hr.1, hr.2.le⟩) (hcont z) (hder z) (fun _ _ => mem_univ _)
    (hcont z') (hder z') (fun _ _ => mem_univ _) ha
  have hgt := hg t ⟨ht.1, ht.2⟩
  have hexp : Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) ≤
      Real.exp (max 1 (2 * L) * (T + 1)) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [ht.2, hC0]
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  calc dist (Φ t 0 z) (Φ t 0 z') ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) := hgt
    _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) :=
        mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

lemma bp_flow_fderiv_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_dist_le hbase hframe
  refine ⟨M, hM0, fun t ht z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun w : Phase => Φ t 0 w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact hM t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ (M.toNNReal : ℝ) := h
    _ = M := Real.coe_toNNReal _ hM0

lemma bp_flow_contDiff {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) :=
  rk_flow_contDiff hframe ht

/-! ## Backward characteristic `Φ 0 t` -/

lemma bp_flow_back_dist_le {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    rw [hframe.characteristics.identity 0 h0 z, hframe.characteristics.identity 0 h0 z']
    have h1 : (1 : ℝ) ≤ Real.exp (max 1 (2 * L) * (T + 1)) :=
      Real.one_le_exp (mul_nonneg hC0 (by linarith [hbase.hT]))
    calc dist z z' = 1 * dist z z' := (one_mul _).symm
      _ ≤ Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' :=
          mul_le_mul_of_nonneg_right h1 dist_nonneg
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have hmem : ∀ r ∈ Icc (0 : ℝ) t, t - r ∈ profileTimeInterval T := by
      intro r hr
      exact ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
    have hcont : ∀ w : Phase, ContinuousOn (fun r : ℝ => Φ (t - r) t w) (Icc 0 t) := by
      intro w
      have hc := hframe.characteristics.contDiffOn.continuousOn
      have hmap : ContinuousOn (fun r : ℝ => (t - r, Φ 0 t w)) (Icc 0 t) :=
        ((continuous_const.sub continuous_id).continuousOn).prodMk continuous_const.continuousOn
      have hcomp := hc.comp hmap (fun r hr => ⟨hmem r hr, mem_univ _⟩)
      refine hcomp.congr (fun r hr => ?_)
      exact (hframe.characteristics.composition (t - r) (hmem r hr) 0 h0 t ht w).symm
    have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun r => Φ (t - r) t w)
          (-(vlasovField 2 f (t - r) (Φ (t - r) t w))) (Ici r) r := by
      intro w r hr
      have hs : t - r ∈ profileTimeInterval T :=
        ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
      have hd : HasDerivWithinAt (fun σ : ℝ => Φ σ t w)
          (vlasovField 2 f (t - r) (Φ (t - r) t w)) (profileTimeInterval T) (t - r) :=
        hframe.characteristics.deriv (t - r) hs t ht w
      have hmemLE : profileTimeInterval T ∈ 𝓝[Iic (t - r)] (t - r) :=
        Icc_mem_nhdsLE_of_mem ⟨by linarith [hr.2], hs.2⟩
      have hd' : HasDerivWithinAt (fun σ : ℝ => Φ σ t w)
          (vlasovField 2 f (t - r) (Φ (t - r) t w)) (Iic (t - r)) (t - r) :=
        hd.mono_of_mem_nhdsWithin hmemLE
      have hsub : HasDerivWithinAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) (Ici r) r := by
        have h0 : HasDerivAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) r := by
          have h := (hasDerivAt_id r).const_sub t
          simpa using h
        exact h0.hasDerivWithinAt
      have hmaps : MapsTo (fun ρ : ℝ => t - ρ) (Ici r) (Iic (t - r)) := by
        intro ρ hρ
        simp only [Set.mem_Ici] at hρ
        simp only [Set.mem_Iic]
        linarith
      have hcomp := HasDerivWithinAt.scomp r hd' hsub hmaps
      simpa [Function.comp_def, neg_one_smul] using hcomp
    have hvLip : ∀ r ∈ Ico (0 : ℝ) t,
        LipschitzOnWith (max 1 (2 * L)).toNNReal
          (fun x : Phase => -(vlasovField 2 f (t - r) x)) univ := by
      intro r hr
      have hs : t - r ∈ profileTimeInterval T :=
        ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
      refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
      rw [hK, dist_eq_norm, dist_eq_norm]
      have h := rk_vlasovField_lipschitz (α := 2) hL0
        (fun a b => hL (t - r) hs a b) x y
      rw [show -(vlasovField 2 f (t - r) x) - -(vlasovField 2 f (t - r) y)
        = -(vlasovField 2 f (t - r) x - vlasovField 2 f (t - r) y) by abel, norm_neg]
      exact h
    have ha : dist (Φ (t - 0) t z) (Φ (t - 0) t z') ≤ dist z z' := by
      rw [sub_zero, hframe.characteristics.identity t ht z,
        hframe.characteristics.identity t ht z']
    have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
      (v := fun r x => -(vlasovField 2 f (t - r) x))
      (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := t)
      (f := fun r => Φ (t - r) t z) (g := fun r => Φ (t - r) t z') (δ := dist z z')
      hvLip (hcont z) (hder z) (fun _ _ => mem_univ _)
      (hcont z') (hder z') (fun _ _ => mem_univ _) ha
    have hres := hg t ⟨le_of_lt htpos, le_rfl⟩
    rw [sub_self, sub_zero] at hres
    have hexp : Real.exp ((max 1 (2 * L)).toNNReal * t) ≤
        Real.exp (max 1 (2 * L) * (T + 1)) := by
      apply Real.exp_le_exp.mpr
      rw [hK]
      nlinarith [ht.2, hC0, htpos]
    have hd0 : 0 ≤ dist z z' := dist_nonneg
    calc dist (Φ 0 t z) (Φ 0 t z')
        ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * t) := hres
      _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) :=
          mul_le_mul_of_nonneg_left hexp hd0
      _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

lemma bp_flow_back_fderiv_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_dist_le hbase hframe
  refine ⟨M, hM0, fun t ht z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun w : Phase => Φ 0 t w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact hM t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ (M.toNNReal : ℝ) := h
    _ = M := Real.coe_toNNReal _ hM0

lemma bp_flow_back_contDiff {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ 0 t w) := by
  have hw : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := hframe.characteristics.contDiffOn_backward.comp hw
    (fun w _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h

end

end RieszChaos.ProofsB
