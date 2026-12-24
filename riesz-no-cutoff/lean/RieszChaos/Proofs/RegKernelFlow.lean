module

public import RieszChaos.Proofs.RegKernelScore
public import RieszChaos.Proofs.RegKernel2
public import RieszChaos.Proofs.VlasovFrame
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Regularity and uniform Lipschitz bounds of the Vlasov frame (JOB 2)

For a Vlasov frame `Φ` of a base profile:

* `rk_slice_fderiv_gen_continuousOn`: the phase derivative of a jointly `C¹` family with values
  in a normed space is jointly continuous (vector-valued version of `rk_slice_fderiv_continuousOn`).
* `rk_flow_dist_le`: `z ↦ Φ t 0 z` is uniformly Lipschitz on `[0,T+1]` (Gronwall).
* `rk_flow_fderiv_bound`: the phase derivative of `Φ t 0` is uniformly bounded.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- Vector-valued phase derivative of a jointly `C¹` family, as a restriction of the joint
derivative. -/
theorem rk_slice_fderiv_gen_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × Phase → G} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hF : ContDiffOn ℝ 1 F (S ×ˢ (univ : Set Phase))) {t : ℝ} (ht : t ∈ S) (z : Phase) :
    fderiv ℝ (fun z' : Phase => F (t, z')) z =
      (fderivWithin ℝ F (S ×ˢ (univ : Set Phase)) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  have hP : UniqueDiffOn ℝ (S ×ˢ (univ : Set Phase)) := hS.prod uniqueDiffOn_univ
  have hmem : (t, z) ∈ S ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  have hD : HasFDerivWithinAt F (fderivWithin ℝ F (S ×ˢ (univ : Set Phase)) (t, z))
      (S ×ˢ (univ : Set Phase)) (t, z) :=
    ((hF.differentiableOn (by norm_num)) (t, z) hmem).hasFDerivWithinAt
  have hslice : HasFDerivAt (fun z' : Phase => ((t, z') : ℝ × Phase))
      (ContinuousLinearMap.inr ℝ ℝ Phase) z := by
    have h0 : HasFDerivAt (fun _ : Phase => t) (0 : Phase →L[ℝ] ℝ) z :=
      hasFDerivAt_const t z
    exact h0.prodMk (hasFDerivAt_id z)
  have hmaps : MapsTo (fun z' : Phase => ((t, z') : ℝ × Phase)) univ
      (S ×ˢ (univ : Set Phase)) := fun z' _ => ⟨ht, mem_univ _⟩
  have hcomp := hD.comp z (hslice.hasFDerivWithinAt (s := univ)) hmaps
  exact (hcomp.hasFDerivAt (univ_mem)).fderiv

/-- Vector-valued joint continuity of the phase derivative of a jointly `C¹` family. -/
theorem rk_slice_fderiv_gen_continuousOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × Phase → G} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hF : ContDiffOn ℝ 1 F (S ×ˢ (univ : Set Phase))) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun z' : Phase => F (p.1, z')) p.2)
      (S ×ˢ (univ : Set Phase)) := by
  have hP : UniqueDiffOn ℝ (S ×ˢ (univ : Set Phase)) := hS.prod uniqueDiffOn_univ
  have hc := hF.continuousOn_fderivWithin hP le_rfl
  have hc' : ContinuousOn (fun p : ℝ × Phase =>
      (fderivWithin ℝ F (S ×ˢ (univ : Set Phase)) p).comp (ContinuousLinearMap.inr ℝ ℝ Phase))
      (S ×ˢ (univ : Set Phase)) :=
    hc.clm_comp continuousOn_const
  refine hc'.congr ?_
  intro p hp
  exact rk_slice_fderiv_gen_eq hS hF hp.1 p.2

/-- Norm comparison between the sup-type norm of `Phase` and `phaseNorm`. -/
theorem rk_norm_le_phaseNorm (w : Phase) : ‖w‖ ≤ phaseNorm w ∧ phaseNorm w ≤ 2 * ‖w‖ := by
  have hn : ‖w‖ = max ‖w.1‖ ‖w.2‖ := Prod.norm_def w
  have ha : 0 ≤ ‖w.1‖ := norm_nonneg _
  have hb : 0 ≤ ‖w.2‖ := norm_nonneg _
  have hsq : phaseNormSq w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := rfl
  have hpn : phaseNorm w = Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    unfold phaseNorm; rw [hsq]
  rw [hn, hpn]
  constructor
  · have hm : max ‖w.1‖ ‖w.2‖ = Real.sqrt ((max ‖w.1‖ ‖w.2‖) ^ 2) :=
      (Real.sqrt_sq (le_max_of_le_left ha)).symm
    rw [hm]
    apply Real.sqrt_le_sqrt
    rcases le_total ‖w.1‖ ‖w.2‖ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  · have hm : 0 ≤ max ‖w.1‖ ‖w.2‖ := le_max_of_le_left ha
    calc Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
        ≤ Real.sqrt ((2 * max ‖w.1‖ ‖w.2‖) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rcases le_total ‖w.1‖ ‖w.2‖ with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
      _ = 2 * max ‖w.1‖ ‖w.2‖ := Real.sqrt_sq (by linarith)

/-- Lipschitz bound for the Vlasov vector field `(v, E_t(x))` in the phase variable. -/
theorem rk_vlasovField_lipschitz {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hfield : ∀ z z' : Phase,
      ‖rieszField α f t (position z) - rieszField α f t (position z')‖ ≤ L * phaseDist z z')
    (z z' : Phase) :
    ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ := by
  have hC : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hfst : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by
    have := norm_snd_le (z - z')
    simpa using this
  have hE : ‖rieszField α f t (position z) - rieszField α f t (position z')‖ ≤
      max 1 (2 * L) * ‖z - z'‖ := by
    refine (hfield z z').trans ?_
    have hpd := (rk_norm_le_phaseNorm (z - z')).2
    have hpd' : phaseDist z z' ≤ 2 * ‖z - z'‖ := hpd
    calc L * phaseDist z z' ≤ L * (2 * ‖z - z'‖) := mul_le_mul_of_nonneg_left hpd' hL0
      _ = (2 * L) * ‖z - z'‖ := by ring
      _ ≤ max 1 (2 * L) * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hsub : vlasovField α f t z - vlasovField α f t z' =
      (z.2 - z'.2, rieszField α f t (position z) - rieszField α f t (position z')) := by
    simp [vlasovField, velocity, position]
  rw [hsub, Prod.norm_def]
  apply max_le
  · calc ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := hfst
      _ = 1 * ‖z - z'‖ := (one_mul _).symm
      _ ≤ max 1 (2 * L) * ‖z - z'‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact hE


/-- Gronwall: the frame flow `z ↦ Φ t 0 z` is uniformly Lipschitz on `[0,T+1]`. -/
theorem rk_flow_dist_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' => rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (vlasovField α f t) univ := by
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
      HasDerivWithinAt (fun r => Φ r 0 w) (vlasovField α f r (Φ r 0 w)) (Ici r) r := by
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
    (v := fun r => vlasovField α f r) (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := T + 1)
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
    _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) := mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

/-- The frame flow `z ↦ Φ t 0 z` is `C¹` for each `t ∈ [0,T+1]`. -/
theorem rk_flow_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) := by
  have hw : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := hframe.characteristics.contDiffOn.comp hw (fun w _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h

/-- The phase derivative of the frame flow is uniformly bounded on `[0,T+1] × Phase`. -/
theorem rk_flow_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := rk_flow_dist_le hbase hframe
  refine ⟨M, hM0, fun t ht z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun w : Phase => Φ t 0 w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact hM t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ (M.toNNReal : ℝ) := h
    _ = M := Real.coe_toNNReal _ hM0

/-- Joint continuity of the phase derivative of the frame flow. -/
theorem rk_flow_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
  rk_slice_fderiv_gen_continuousOn (F := fun p : ℝ × Phase => Φ p.1 0 p.2)
    (uniqueDiffOn_Icc (by linarith [hbase.hT])) hframe.characteristics.contDiffOn

end RieszChaos.Proofs

end
