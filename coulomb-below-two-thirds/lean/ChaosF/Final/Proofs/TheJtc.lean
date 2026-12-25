module

public import ChaosF.Final.Proofs.TheJtb

/-! # Job U4d, lemma L3: the integrand as a jet

`tjt_F_jet`: the map `(s,t) ↦ (w ↦ ⟨G(s, (φ_{s,t} w).1), D_w(φ_{s,t}).1 ·⟩)` is a `JetH` jet over `TI × TI`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- L3: the integrand `⟨G(s, X_{s,t} w), D_w X_{s,t}(w) ·⟩` as a jet over the time index `TI × TI`. -/
theorem tjt_F_jet {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {G : ℝ × Pos → Pos} (hG : ContDiff ℝ 3 G)
    (hGb : ∃ B : ℝ, ∀ j ≤ 3, ∀ p : ℝ × Pos, ‖iteratedFDeriv ℝ j G p‖ ≤ B) :
    JetH unitW 0 3 (Phase →L[ℝ] ℝ) (fun q : TI × TI => fun w : Phase =>
      (innerSL ℝ (G ((q.1 : ℝ), (φ q.1 q.2 w).1))).comp (fderiv ℝ (fun u : Phase => (φ q.1 q.2 u).1) w)) := by
  obtain ⟨B, hB⟩ := hGb
  have hE0 : JetH unitW (0 : ℝ) 4 Pos (fun t : TI => E f t) :=
    jet_mono_exponent (le_refl 0) (by norm_num) 4 (the_ladder hS 4 (by norm_num)).2
  have hJ4 : JetH unitW (0 : ℝ) 4 Phase (fun q : TI × TI => fun w : Phase => φ q.1 q.2 w) :=
    the_vlasov_flow_jet hS (β := 0) (le_refl 0) (by norm_num) (by norm_num) hE0
  have hJ4' := hJ4
  rw [JetH] at hJ4'
  obtain ⟨hcon, -, -, hD3⟩ := hJ4'
  obtain ⟨hcd4, ⟨K1, hK1⟩, -, -⟩ := jet_to_contDiff 4 hJ4
  have hdb : ∀ (q : TI × TI) (x : Phase), ‖fderiv ℝ (fun u : Phase => φ q.1 q.2 u) x‖ ≤ max K1 0 := by
    intro q x
    rw [← norm_iteratedFDeriv_one]
    have h := hK1 q x 1 le_rfl (by norm_num)
    simp only [unitW, mul_one] at h
    exact h.trans (le_max_left _ _)
  have hH := tjt_comp hS hG ⟨B, hB⟩
  let L : (Phase →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Pos) :=
    (ContinuousLinearMap.compL ℝ Phase Phase Pos) (ContinuousLinearMap.fst ℝ Pos Pos)
  have hD : JetH unitW (0 : ℝ) 3 (Phase →L[ℝ] Pos) (fun q : TI × TI => fun w : Phase =>
      fderiv ℝ (fun u : Phase => (φ q.1 q.2 u).1) w) := by
    have h := jet_postcomp 3 L hD3
    have he : (fun (q : TI × TI) (w : Phase) => L (fderiv ℝ (fun u : Phase => φ q.1 q.2 u) w)) =
        (fun q w => fderiv ℝ (fun u : Phase => (φ q.1 q.2 u).1) w) := by
      funext q w
      have hd : DifferentiableAt ℝ (fun u : Phase => φ q.1 q.2 u) w :=
        (hcd4 q).differentiable (by norm_num) w
      rw [((hd.hasFDerivAt).fst).fderiv]
      simp [L, ContinuousLinearMap.compL_apply]
    rw [he] at h
    exact h
  have hDb : ∃ K : ℝ, ∀ (q : TI × TI) (w : Phase), ‖fderiv ℝ (fun u : Phase => (φ q.1 q.2 u).1) w‖ ≤ K * unitW w := by
    refine ⟨max K1 0, fun q w => ?_⟩
    have hd : DifferentiableAt ℝ (fun u : Phase => φ q.1 q.2 u) w :=
      (hcd4 q).differentiable (by norm_num) w
    rw [((hd.hasFDerivAt).fst).fderiv]
    simp only [unitW, mul_one]
    calc ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (fun u : Phase => φ q.1 q.2 u) w)‖
        ≤ ‖ContinuousLinearMap.fst ℝ Pos Pos‖ * ‖fderiv ℝ (fun u : Phase => φ q.1 q.2 u) w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * max K1 0 := by
          apply mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ Pos Pos) (hdb q w) (norm_nonneg _) zero_le_one
      _ = max K1 0 := one_mul _
  have hu0 : ∃ K : ℝ, ∀ (q : TI × TI) (w : Phase), ‖G ((q.1 : ℝ), (φ q.1 q.2 w).1)‖ ≤ K * unitW w := by
    refine ⟨B, fun q w => ?_⟩
    have := hB 0 (Nat.zero_le _) ((q.1 : ℝ), (φ q.1 q.2 w).1)
    rw [norm_iteratedFDeriv_zero] at this
    simpa [unitW] using this
  let Bl : Pos →L[ℝ] ((Phase →L[ℝ] Pos) →L[ℝ] (Phase →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ Phase Pos ℝ).comp (innerSL ℝ)
  have hP := jet_prod (jet_unit_slow Phase) (jet_unit_slow Phase) (le_refl (0 : ℝ)) zero_le_one 3 Bl hu0 hDb
    hH hD
  have hw : (fun y : Phase => unitW y * unitW y) = unitW := by
    funext y
    simp [unitW]
  rw [hw] at hP
  exact hP

/-- Zero-order bound of the integrand `⟨G(s, X_{s,t} w), D_w X_{s,t}(w) ·⟩`, uniform in the index and `w`. -/
theorem tjt_F_zero {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {G : ℝ × Pos → Pos} {B : ℝ} (hB : ∀ p : ℝ × Pos, ‖G p‖ ≤ B) :
    ∃ K : ℝ, ∀ (q : TI × TI) (w : Phase),
      ‖(innerSL ℝ (G ((q.1 : ℝ), (φ q.1 q.2 w).1))).comp (fderiv ℝ (fun u : Phase => (φ q.1 q.2 u).1) w)‖ ≤ K := by
  have hJ4 : JetH unitW (0 : ℝ) 4 Phase (fun q : TI × TI => fun w : Phase => φ q.1 q.2 w) :=
    the_vlasov_flow_jet hS (β := 0) (le_refl 0) (by norm_num) (by norm_num)
      (jet_mono_exponent (le_refl 0) (by norm_num) 4 (the_ladder hS 4 (by norm_num)).2)
  obtain ⟨hcd4, ⟨K1, hK1⟩, -, -⟩ := jet_to_contDiff 4 hJ4
  have hdb : ∀ (q : TI × TI) (x : Phase), ‖fderiv ℝ (fun u : Phase => φ q.1 q.2 u) x‖ ≤ max K1 0 := by
    intro q x
    rw [← norm_iteratedFDeriv_one]
    have h := hK1 q x 1 le_rfl (by norm_num)
    simp only [unitW, mul_one] at h
    exact h.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B * max K1 0, fun q w => ?_⟩
  have hd : DifferentiableAt ℝ (fun u : Phase => φ q.1 q.2 u) w := (hcd4 q).differentiable (by norm_num) w
  rw [((hd.hasFDerivAt).fst).fderiv]
  calc _ ≤ ‖innerSL ℝ (G ((q.1 : ℝ), (φ q.1 q.2 w).1))‖ *
        ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (fun u : Phase => φ q.1 q.2 u) w)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖G ((q.1 : ℝ), (φ q.1 q.2 w).1)‖ *
        ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (fun u : Phase => φ q.1 q.2 u) w)‖ := by
          rw [innerSL_apply_norm]
    _ ≤ B * (1 * max K1 0) := by
          apply mul_le_mul (hB _) ?_ (norm_nonneg _) hB0
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ Pos Pos) (hdb q w) (norm_nonneg _) zero_le_one
    _ = B * max K1 0 := by ring

end ChaosF.Proofs
