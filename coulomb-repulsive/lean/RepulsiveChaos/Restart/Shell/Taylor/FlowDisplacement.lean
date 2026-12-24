module

public import RepulsiveChaos.Restart.Shell.Taylor.LagDefs
public import RepulsiveChaos.Restart.Shell.Taylor.PrimLip
public import RepulsiveChaos.Restart.Shell.Taylor.ShellLip
public import RepulsiveChaos.Restart.Infra.FlowC11
public import RepulsiveChaos.Likelihood.Outer.GradBounds

/-! TS2: displacements of the reference flow at every lag of the window, for large `N`.
Position: `shell_flow_pos` with `exp((1+C) L) ≤ 2` and `D ≤ L` (so `≤ 3 L ‖e‖`).
Full and linear and second order: `reference_flow_C11` with `|t+u-t| = u ≤ L`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

lemma lagEnd_le_avgTau (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : (1:ℝ) ≤ N) (late : Bool) :
    lagEnd δ N late ≤ avgTau δ N := by
  unfold lagEnd
  split_ifs
  · exact le_rfl
  · unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

lemma radiusR_le_lagEnd (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : (1:ℝ) ≤ N) (late : Bool) :
    radiusR δ N ≤ lagEnd δ N late := by
  unfold lagEnd
  split_ifs
  · unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · exact le_rfl

lemma lagEnd_nonneg (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : (1:ℝ) ≤ N) (late : Bool) :
    0 ≤ lagEnd δ N late := by
  refine le_trans ?_ (radiusR_le_lagEnd δ hδ N hN late)
  unfold radiusR
  exact Real.rpow_nonneg (by linarith) _

lemma stepUnscale_fst_norm (N : ℕ) (e : Phase) :
    ‖(stepUnscale N e).1‖ ≤ spacingD N * ‖e‖ := by
  have hD : 0 ≤ spacingD N := by unfold spacingD; positivity
  show ‖spacingD N • e.1‖ ≤ spacingD N * ‖e‖
  rw [norm_smul, Real.norm_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left (norm_fst_le e) hD

/-- Operator bound of the reference-flow derivative from `reference_flow_C11`. -/
lemma flow_fderiv_bound {Λc : ℝ} {s t : ℝ} {ψ : Phase → Phase}
    (hlin : ∀ (z e : Phase), ‖(fderiv ℝ ψ z e).1‖ ≤ Λc*(‖e.1‖+(|s-t|)*‖e.2‖) ∧
      ‖(fderiv ℝ ψ z e).2‖ ≤ Λc*‖e‖) (hΛ : 0 ≤ Λc) (hst : |s-t| ≤ 1) (z h : Phase) :
    ‖fderiv ℝ ψ z h‖ ≤ 2*Λc*‖h‖ := by
  obtain ⟨h1, h2⟩ := hlin z h
  have hA : ‖h.1‖ + (|s-t|) * ‖h.2‖ ≤ 2*‖h‖ := by
    have a1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have a2 : (|s-t|) * ‖h.2‖ ≤ 1*‖h‖ :=
      mul_le_mul hst (norm_snd_le h) (norm_nonneg _) zero_le_one
    linarith
  have hfst : ‖(fderiv ℝ ψ z h).1‖ ≤ 2*Λc*‖h‖ := by
    calc ‖(fderiv ℝ ψ z h).1‖ ≤ Λc*(‖h.1‖+(|s-t|)*‖h.2‖) := h1
      _ ≤ Λc*(2*‖h‖) := mul_le_mul_of_nonneg_left hA hΛ
      _ = 2*Λc*‖h‖ := by ring
  have hsnd : ‖(fderiv ℝ ψ z h).2‖ ≤ 2*Λc*‖h‖ := by
    calc ‖(fderiv ℝ ψ z h).2‖ ≤ Λc*‖h‖ := h2
      _ ≤ 2*Λc*‖h‖ := by nlinarith [norm_nonneg h]
  rw [Prod.norm_def]
  exact max_le hfst hsnd

/-- (TS2) Displacements at every lag of the window, for large `N`. -/
theorem flow_displacement (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ z e : Phase,
        t+u ∈ paddedWindow T pad ∧
        ‖(φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z).1‖ ≤ 3*lagEnd δ N late*‖e‖ ∧
        ‖φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z‖ ≤ Λ*‖e‖ ∧
        ‖(flowLin N φ t u z e).1‖ ≤ Λ*lagEnd δ N late*‖e‖ ∧
        ‖flowLin N φ t u z e‖ ≤ Λ*‖e‖ ∧
        ‖φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z - flowLin N φ t u z e‖ ≤
          Λ*(lagEnd δ N late)^2*‖e‖^2 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, le_rfl, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Λc, hΛc, hC11⟩ := reference_flow_C11 T pad Cdata cdata
  have hηpos : 0 < min (min (pad/2) 1) (Real.log 2 / (1 + |Cdata|)) := by
    refine lt_min (lt_min (by linarith) one_pos) (div_pos (Real.log_pos (by norm_num)) ?_)
    positivity
  obtain ⟨N₁, hN₁⟩ := outer_avgTau_eventually δ hδ' _ hηpos
  refine ⟨4*Λc+1, by linarith, max N₁ 2, ?_⟩
  intro N f φ t late sh hN hS
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNr : (1:ℝ) ≤ N := by
    have h2N : (2:ℝ) ≤ N := by exact_mod_cast hS.two_le
    linarith
  have hL0 : 0 ≤ lagEnd δ N late := lagEnd_nonneg δ hδ N hNr late
  have hLη : lagEnd δ N late ≤ min (min (pad/2) 1) (Real.log 2 / (1 + |Cdata|)) :=
    le_trans (lagEnd_le_avgTau δ hδ N hNr late) (hN₁ N hN1)
  have hLpad : lagEnd δ N late ≤ pad/2 := le_trans hLη (le_trans (min_le_left _ _) (min_le_left _ _))
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLη (le_trans (min_le_left _ _) (min_le_right _ _))
  have hLlog : (1+|Cdata|)*lagEnd δ N late ≤ Real.log 2 := by
    have := le_trans hLη (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hexp : Real.exp ((1+Cdata)*lagEnd δ N late) ≤ 2 := by
    have h1 : (1+Cdata)*lagEnd δ N late ≤ Real.log 2 := by
      nlinarith [le_abs_self Cdata, abs_nonneg Cdata, hL0]
    calc Real.exp ((1+Cdata)*lagEnd δ N late) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log two_pos
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2]⟩
  obtain ⟨hflow, htr⟩ := hS.flow
  intro u hu z e
  have hut : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hab : |t+u-t| = u := by
    rw [show t+u-t = u by ring]; exact abs_of_nonneg hu.1
  have hu1 : |t+u-t| ≤ 1 := by rw [hab]; linarith [hu.2]
  obtain ⟨hdiff, hlin, hsec⟩ := hC11 f hS.data φ hS.flow t ht (t+u) hut hu1
  have hNr' : (1:ℝ) ≤ N := hNr
  have hSe : ‖stepUnscale N e‖ ≤ ‖e‖ := stepUnscale_norm_le N hNr' e
  have hD : spacingD N ≤ lagEnd δ N late :=
    le_trans (spacingD_le_radiusR δ hδ hδ' N hNr') (radiusR_le_lagEnd δ hδ N hNr' late)
  have hSe2 : ‖(stepUnscale N e).2‖ ≤ ‖e‖ := norm_snd_le e
  have hu_le : u ≤ lagEnd δ N late := hu.2
  have hu0 : 0 ≤ u := hu.1
  have hnS : ‖(stepUnscale N e).1‖ + |t+u-t| * ‖(stepUnscale N e).2‖ ≤
      2*lagEnd δ N late*‖e‖ := by
    have hD1 : ‖(stepUnscale N e).1‖ ≤ lagEnd δ N late*‖e‖ :=
      le_trans (stepUnscale_fst_norm N e) (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have hm : |t+u-t| * ‖(stepUnscale N e).2‖ ≤ lagEnd δ N late*‖e‖ := by
      rw [hab]
      exact le_trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hSe2 hL0)
    linarith
  have hop : ∀ y h : Phase, ‖fderiv ℝ (φ (t+u) t) y h‖ ≤ 2*Λc*‖h‖ :=
    fun y h => flow_fderiv_bound hlin hΛc.le hu1 y h
  have hop' : ∀ y : Phase, ‖fderiv ℝ (φ (t+u) t) y‖ ≤ 2*Λc :=
    fun y => ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun h => by
      have := hop y h
      linarith [norm_nonneg h])
  refine ⟨hut, ?_, ?_, ?_, ?_, ?_⟩
  · -- sharp position bound
    have hp1 := shell_flow_pos hS.data hflow ht hcov hL0 (z + stepUnscale N e) z u hu
    rw [add_sub_cancel_left] at hp1
    have hX : Real.exp ((1+Cdata)*lagEnd δ N late) * ‖stepUnscale N e‖ * u ≤
        2*‖e‖*lagEnd δ N late := by
      have a1 : Real.exp ((1+Cdata)*lagEnd δ N late) * ‖stepUnscale N e‖ ≤ 2*‖e‖ :=
        mul_le_mul hexp hSe (norm_nonneg _) zero_le_two
      exact mul_le_mul a1 hu_le hu0 (by positivity)
    have hD1 : ‖(stepUnscale N e).1‖ ≤ lagEnd δ N late*‖e‖ :=
      le_trans (stepUnscale_fst_norm N e) (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    linarith
  · -- full displacement
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ (t+u) t) (s := univ)
      (fun y _ => hdiff y) (fun y _ => hop' y) convex_univ (mem_univ z) (mem_univ (z + stepUnscale N e))
    rw [add_sub_cancel_left] at hmv
    calc ‖φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z‖ ≤ 2*Λc*‖stepUnscale N e‖ := hmv
      _ ≤ 2*Λc*‖e‖ := mul_le_mul_of_nonneg_left hSe (by linarith)
      _ ≤ (4*Λc+1)*‖e‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · -- linear displacement, first component
    have hl := hlin z (stepUnscale N e)
    unfold flowLin
    calc ‖(fderiv ℝ (φ (t+u) t) z (stepUnscale N e)).1‖
        ≤ Λc*(‖(stepUnscale N e).1‖ + |t+u-t| * ‖(stepUnscale N e).2‖) := hl.1
      _ ≤ Λc*(2*lagEnd δ N late*‖e‖) := mul_le_mul_of_nonneg_left hnS hΛc.le
      _ ≤ (4*Λc+1)*lagEnd δ N late*‖e‖ := by
          nlinarith [mul_nonneg (mul_nonneg hL0 (norm_nonneg e)) hΛc.le]
  · -- linear displacement, full
    unfold flowLin
    calc ‖fderiv ℝ (φ (t+u) t) z (stepUnscale N e)‖ ≤ 2*Λc*‖stepUnscale N e‖ := hop z _
      _ ≤ 2*Λc*‖e‖ := mul_le_mul_of_nonneg_left hSe (by linarith)
      _ ≤ (4*Λc+1)*‖e‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · -- second-order remainder
    have hs := hsec z (stepUnscale N e)
    unfold flowLin
    have hsq : (‖(stepUnscale N e).1‖ + |t+u-t| * ‖(stepUnscale N e).2‖)^2 ≤
        (2*lagEnd δ N late*‖e‖)^2 :=
      pow_le_pow_left₀ (by positivity) hnS 2
    calc ‖φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z - fderiv ℝ (φ (t+u) t) z (stepUnscale N e)‖
        ≤ Λc*(‖(stepUnscale N e).1‖ + |t+u-t| * ‖(stepUnscale N e).2‖)^2 := hs
      _ ≤ Λc*(2*lagEnd δ N late*‖e‖)^2 := mul_le_mul_of_nonneg_left hsq hΛc.le
      _ ≤ (4*Λc+1)*(lagEnd δ N late)^2*‖e‖^2 := by
          nlinarith [mul_nonneg (sq_nonneg (lagEnd δ N late)) (sq_nonneg ‖e‖), mul_nonneg hΛc.le (sq_nonneg (lagEnd δ N late))]

end RepulsiveChaos
