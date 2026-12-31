module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBounds01
public import RieszChaos.ProofsB.SignCore.SgeForceRegion

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_norm_iteratedFDeriv_scaledPredictionQ_transition
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ (p : Phase),
      let b := signBPrime row N
      let h := signH row N
      let Y := b • p.1
      let W := (b / h) • p.2
      let B := predictionRadius row N lval W
      B ≤ ‖Y‖ → ‖Y‖ ≤ 2 * B →
      ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
        C * h * b ^ (k - 1) * B ^ (-α - (k : ℝ)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := sge_WBu_predictionQ_uniform hα hχ row hrow hd
  refine ⟨Cw k, hCw0 k, ?_⟩
  intro N hN lval hl hlh p
  dsimp only
  intro hBY hY2B
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hbne : b ≠ 0 := hbpos.ne'
  have hhne : h ≠ 0 := hhpos.ne'
  have hB0 : 0 < B := predictionRadius_pos row hN hl W
  have hYne : Y ≠ 0 := by
    intro hY0
    have : ‖Y‖ = 0 := by rw [hY0, norm_zero]
    linarith
  have hp1 : p.1 ≠ 0 := by
    intro hp0
    apply hYne
    simp [hYdef, hp0]
  let p0 : Phase := (Y, W)
  have hWB : WBu p0 B h α Cw
      (fun q : Phase => predictionQ α χ row N lval q.1 q.2) := by
    have hYne' : p0.1 ≠ 0 := by simpa [p0] using hYne
    have hBY' : predictionRadius row N lval p0.2 ≤ ‖p0.1‖ := by
      simpa [p0, hbdef, hhdef, hBdef, hWdef, hYdef] using hBY
    have hY2B' : ‖p0.1‖ ≤ 2 * predictionRadius row N lval p0.2 := by
      simpa [p0, hbdef, hhdef, hBdef, hWdef, hYdef] using hY2B
    exact hCw hN hl hlh (p := p0) hYne' hBY' hY2B'
  rcases hWB with ⟨_, _, _, _, hsmoothQ, _, hCbound⟩
  let Qcomp : Phase → Pos := fun q =>
    predictionQ α χ row N lval (wunscale h q).1 (wunscale h q).2
  let Gfun : Phase → Pos := fun q => (h / b) • Qcomp q
  let L : Phase →L[ℝ] Phase := b • ContinuousLinearMap.id ℝ Phase
  have hLapply : ∀ q : Phase, L q = b • q := fun q => rfl
  have hsmoothG : ContDiffOn ℝ (⊤ : ℕ∞) Gfun WBSet := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (h / b) • predictionQ α χ row N lval
        (wunscale h q).1 (wunscale h q).2) WBSet
    exact hsmoothQ.const_smul (h / b)
  have hpre : L ⁻¹' WBSet = WBSet := by
    ext q
    simp only [Set.mem_preimage, WBSet, Set.mem_ofPred_eq, hLapply, Prod.smul_fst]
    constructor
    · intro hq hq0
      exact hq (by simp [hq0])
    · intro hq hq0
      exact hq (by
        have := congrArg (fun x : Pos => b⁻¹ • x) hq0
        simpa [smul_smul, hbne] using this)
  have hLp_mem : L p ∈ WBSet := by
    have hLp : L p = b • p := rfl
    have hfirst : (b • p).1 = b • p.1 := rfl
    simp only [WBSet, Set.mem_ofPred_eq, hLp, hfirst]
    exact smul_ne_zero hbne hp1
  have hp_mem : p ∈ WBSet := by simpa [WBSet] using hp1
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (𝕜 := ℝ) (f := Gfun) (g := L) (s := WBSet) hsmoothG
    uniqueDiffOn_WBSet (by rw [hpre]; exact uniqueDiffOn_WBSet)
    (x := p) hLp_mem
    (i := k) (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [hpre] at hcomp
  have hscaled_eq : (fun q : Phase => scaledPredictionQ α χ row N lval b h q) =
      Gfun ∘ L := by
    funext q
    simp only [Function.comp_apply, Gfun, Qcomp, hLapply, scaledPredictionQ,
      wunscale_apply, Prod.smul_fst, Prod.smul_snd, smul_smul]
    congr 2
    rw [div_eq_mul_inv, mul_comm b h⁻¹]
  have hDscaled : iteratedFDeriv ℝ k
      (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p =
      (iteratedFDeriv ℝ k Gfun (L p)).compContinuousLinearMap (fun _ => L) := by
    rw [← (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Phase) (F := Pos)
      (f := fun q : Phase => scaledPredictionQ α χ row N lval b h q) k
      isOpen_WBSet) hp_mem]
    rw [show (fun q : Phase => scaledPredictionQ α χ row N lval b h q) = Gfun ∘ L
      from hscaled_eq, hcomp]
    rw [(iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Phase) (F := Pos)
      (f := Gfun) k isOpen_WBSet) hLp_mem]
  have hLnorm : ‖L‖ = b := by
    change ‖b • (ContinuousLinearMap.id ℝ Phase : Phase →L[ℝ] Phase)‖ = b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbpos, ContinuousLinearMap.norm_id,
      mul_one]
  have hGbound : ‖iteratedFDeriv ℝ k Gfun (L p)‖ ≤
      (h / b) * (Cw k * B ^ (-α - (k : ℝ))) := by
    have hLp_eq : L p = wscale h p0 := by
      rw [hLapply]
      apply Prod.ext
      · simp [p0, hYdef]
      · simp [p0, hWdef, wscale_apply, smul_smul, div_eq_mul_inv]
        field_simp [hhne, hbne]
    have hcdQ : ContDiffAt ℝ (k : WithTop ℕ∞) Qcomp (L p) := by
      have hxU : L p ∈ WBSet := hLp_mem
      have hcd := hsmoothQ.contDiffAt (isOpen_WBSet.mem_nhds hxU)
      exact hcd.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have hfun : Gfun = fun q => (h / b) • Qcomp q := rfl
    rw [hfun, iteratedFDeriv_const_smul_apply' hcdQ, norm_smul]
    have hratio_nn : 0 ≤ h / b := div_nonneg hhpos.le hbpos.le
    have hratio_abs : ‖h / b‖ = h / b := Real.norm_of_nonneg hratio_nn
    rw [hratio_abs]
    have hQbound : ‖iteratedFDeriv ℝ k Qcomp (L p)‖ ≤ Cw k * B ^ (-α - (k : ℝ)) := by
      rw [hLp_eq]
      exact hCbound k
    exact mul_le_mul_of_nonneg_left hQbound hratio_nn
  calc ‖iteratedFDeriv ℝ k
        (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖
      = ‖(iteratedFDeriv ℝ k Gfun (L p)).compContinuousLinearMap (fun _ => L)‖ := by
          rw [hDscaled]
    _ ≤ ‖iteratedFDeriv ℝ k Gfun (L p)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k Gfun (L p)‖ * b ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hLnorm]
    _ ≤ ((h / b) * (Cw k * B ^ (-α - (k : ℝ)))) * b ^ k := by
        exact mul_le_mul_of_nonneg_right hGbound (by positivity)
    _ = Cw k * h * b ^ (k - 1) * B ^ (-α - (k : ℝ)) := by
        have hbpow : b ^ k = b * b ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ']
        field_simp [hbne]
        rw [hbpow]
        ring

#print axioms sge_norm_iteratedFDeriv_scaledPredictionQ_transition

end RieszChaos.ProofsB
