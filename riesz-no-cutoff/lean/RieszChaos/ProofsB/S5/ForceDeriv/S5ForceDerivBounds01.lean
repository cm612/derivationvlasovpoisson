module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform

/-!
# Pointwise all-order derivative bounds for the scaled force `Q_l`

This file converts the uniform weighted bound `WBu_predictionQ_uniform` into
the scaled derivative estimate of `PredictionScaledForceDerivInput`, first in
the transition region, then in the inner and outer regions, and finally for
every phase point.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma scaledPredictionQ_eq_comp (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval b h : ℝ) (_hb : b ≠ 0) (_hh : h ≠ 0) :
    (fun p : Phase => scaledPredictionQ α χ row N lval b h p) =
      (fun q : Phase => (h / b) • predictionQ α χ row N lval
        (wunscale h q).1 (wunscale h q).2) ∘ (fun p : Phase => b • p) := by
  funext p
  simp only [Function.comp_apply, scaledPredictionQ, wunscale_apply,
    Prod.smul_fst, Prod.smul_snd, smul_smul]
  congr 2
  rw [div_eq_mul_inv, mul_comm b h⁻¹]

lemma norm_iteratedFDeriv_scaledPredictionQ_transition
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Phase),
      let b := signBPrime row N
      let h := signH row N
      let Y := b • p.1
      let W := (b / h) • p.2
      let B := predictionRadius row N lval W
      B ≤ ‖Y‖ → ‖Y‖ ≤ 2 * B →
      ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
        C * h * b ^ (k - 1) * B ^ (-α - (k : ℝ)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := WBu_predictionQ_uniform hα hχ row hrow hd hN hl hlh
  refine ⟨Cw k, hCw0 k, ?_⟩
  intro p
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
    exact hCw (p := p0) hYne' hBY' hY2B'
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

end RieszChaos

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_iteratedFDeriv_comp_fst_le {g : Pos → F}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g UPos)
    (Y : Pos) (hY : Y ≠ 0) (W : Pos) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun q : Phase => g q.1) (Y, W)‖ ≤
      ‖iteratedFDeriv ℝ k g Y‖ := by
  have hpre : (ContinuousLinearMap.fst ℝ Pos Pos) ⁻¹' UPos = WBSet := by
    ext q; simp [UPos, WBSet]
  have hxU : (Y, W) ∈ WBSet := by simpa [WBSet] using hY
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (𝕜 := ℝ) (f := g) (g := ContinuousLinearMap.fst ℝ Pos Pos) (s := UPos)
    hg_smooth uniqueDiffOn_UPos (by rw [hpre]; exact uniqueDiffOn_WBSet)
    (x := (Y, W)) (by simpa [UPos] using hY)
    (i := k) (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [hpre] at hcomp
  have hfcongr : (fun q : Phase => g q.1) =
      g ∘ (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos) := rfl
  have hwi1 : iteratedFDerivWithin ℝ k (fun q : Phase => g q.1) WBSet (Y, W) =
      iteratedFDeriv ℝ k (fun q : Phase => g q.1) (Y, W) :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Phase) (F := F)
      (f := fun q : Phase => g q.1) k isOpen_WBSet) hxU
  rw [← hwi1, hfcongr, hcomp]
  have hwi2 : iteratedFDerivWithin ℝ k g UPos Y = iteratedFDeriv ℝ k g Y :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F)
      (f := g) k isOpen_UPos) hY
  change ‖(iteratedFDerivWithin ℝ k g UPos Y).compContinuousLinearMap
        (fun _ : Fin k => (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))‖ ≤ _
  rw [hwi2]
  calc ‖(iteratedFDeriv ℝ k g Y).compContinuousLinearMap
          (fun _ : Fin k => (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))‖
      ≤ ‖iteratedFDeriv ℝ k g Y‖ *
          ∏ _ : Fin k, ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k g Y‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hfst_norm : ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = 1 := by
          simp
        rw [hfst_norm, one_pow, mul_one]

lemma norm_iteratedFDeriv_comp_smul_le {g : Pos → F}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g UPos)
    {b : ℝ} (hb : 0 < b) (X : Pos) (hX : X ≠ 0) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun Y : Pos => g (b • Y)) X‖ ≤
      ‖iteratedFDeriv ℝ k g (b • X)‖ * b ^ k := by
  let L : Pos →L[ℝ] Pos := b • ContinuousLinearMap.id ℝ Pos
  have hLapply : ∀ Y : Pos, L Y = b • Y := fun Y => rfl
  have hpre : L ⁻¹' UPos = UPos := by
    ext Y
    simp only [Set.mem_preimage, UPos, Set.mem_ofPred_eq, hLapply]
    constructor
    · intro hY hY0
      exact hY (by simp [hY0])
    · intro hY hY0
      exact hY (by
        have := congrArg (fun x : Pos => b⁻¹ • x) hY0
        simpa [smul_smul, hb.ne'] using this)
  have hbX_mem : L X ∈ UPos := by
    have hLX : L X = b • X := rfl
    simp only [UPos, Set.mem_ofPred_eq, hLX]
    exact smul_ne_zero hb.ne' hX
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (𝕜 := ℝ) (f := g) (g := L) (s := UPos) hg_smooth
    uniqueDiffOn_UPos (by rw [hpre]; exact uniqueDiffOn_UPos)
    (x := X) hbX_mem
    (i := k) (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [hpre] at hcomp
  have hfcongr : (fun Y : Pos => g (b • Y)) = g ∘ L := by
    funext Y
    simp only [Function.comp_apply]
    rw [hLapply Y]
  have hwi1 : iteratedFDerivWithin ℝ k (fun Y : Pos => g (b • Y)) UPos X =
      iteratedFDeriv ℝ k (fun Y : Pos => g (b • Y)) X :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F)
      (f := fun Y : Pos => g (b • Y)) k isOpen_UPos)
      (by simpa [UPos] using hX)
  rw [← hwi1, hfcongr, hcomp]
  have hwi2 : iteratedFDerivWithin ℝ k g UPos (L X) =
      iteratedFDeriv ℝ k g (L X) :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F)
      (f := g) k isOpen_UPos) hbX_mem
  change ‖(iteratedFDerivWithin ℝ k g UPos (L X)).compContinuousLinearMap
        (fun _ : Fin k => L)‖ ≤ _
  rw [hwi2]
  have hLnorm : ‖L‖ = b := by
    change ‖b • (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)‖ = b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, ContinuousLinearMap.norm_id,
      mul_one]
  calc ‖(iteratedFDeriv ℝ k g (L X)).compContinuousLinearMap (fun _ : Fin k => L)‖
      ≤ ‖iteratedFDeriv ℝ k g (L X)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k g (L X)‖ * b ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hLnorm]
    _ = ‖iteratedFDeriv ℝ k g (b • X)‖ * b ^ k := by rw [hLapply]

lemma iteratedFDeriv_scaledKernel_fst_le {α : ℝ} (_hα : 0 < α)
    (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X V : Pos), X ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun q : Phase => rieszKernel α (b • q.1)) (X, V)‖ ≤
        C * b ^ k * ‖b • X‖ ^ (-α - (k : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := rieszKernel_iteratedFDeriv_le α k
  refine ⟨C, hC0, ?_⟩
  intro X V hX
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun Y : Pos => rieszKernel α (b • Y)) UPos := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (rieszKernel α) UPos :=
      contDiffOn_rieszKernel_UPos α
    have hlin : ContDiffOn ℝ (⊤ : ℕ∞) (fun Y : Pos => b • Y) UPos :=
      (contDiff_id.const_smul b).contDiffOn
    have hmaps : MapsTo (fun Y : Pos => b • Y) UPos UPos := by
      intro Y hY
      exact smul_ne_zero hb.ne' hY
    exact hcomp.comp hlin hmaps
  have h1 : ‖iteratedFDeriv ℝ k (fun q : Phase => (fun Y : Pos => rieszKernel α (b • Y)) q.1)
      (X, V)‖ ≤ ‖iteratedFDeriv ℝ k (fun Y : Pos => rieszKernel α (b • Y)) X‖ :=
    norm_iteratedFDeriv_comp_fst_le hg_smooth X hX V k
  have h2 := norm_iteratedFDeriv_comp_smul_le (g := rieszKernel α)
    (contDiffOn_rieszKernel_UPos α) hb X hX k
  have hbX : b • X ≠ 0 := smul_ne_zero hb.ne' hX
  have h3 := hC (b • X) hbX
  have hfun : (fun q : Phase => rieszKernel α (b • q.1)) =
      fun q : Phase => (fun Y : Pos => rieszKernel α (b • Y)) q.1 := rfl
  rw [hfun]
  calc ‖iteratedFDeriv ℝ k (fun q : Phase => (fun Y : Pos => rieszKernel α (b • Y)) q.1)
        (X, V)‖
      ≤ ‖iteratedFDeriv ℝ k (fun Y : Pos => rieszKernel α (b • Y)) X‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ k (rieszKernel α) (b • X)‖ * b ^ k := h2
    _ ≤ (C * ‖b • X‖ ^ (-α - (k : ℝ))) * b ^ k :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = C * b ^ k * ‖b • X‖ ^ (-α - (k : ℝ)) := by ring

end RieszChaos

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma scaledPredictionQ_eq_kernel_of_two_mul_lt {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {b h : ℝ} (p : Phase)
    (hp : 2 * predictionRadius row N lval ((b / h) • p.2) < ‖b • p.1‖) :
    scaledPredictionQ α χ row N lval b h p = (h / b) • rieszKernel α (b • p.1) := by
  unfold scaledPredictionQ
  have hBpos : 0 < predictionRadius row N lval ((b / h) • p.2) :=
    predictionRadius_pos row hN hl _
  have htwo : 2 ≤ ‖b • p.1‖ / predictionRadius row N lval ((b / h) • p.2) := by
    rw [le_div_iff₀ hBpos]
    exact le_of_lt hp
  have hχ0 : smoothExtend χ (‖b • p.1‖ / predictionRadius row N lval ((b / h) • p.2)) = 0 :=
    smoothExtend_eq_zero_of_two_le hχ htwo
  have hχ'0 : deriv (smoothExtend χ)
      (‖b • p.1‖ / predictionRadius row N lval ((b / h) • p.2)) = 0 :=
    deriv_smoothExtend_eq_zero_of_two_le hχ htwo
  rw [predictionQ_eq_explicit hχ row hN hl (b • p.1) ((b / h) • p.2), hχ0, hχ'0]
  simp

lemma scaledPredictionQ_eq_zero_of_lt {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {b h : ℝ} (p : Phase)
    (hp : ‖b • p.1‖ < predictionRadius row N lval ((b / h) • p.2)) :
    scaledPredictionQ α χ row N lval b h p = 0 := by
  unfold scaledPredictionQ
  have hBpos : 0 < predictionRadius row N lval ((b / h) • p.2) :=
    predictionRadius_pos row hN hl _
  have hrlt : ‖b • p.1‖ / predictionRadius row N lval ((b / h) • p.2) < 1 :=
    (div_lt_one hBpos).mpr hp
  have hχ1 : smoothExtend χ (‖b • p.1‖ / predictionRadius row N lval ((b / h) • p.2)) = 1 :=
    smoothExtend_eq_one hχ hrlt
  have hχ'0 : deriv (smoothExtend χ)
      (‖b • p.1‖ / predictionRadius row N lval ((b / h) • p.2)) = 0 :=
    deriv_smoothExtend_eq_zero_of_le_one hχ hrlt.le
  rw [predictionQ_eq_explicit hχ row hN hl (b • p.1) ((b / h) • p.2), hχ1, hχ'0]
  simp

lemma eventuallyEq_zero_scaledPredictionQ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {b h : ℝ} (p : Phase)
    (hp : ‖b • p.1‖ < predictionRadius row N lval ((b / h) • p.2)) :
    (fun q : Phase => scaledPredictionQ α χ row N lval b h q) =ᶠ[𝓝 p]
      fun _ => (0 : Pos) := by
  let Vset : Set Phase :=
    {q : Phase | ‖b • q.1‖ < predictionRadius row N lval ((b / h) • q.2)}
  have hVopen : IsOpen Vset := by
    have hlin1 : Continuous (fun q : Phase => b • q.1) :=
      ((b • ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hcont1 : Continuous (fun q : Phase => ‖b • q.1‖) :=
      continuous_norm.comp hlin1
    have hlin2 : Continuous (fun q : Phase => (b / h) • q.2) :=
      (((b / h) • ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    have hcont2 : Continuous (fun q : Phase =>
        predictionRadius row N lval ((b / h) • q.2)) :=
      (contDiff_predictionRadius row N lval hθpos).continuous.comp hlin2
    exact isOpen_lt hcont1 hcont2
  exact Filter.eventually_of_mem (hVopen.mem_nhds hp)
    (fun q hq => scaledPredictionQ_eq_zero_of_lt hχ row hN hl q hq)


end RieszChaos
