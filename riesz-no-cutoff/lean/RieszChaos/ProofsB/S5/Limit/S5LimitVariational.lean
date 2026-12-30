module

public import RieszChaos.ProofsB.S5.Limit.S5LimitIntegral

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

noncomputable def scaledForceAt {ι : Type*} (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    (B : ι → ℝ → Phase) (u : ℝ) (p : Phase) : Pos :=
  ∑ k ∈ S, ((N : ℝ)⁻¹) •
    scaledPredictionQ α χ row N lval b h (p - scalePhase b h (B k u))

set_option maxHeartbeats 790000 in

lemma fderiv_scaledForceAt_apply {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval b h : ℝ} (hlpos : 0 < lval)
    (B : ι → ℝ → Phase) (u : ℝ) (p : Phase) (v : Phase) :
    fderiv ℝ (scaledForceAt (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
        (b := b) (h := h) S B u) p v =
      ∑ k ∈ S, ((N : ℝ)⁻¹) • fderiv ℝ
        (fun q : Phase => scaledPredictionQ α χ row N lval b h q)
        (p - scalePhase b h (B k u)) v := by
  let Q : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hQdiff : ∀ q : Phase, DifferentiableAt ℝ Q q :=
    fun q => hQcd.contDiffAt.differentiableAt (by simp)
  have hterm_deriv : ∀ k : ι, HasFDerivAt
      (fun q : Phase => ((N : ℝ)⁻¹) •
        scaledPredictionQ α χ row N lval b h (q - scalePhase b h (B k u)))
      (((N : ℝ)⁻¹) • fderiv ℝ Q (p - scalePhase b h (B k u))) p := by
    intro k
    let Bk : Phase := scalePhase b h (B k u)
    have hshift : HasFDerivAt (fun q : Phase => q - Bk)
        (ContinuousLinearMap.id ℝ Phase) p := hasFDerivAt_sub_const Bk
    have hcomp0 := (hQdiff (p - Bk)).hasFDerivAt.comp p hshift
    have hcomp : HasFDerivAt (fun q : Phase => Q (q - Bk))
        (fderiv ℝ Q (p - Bk)) p := by
      convert hcomp0 using 1
      · rfl
      · exact ContinuousLinearMap.comp_id _
    exact hcomp.const_smul ((N : ℝ)⁻¹)
  have hterm_diff : ∀ k ∈ S, DifferentiableAt ℝ (fun q : Phase => ((N : ℝ)⁻¹) •
      scaledPredictionQ α χ row N lval b h (q - scalePhase b h (B k u))) p :=
    fun k hk => (hterm_deriv k).differentiableAt
  have hfd := fderiv_fun_sum (u := S)
    (A := fun k q => ((N : ℝ)⁻¹) •
      scaledPredictionQ α χ row N lval b h (q - scalePhase b h (B k u)))
    (x := p) hterm_diff
  have hfun : (fun q : Phase => ∑ k ∈ S, ((N : ℝ)⁻¹) •
      scaledPredictionQ α χ row N lval b h (q - scalePhase b h (B k u))) =
      scaledForceAt (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
        (b := b) (h := h) S B u := rfl
  rw [← hfun, hfd]
  have hsum_eq : (∑ k ∈ S, fderiv ℝ (fun q : Phase => ((N : ℝ)⁻¹) •
      scaledPredictionQ α χ row N lval b h (q - scalePhase b h (B k u))) p) =
      ∑ k ∈ S, ((N : ℝ)⁻¹) • fderiv ℝ Q (p - scalePhase b h (B k u)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (hterm_deriv k).fderiv
  rw [hsum_eq, clm_sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [clm_smul_apply]


noncomputable def scaledVecFieldMatrix (h : ℝ) (F : Phase → Pos) (p : Phase) :
    Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ
  | Sum.inl i, Sum.inl j => 0
  | Sum.inl i, Sum.inr j => if i = j then ((h : ℝ)⁻¹) else 0
  | Sum.inr i, Sum.inl j => ((fderiv ℝ F p) ((sureBasis j), (0 : Pos))) i
  | Sum.inr i, Sum.inr j => ((fderiv ℝ F p) ((0 : Pos), (sureBasis j))) i


lemma trace_scaledVecFieldMatrix_eq_divSecond (h : ℝ) (F : Phase → Pos) (p : Phase) :
    (scaledVecFieldMatrix h F p).trace = divSecond F p := by
  unfold Matrix.trace divSecond
  rw [Fintype.sum_sum_type]
  simp [scaledVecFieldMatrix]


lemma trace_scaledVecFieldMatrix_sum_force_zero {ι : Type*} (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N)
    (lval b h : ℝ) (hlpos : 0 < lval) (hb : b ≠ 0) (hh : h ≠ 0)
    (B : ι → Phase) (p : Phase) :
    (scaledVecFieldMatrix h (fun q : Phase => ∑ k ∈ S, ((N : ℝ)⁻¹) •
      scaledPredictionQ α χ row N lval b h (q - B k)) p).trace = 0 := by
  rw [trace_scaledVecFieldMatrix_eq_divSecond]
  exact divSecond_scaledSumForce_zero S hχ row N hN lval b h hlpos hb hh B p


set_option maxHeartbeats 790000 in

noncomputable def scaledVarMatrix {ι : Type*} (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    (B : ι → ℝ → Phase) (Slim : ℝ → Phase → Phase) (u : ℝ) (z : Phase) :
    Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ :=
  clmMatrix (((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
    (∑ k ∈ S, ((N : ℝ)⁻¹) • fderiv ℝ
      (fun q : Phase => scaledPredictionQ α χ row N lval b h q)
      (Slim u z - scalePhase b h (B k u)))))

set_option maxHeartbeats 790000 in

lemma clmMatrix_scaledVar_eq {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval b h : ℝ} (hlpos : 0 < lval)
    (B : ι → ℝ → Phase) (u : ℝ) (p : Phase) :
    clmMatrix (((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
      (∑ k ∈ S, ((N : ℝ)⁻¹) • fderiv ℝ
        (fun q : Phase => scaledPredictionQ α χ row N lval b h q)
        (p - scalePhase b h (B k u))))) =
      scaledVecFieldMatrix h (scaledForceAt (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) S B u) p := by
  ext a c
  rcases a with i | i <;> rcases c with j | j
  · simp [clmMatrix_apply, phaseCoordB_inl_apply, scaledVecFieldMatrix, phaseBasis_inl,
      phaseBasis_inr, ContinuousLinearMap.prod_apply, clm_smul_apply,
      clm_snd_apply_phase, clm_fst_apply_phase, zero_apply]
  · simp [clmMatrix_apply, phaseCoordB_inl_apply, scaledVecFieldMatrix, phaseBasis_inl,
      phaseBasis_inr, ContinuousLinearMap.prod_apply, clm_smul_apply,
      clm_snd_apply_phase, clm_fst_apply_phase, sureBasis, PiLp.smul_apply]
  · simp only [clmMatrix_apply, phaseCoordB_inr_apply, scaledVecFieldMatrix, phaseBasis_inl,
      phaseBasis_inr]
    rw [fderiv_scaledForceAt_apply S hχ row hN hlpos B u p]
    simp only [ContinuousLinearMap.prod_apply, clm_sum_apply, clm_smul_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.smul_apply, smul_eq_mul]
  · simp only [clmMatrix_apply, phaseCoordB_inr_apply, scaledVecFieldMatrix, phaseBasis_inl,
      phaseBasis_inr]
    rw [fderiv_scaledForceAt_apply S hχ row hN hlpos B u p]
    simp only [ContinuousLinearMap.prod_apply, clm_sum_apply, clm_smul_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.smul_apply, smul_eq_mul]


lemma scaledVarMatrix_eq_scaledVecField {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval b h : ℝ} (hlpos : 0 < lval)
    (B : ι → ℝ → Phase) (Slim : ℝ → Phase → Phase) (u : ℝ) (z : Phase) :
    scaledVarMatrix (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
        (b := b) (h := h) S B Slim u z =
      scaledVecFieldMatrix h (scaledForceAt (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) S B u) (Slim u z) :=
  clmMatrix_scaledVar_eq S hχ row hN hlpos B u (Slim u z)


lemma trace_scaledVarMatrix_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval b h : ℝ} (hlpos : 0 < lval) (hb : b ≠ 0) (hh : h ≠ 0)
    (B : ι → ℝ → Phase) (Slim : ℝ → Phase → Phase) (u : ℝ) (z : Phase) :
    (scaledVarMatrix (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
      (b := b) (h := h) S B Slim u z).trace = 0 := by
  rw [scaledVarMatrix_eq_scaledVecField S hχ row hN hlpos B Slim u z]
  exact trace_scaledVecFieldMatrix_sum_force_zero (α := α) (χ := χ) S hχ row N hN
    lval b h hlpos hb hh (fun k => scalePhase b h (B k u)) (Slim u z)


set_option maxHeartbeats 790000 in
lemma scaled_var_deriv_eq_clean {ι : Type*} {S : Finset ι} {N : ℕ} {h : ℝ}
    (u : ℝ) (K : Phase →L[ℝ] Phase)
    (DQ : ι → Phase →L[ℝ] Pos) (G : ι → Phase →L[ℝ] Pos)
    (Uk Vk : ι → Phase →L[ℝ] Pos)
    (hK : K = freeScaledCLM h u + ∑ k ∈ S, (Uk k).prod (Vk k))
    (hG : ∀ k ∈ S, G k = (DQ k).comp K) :
    ((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod (0 : Phase →L[ℝ] Pos)) +
        ∑ k ∈ S, ((((h)⁻¹ : ℝ) • Vk k).prod (((N : ℝ)⁻¹) • G k)) =
      ((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
        (∑ k ∈ S, ((N : ℝ)⁻¹) • DQ k)).comp K := by
  have hsumG : (∑ k ∈ S, ((((h)⁻¹ : ℝ) • Vk k).prod (((N : ℝ)⁻¹) • G k))) =
      ∑ k ∈ S, ((((h)⁻¹ : ℝ) • Vk k).prod (((N : ℝ)⁻¹) • (DQ k).comp K)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hG k hk]
  rw [hsumG, hK]
  apply ContinuousLinearMap.ext
  intro δ
  apply Prod.ext
  · simp only [clm_add_apply, clm_smul_apply, clm_sum_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, freeScaledCLM,
      clm_fst_apply_phase, clm_snd_apply_phase, Finset.sum_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_smul, Prod.snd_smul,
      Prod.fst_sum, Prod.snd_sum, smul_eq_mul, Pi.zero_apply, zero_apply, zero_smul, zero_add]
    rw [smul_add, Finset.smul_sum]
  · simp only [clm_add_apply, clm_smul_apply, clm_sum_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, freeScaledCLM,
      clm_fst_apply_phase, clm_snd_apply_phase, Finset.sum_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_smul, Prod.snd_smul,
      Prod.fst_sum, Prod.snd_sum, smul_eq_mul, Pi.zero_apply, zero_apply, zero_smul, zero_add]


lemma hasDerivWithinAt_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hG : ContinuousOn G (Set.Icc a b))
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    HasDerivWithinAt (fun r : ℝ => ∫ q in a..r, G q) (G u) (Set.Icc a b) u := by
  let Gext : ℝ → E := fun q => G (Set.projIcc a b hab q)
  have hGext_cont : Continuous Gext :=
    hG.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (a := a) (b := b) (h := hab))) (fun q => (Set.projIcc a b hab q).2)
  have hderiv_ext : HasDerivAt (fun r : ℝ => ∫ q in a..r, Gext q) (Gext u) u :=
    (hGext_cont.integral_hasStrictDerivAt a u).hasDerivAt
  have hderiv_within : HasDerivWithinAt (fun r : ℝ => ∫ q in a..r, Gext q) (Gext u)
      (Set.Icc a b) u := hderiv_ext.hasDerivWithinAt
  have heq : ∀ r ∈ Set.Icc a b, (∫ q in a..r, G q) = (∫ q in a..r, Gext q) := by
    intro r hr
    refine intervalIntegral.integral_congr ?_
    intro q hq
    rw [Set.uIcc_of_le hr.1] at hq
    have hqIcc : q ∈ Set.Icc a b := ⟨hq.1, le_trans hq.2 hr.2⟩
    simp only [Gext]
    rw [Set.projIcc_of_mem hab hqIcc]
  have hGu : Gext u = G u := by
    simp only [Gext]
    rw [Set.projIcc_of_mem hab hu]
  have hcongr := hderiv_within.congr
    (f₁ := fun r : ℝ => ∫ q in a..r, G q)
    (fun r hr => heq r hr) (heq u hu)
  simpa [hGu] using hcongr


lemma hasDerivAt_freeScaledCLM (h : ℝ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => freeScaledCLM h r)
      ((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
        (0 : Phase →L[ℝ] Pos)) u := by
  let C : Phase →L[ℝ] Phase :=
    (((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod (0 : Phase →L[ℝ] Pos)
  have hfun : (fun r : ℝ => freeScaledCLM h r) =
      fun r : ℝ => (ContinuousLinearMap.fst ℝ Pos Pos).prod
        (ContinuousLinearMap.snd ℝ Pos Pos) + r • C := by
    funext r
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · ext i
      simp [freeScaledCLM, C, div_eq_mul_inv]; ring
    · ext i
      simp [freeScaledCLM, C]
  rw [hfun]
  have hlin : HasDerivAt (fun r : ℝ =>
      (ContinuousLinearMap.fst ℝ Pos Pos).prod
        (ContinuousLinearMap.snd ℝ Pos Pos) + r • C) (((1 : ℝ) • C)) u := by
    have h1 : HasDerivAt (fun r : ℝ => r • C) (((1 : ℝ) • C)) u :=
      (hasDerivAt_id (u) (𝕜 := ℝ)).smul_const C
    exact h1.const_add _
  simpa using hlin


lemma hasDerivWithinAt_prod {f g : ℝ → Phase →L[ℝ] Pos}
    {f' g' : Phase →L[ℝ] Pos} {s : Set ℝ} {u : ℝ}
    (hf : HasDerivWithinAt f f' s u) (hg : HasDerivWithinAt g g' s u) :
    HasDerivWithinAt (fun r : ℝ => (f r).prod (g r)) (f'.prod g') s u := by
  let P : ((Phase →L[ℝ] Pos) × (Phase →L[ℝ] Pos)) ≃L[ℝ] (Phase →L[ℝ] Phase) :=
    ContinuousLinearMap.prodL ℝ
  have hpair : HasDerivWithinAt (fun r : ℝ => (f r, g r)) (f', g') s u :=
    hf.prodMk hg
  have hcomp : HasDerivWithinAt (fun r : ℝ => P (f r, g r)) (P (f', g')) s u :=
    (ContinuousLinearMap.hasFDerivAt P.toContinuousLinearMap).comp_hasDerivWithinAt u hpair
  simpa [P, ContinuousLinearMap.prodL_apply] using hcomp


set_option maxHeartbeats 790000 in
lemma hasDerivWithinAt_Jlim_integral
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    {ι : Type*} {S : Finset ι} {B : ι → ℝ → Phase}
    {Slim : ℝ → Phase → Phase} {Jlim : ℝ → Phase → (Phase →L[ℝ] Phase)}
    (hhpos : 0 < h)
    (hIntEq : ∀ u ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      Jlim u z = freeScaledCLM h u +
        ∑ k ∈ S, JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := b) (h := h) Slim Jlim (B k) u z)
    (hGcont : ∀ z : Phase, ∀ k ∈ S, ContinuousOn (fun u : ℝ =>
      (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval b h p)
        (Slim u z - scalePhase b h (B k u))).comp (Jlim u z))
      (Set.Icc (0 : ℝ) h))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) h) (z : Phase) :
    HasDerivWithinAt (fun r : ℝ => Jlim r z)
      (((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
        (∑ k ∈ S, ((N : ℝ)⁻¹) • fderiv ℝ
          (fun p : Phase => scaledPredictionQ α χ row N lval b h p)
          (Slim u z - scalePhase b h (B k u)))).comp (Jlim u z))
      (Set.Icc (0 : ℝ) h) u := by
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  let G : ι → ℝ → (Phase →L[ℝ] Pos) := fun k r =>
    (fderiv ℝ Q (Slim r z - scalePhase b h (B k r))).comp (Jlim r z)
  let Qk : ι → ℝ → (Phase →L[ℝ] Pos) := fun k r =>
    ((N : ℝ)⁻¹) • ∫ q in (0 : ℝ)..r, G k q
  let Pk : ι → ℝ → (Phase →L[ℝ] Pos) := fun k r =>
    ((h)⁻¹) • ∫ q in (0 : ℝ)..r, Qk k q
  have hGcont' : ∀ k ∈ S, ContinuousOn (fun r : ℝ => G k r) (Set.Icc (0 : ℝ) h) := by
    intro k hk
    simpa [G, Q] using hGcont z k hk
  have hJsummand : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ∑ k ∈ S, JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) Slim Jlim (B k) r z =
      ∑ k ∈ S, (Pk k r).prod (Qk k r) := by
    intro r hr
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [JSummandUpdateLim, Pk, Qk, G, Q]
  have hQk_cont : ∀ k ∈ S, ContinuousOn (fun r : ℝ => Qk k r) (Set.Icc (0 : ℝ) h) := by
    intro k hk
    have hGint : IntervalIntegrable (fun q : ℝ => G k q) volume (0 : ℝ) h := by
      have h' : ContinuousOn (fun q : ℝ => G k q) (Set.uIcc (0 : ℝ) h) := by
        simpa [uIcc_of_le hhpos.le] using hGcont' k hk
      exact h'.intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval' hGint
      (left_mem_uIcc (a := (0 : ℝ)) (b := h))
    have hprim' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G k q)
        (Set.Icc (0 : ℝ) h) := by
      simpa [uIcc_of_le hhpos.le] using hprim
    have hcs := hprim'.const_smul ((N : ℝ)⁻¹)
    convert hcs using 1
  have hQk_deriv : ∀ k ∈ S,
      HasDerivWithinAt (fun r : ℝ => Qk k r) (((N : ℝ)⁻¹) • G k u)
        (Set.Icc (0 : ℝ) h) u := by
    intro k hk
    have hder := hasDerivWithinAt_intervalIntegral_of_continuousOn (E := Phase →L[ℝ] Pos)
      hhpos.le (hGcont' k hk) hu
    have hcs := hder.const_smul ((N : ℝ)⁻¹)
    convert hcs using 1
  have hPk_deriv : ∀ k ∈ S,
      HasDerivWithinAt (fun r : ℝ => Pk k r) (((h)⁻¹) • Qk k u)
        (Set.Icc (0 : ℝ) h) u := by
    intro k hk
    have hder := hasDerivWithinAt_intervalIntegral_of_continuousOn (E := Phase →L[ℝ] Pos)
      hhpos.le (hQk_cont k hk) hu
    have hcs := hder.const_smul ((h)⁻¹)
    convert hcs using 1
  have hterm : ∀ k ∈ S,
      HasDerivWithinAt
        (fun r : ℝ => JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := b) (h := h) Slim Jlim (B k) r z)
        ((((h)⁻¹) • Qk k u).prod (((N : ℝ)⁻¹) • G k u))
        (Set.Icc (0 : ℝ) h) u := by
    intro k hk
    have hp := hasDerivWithinAt_prod (hPk_deriv k hk) (hQk_deriv k hk)
    simpa [JSummandUpdateLim, Pk, Qk, G, Q] using hp
  have hsum := HasDerivWithinAt.fun_sum hterm
  have hfree := (hasDerivAt_freeScaledCLM h u).hasDerivWithinAt (s := Set.Icc (0 : ℝ) h)
  have hboth := hfree.add hsum
  have hJ : HasDerivWithinAt (fun r : ℝ => Jlim r z)
      (((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
          (0 : Phase →L[ℝ] Pos)) +
        ∑ k ∈ S, ((((h)⁻¹) • Qk k u).prod (((N : ℝ)⁻¹) • G k u)))
      (Set.Icc (0 : ℝ) h) u := by
    refine hboth.congr ?_ ?_
    · intro r hr
      rw [hIntEq r hr z]
      simp [hJsummand r hr]
    · rw [hIntEq u hu z]
      simp [hJsummand u hu]
  let DQ : ι → (Phase →L[ℝ] Pos) := fun k =>
    fderiv ℝ Q (Slim u z - scalePhase b h (B k u))
  have hK : Jlim u z = freeScaledCLM h u +
      ∑ k ∈ S, (Pk k u).prod (Qk k u) := by
    rw [hIntEq u hu z, hJsummand u hu]
  have hG : ∀ k ∈ S, G k u = (DQ k).comp (Jlim u z) := fun k hk => rfl
  have hdeq := scaled_var_deriv_eq_clean (ι := ι) (S := S) (N := N) (h := h)
    u (Jlim u z) DQ (fun k => G k u) (fun k => Pk k u) (fun k => Qk k u) hK hG
  convert hJ using 1
  exact hdeq.symm


end RieszChaos
