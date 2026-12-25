module

public import RieszChaos.ProofsB.S5.Limit.S5LimitCalc

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

variable {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
variable {γ₁ γ₂ : ℝ → Phase → Phase}

lemma fderiv_scaledPredictionQ_shift_apply
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ)
    (lval b h : ℝ) (B p : Phase) (v : Phase) :
    fderiv ℝ (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B)) p v =
      (h / b) • (fderiv ℝ (fun y : Phase =>
          predictionQ α χ row N lval (position y) (velocity y))
        (b • (p - B).1, (b / h : ℝ) • (p - B).2))
        (b • v.1, (b / h : ℝ) • v.2) := by
  let Qp : Phase → Pos := fun y => predictionQ α χ row N lval (position y) (velocity y)
  let U : Phase →L[ℝ] Phase :=
    (b • ContinuousLinearMap.fst ℝ Pos Pos).prod
      ((b / h : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos)
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Qp := by
    have h := contDiff_predictionQ_fun (α := α) hχ row N lval
    simpa [Qp, position, velocity] using h
  have hshift : HasFDerivAt (fun q : Phase => q - B) (ContinuousLinearMap.id ℝ Phase) p := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (x := p)).add
      (hasFDerivAt_const (𝕜 := ℝ) (x := p) (c := -B))
    have hfun : (fun q : Phase => q - B) = id + fun _ : Phase => -B := by
      funext q; simp [sub_eq_add_neg]
    rw [hfun]
    convert h using 1
    exact (add_zero _).symm
  have hU : HasFDerivAt (fun q : Phase => U q) U p := U.hasFDerivAt
  have hQp : HasFDerivAt Qp (fderiv ℝ Qp (U (p - B))) (U (p - B)) :=
    (hQcd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp1 : HasFDerivAt (fun q : Phase => Qp (U (q - B)))
      ((fderiv ℝ Qp (U (p - B))).comp U) p := by
    have hU' : HasFDerivAt (fun q : Phase => U q) U (p - B) := U.hasFDerivAt
    have h1 : HasFDerivAt (fun q : Phase => U (q - B)) U p := by
      have hcomp := hU'.comp p hshift
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    exact hQp.comp p h1
  have hfun : (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B)) =
      fun q => (h / b) • Qp (U (q - B)) := by
    funext q
    rfl
  have hout : HasFDerivAt (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B))
      ((h / b) • (fderiv ℝ Qp (U (p - B))).comp U) p := by
    rw [hfun]
    have hsc := hcomp1.const_smul (h / b)
    exact hsc
  have hfd := hout.fderiv
  have hv : v = (v.1, v.2) := by rcases v with ⟨x, w⟩; rfl
  rw [hfd]
  simp [U, ContinuousLinearMap.comp_apply, Qp, position, velocity, smul_smul]


lemma hasFDerivAt_scaledSummandUpdate_fst
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ 1)
    {w₂ : Phase} {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ signH row N)
    (hγ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₁ r x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hγ₂cont : ContinuousOn
      (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₂ r w₂)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (z : Phase) :
    HasFDerivAt
      (fun z' : Phase =>
        scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N) γ₁ γ₂ u (z', w₂))
      (((signH row N)⁻¹ • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r,
          (fderiv ℝ (fun q : Phase =>
              scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ q (z, w₂))).comp
            (fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z)).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u,
          (fderiv ℝ (fun q : Phase =>
              scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ q (z, w₂))).comp
            (fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z))) z := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let Q : Phase → Pos := fun q =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q
  have hhpos : 0 < h := signH_pos'' row hN
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp [Q]; exact contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hdfQ : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
  let G : Phase → ℝ → (Phase →L[ℝ] Pos) := fun x q =>
    (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ q (x, w₂))).comp
      (fderiv ℝ (scaledPath b h γ₁ q) x)
  let V : Phase → ℝ → Pos := fun x r =>
    scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r (x, w₂)
  let V' : Phase → ℝ → (Phase →L[ℝ] Pos) := fun x r =>
    (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G x q
  have huIcc : Set.uIoc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h := by
    intro r hr
    rw [Set.uIoc_of_le hu0] at hr
    exact ⟨le_of_lt hr.1, le_trans hr.2 huh⟩
  have huIcc' : Set.uIoc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) u := by
    intro r hr
    rw [Set.uIoc_of_le hu0] at hr
    exact ⟨le_of_lt hr.1, hr.2⟩
  have hV_cont : ∀ x : Phase, ContinuousOn (fun r : ℝ => V x r) (Set.Icc (0 : ℝ) u) := by
    intro x
    have hrelfull : ContinuousOn (fun r : ℝ => scaledRelativePath b h γ₁ γ₂ r (x, w₂))
        (Set.Icc (0 : ℝ) h) := by
      have hsub := (hγ₁cont x).sub hγ₂cont
      convert hsub using 1
      funext r
      simp [scaledRelativePath, scaledPath, b, h]
    have hfull : ContinuousOn (fun r : ℝ =>
        scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r (x, w₂)) (Set.Icc (0 : ℝ) h) :=
      continuousOn_scaledVelocitySummand hχ hN hbpos hhpos hrelfull
    exact hfull.mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (V x)
      (volume.restrict (Ι (0 : ℝ) u)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hcont := (hV_cont x).mono huIcc'
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (V z) volume (0 : ℝ) u := by
    have hcont' : ContinuousOn (fun r : ℝ => V z r) (Set.uIcc (0 : ℝ) u) := by
      rw [uIcc_of_le hu0]
      exact hV_cont z
    exact hcont'.intervalIntegrable
  have hGz_cont : ContinuousOn (fun q : ℝ => G z q) (Set.Icc (0 : ℝ) h) := by
    have hrel : ContinuousOn (fun r : ℝ => scaledRelativePath b h γ₁ γ₂ r (z, w₂))
        (Set.Icc (0 : ℝ) h) := by
      have hsub := (hγ₁cont z).sub hγ₂cont
      convert hsub using 1
      funext r
      simp [scaledRelativePath, scaledPath, b, h]
    exact (hdfQ.comp_continuousOn hrel).clm_comp (hJ₁cont z)
  have hV'z_cont : ContinuousOn (fun r : ℝ => V' z r) (Set.Icc (0 : ℝ) h) := by
    have hGint : IntervalIntegrable (fun q : ℝ => G z q) volume (0 : ℝ) h := by
      have h' : ContinuousOn (fun q : ℝ => G z q) (Set.uIcc (0 : ℝ) h) := by
        rwa [uIcc_of_le hhpos.le]
      exact h'.intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval' hGint
      (left_mem_uIcc (a := (0 : ℝ)) (b := h))
    have hprim' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G z q)
        (Set.Icc (0 : ℝ) h) := by
      rwa [uIcc_of_le hhpos.le] at hprim
    exact hprim'.const_smul ((N : ℝ)⁻¹)
  have hF'_meas : AEStronglyMeasurable (V' z)
      (volume.restrict (Ι (0 : ℝ) u)) := by
    have hcont := hV'z_cont.mono huIcc
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  let Mbar0 : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hMbar0 : 0 ≤ Mbar0 := by
    dsimp [Mbar0]
    have h1 : (0 : ℝ) ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hlpos.le _
    positivity
  let bound : ℝ → ℝ := fun _ => (N : ℝ)⁻¹ * (h * (hQ.C 1 * h * Mbar0 * h₁.D 1))
  have h_bound' : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), ∀ x : Phase,
      ‖V' x r‖ ≤ bound r := by
    have hmem : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), r ∈ Set.Icc (0 : ℝ) h := by
      have hset : (Ι (0 : ℝ) u) = Set.uIoc (0 : ℝ) u := rfl
      rw [hset]
      exact ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => huIcc hr)
    filter_upwards [hmem] with r hr x
    have hfe := fderiv_scaledVelocitySummand_fst_eq (γ₂ := γ₂)
      hχ hrow hd hN hlval hlh hQ h₁ hr.1 hr.2 hγ₁cont hγ₂cont hJ₁cont x
    have hb := norm_fderiv_scaledVelocitySummand_fst_le (γ₂ := γ₂)
      hχ hrow hd hN hlval hlh hQ h₁ hr.1 hr.2 hγ₁cont hγ₂cont hJ₁cont x
    have hV'eq : V' x r = fderiv ℝ (fun z' : Phase =>
        scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r (z', w₂)) x := by
      simpa [V', G, Q, b, h] using hfe.symm
    rw [hV'eq]
    have hfactor : 0 ≤ hQ.C 1 * h * Mbar0 * h₁.D 1 := by
      have hC : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
      have hD : 0 ≤ h₁.D 1 := h₁.D_nonneg 1
      positivity
    have hle : r * (hQ.C 1 * h * Mbar0 * h₁.D 1) ≤
        h * (hQ.C 1 * h * Mbar0 * h₁.D 1) :=
      mul_le_mul_of_nonneg_right hr.2 hfactor
    calc ‖fderiv ℝ (fun z' : Phase =>
          scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r (z', w₂)) x‖
        ≤ (N : ℝ)⁻¹ * (r * (hQ.C 1 * h * Mbar0 * h₁.D 1)) := by
          simpa [b, h, Mbar0] using hb
      _ ≤ (N : ℝ)⁻¹ * (h * (hQ.C 1 * h * Mbar0 * h₁.D 1)) := by
          exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = bound r := by dsimp [bound]
  have hbound_int : IntervalIntegrable bound volume (0 : ℝ) u := intervalIntegrable_const
  have h_diff : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), ∀ x : Phase,
      HasFDerivAt (fun x' : Phase => V x' r) (V' x r) x := by
    have hmem : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), r ∈ Set.Icc (0 : ℝ) h := by
      have hset : (Ι (0 : ℝ) u) = Set.uIoc (0 : ℝ) u := rfl
      rw [hset]
      exact ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => huIcc hr)
    filter_upwards [hmem] with r hr x
    have hdiffF := hasFDerivAt_scaledVelocitySummand_fst (γ₁ := γ₁) (γ₂ := γ₂)
      hχ hrow hd hN hlval hlh hQ h₁ hr.1 hr.2 hγ₁cont hγ₂cont hJ₁cont x
    simpa [V, V', G, Q, b, h] using hdiffF
  have h_bound'' : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), ∀ x ∈ (Set.univ : Set Phase),
      ‖V' x r‖ ≤ bound r := by
    filter_upwards [h_bound'] with r hr x hx; exact hr x
  have h_diff' : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), ∀ x ∈ (Set.univ : Set Phase),
      HasFDerivAt (fun x' : Phase => V x' r) (V' x r) x := by
    filter_upwards [h_diff] with r hr x hx; exact hr x
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (s := Set.univ) (a := (0 : ℝ)) (b := u)
    (F := V) (F' := V') (x₀ := z) (bound := bound)
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound'' hbound_int h_diff'
  have hpos0 := hint.const_smul ((h : ℝ)⁻¹)
  have hpos : HasFDerivAt
      (fun z' : Phase => (h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, V z' r)
      ((h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, V' z r) z :=
    hpos0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => by simp)
  have hvel : HasFDerivAt (fun z' : Phase => V z' u) (V' z u) z := by
    have hvelF := hasFDerivAt_scaledVelocitySummand_fst (γ₁ := γ₁) (γ₂ := γ₂)
      hχ hrow hd hN hlval hlh hQ h₁ hu0 huh hγ₁cont hγ₂cont hJ₁cont z
    simpa [V, V', G, Q, b, h] using hvelF
  have hprod := hpos.prodMk hvel
  have hfun : (fun z' : Phase =>
      ((h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, V z' r, V z' u)) =
      (fun z' : Phase =>
        scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N) γ₁ γ₂ u (z', w₂)) := by
    funext z'
    simp [scaledSummandUpdate, V, b, h]
  rw [hfun] at hprod
  convert hprod using 1


variable {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
variable {γ₁ γ₂ : ℝ → Phase → Phase}


lemma divSecond_scaledPredictionQ_comp_sub_zero
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ)
    (lval b h : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) (B p : Phase) :
    divSecond (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B)) p = 0 := by
  let Qp : Phase → Pos := fun y => predictionQ α χ row N lval (position y) (velocity y)
  let Y : Pos := b • (p - B).1
  let W : Pos := (b / h : ℝ) • (p - B).2
  have hterm : ∀ i : Fin 3,
      ((fderiv ℝ (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B)) p)
        ((0 : Pos), sureBasis i)) i =
      (fderiv ℝ Qp (Y, W) ((0 : Pos), sureBasis i)) i := by
    intro i
    rw [fderiv_scaledPredictionQ_shift_apply hχ row N lval b h B p ((0 : Pos), sureBasis i)]
    simp only [Prod.fst_zero, Prod.snd_zero, smul_zero]
    change ((h / b) • (fderiv ℝ Qp (Y, W)) ((0 : Pos), (b / h : ℝ) • sureBasis i)).ofLp i =
      ((fderiv ℝ Qp (Y, W)) ((0 : Pos), sureBasis i)).ofLp i
    have hlin : (fderiv ℝ Qp (Y, W)) ((0 : Pos), (b / h : ℝ) • sureBasis i) =
        (b / h : ℝ) • (fderiv ℝ Qp (Y, W)) ((0 : Pos), sureBasis i) := by
      have := map_smul (fderiv ℝ Qp (Y, W)) (b / h : ℝ) ((0 : Pos), sureBasis i)
      simpa using this
    rw [hlin]
    have hscalar : (h / b) * (b / h) = 1 := by field_simp [hb, hh]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hscalar, one_mul]
  unfold divSecond
  have hsum : (∑ i : Fin 3,
      ((fderiv ℝ (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B)) p)
        ((0 : Pos), sureBasis i)) i) =
      ∑ i : Fin 3, ((fderiv ℝ Qp (Y, W)) ((0 : Pos), sureBasis i)) i :=
    Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum]
  have h0 := predictionQ_div_velocity_zero (α := α) hχ row N lval Y W
  simpa [divSecond, Qp, position, velocity, Y, W] using h0


lemma divSecond_scaledSumForce_zero {ι : Type*} (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N)
    (lval b h : ℝ) (hlpos : 0 < lval) (hb : b ≠ 0) (hh : h ≠ 0)
    (B : ι → Phase) (p : Phase) :
    divSecond (fun q : Phase => ∑ k ∈ S, ((N : ℝ)⁻¹) •
      scaledPredictionQ α χ row N lval b h (q - B k)) p = 0 := by
  have hQcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => scaledPredictionQ α χ row N lval b h q) :=
    contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hshiftcd : ∀ k : ι, ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => scaledPredictionQ α χ row N lval b h (q - B k)) := by
    intro k
    exact hQcd.comp (contDiff_id.sub contDiff_const)
  have hdiff : ∀ k ∈ S, DifferentiableAt ℝ (fun q : Phase =>
      ((N : ℝ)⁻¹) • scaledPredictionQ α χ row N lval b h (q - B k)) p := by
    intro k hk
    exact ((hshiftcd k).contDiffAt.differentiableAt (by simp)).const_smul ((N : ℝ)⁻¹)
  rw [divSecond_sum S _ p hdiff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hd0 : DifferentiableAt ℝ (fun q : Phase =>
      scaledPredictionQ α χ row N lval b h (q - B k)) p :=
    (hshiftcd k).contDiffAt.differentiableAt (by simp)
  rw [divSecond_const_smul hd0 ((N : ℝ)⁻¹)]
  rw [divSecond_scaledPredictionQ_comp_sub_zero hχ row N lval b h hb hh (B k) p]
  simp


end RieszChaos
