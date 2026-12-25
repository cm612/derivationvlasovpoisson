module
public import RepulsiveChaos.Stress.Rest.Removable.GatedDefs

/-!
# Part I of the R3 split (nominal form): smoothness of one bump and of the sub-sums, and the `Packed` interface

RS1 `bumpIn_contDiff`, RS2 `velDerivs_contDiff` (`velGrad` is `C²`, `velHess` is `C¹` for `g` of class `C³`).
Source: `harness/blueprint/lean/RemovableSplit.lean`, Part I.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical

/-- The derivative of the slice map `v ↦ (t, (z₁, v))` (a constant linear map). -/
noncomputable def velL3 : Pos →L[ℝ] (ℝ × Phase) :=
  (0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))

/-- The gradient in `v` as a vector field on `ℝ × Phase`: `velGrad g t z = velVec g (t,z)`. -/
noncomputable def velVec (g : ℝ × Phase → ℝ) (q : ℝ × Phase) : Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ g q).comp velL3)

omit [RepulsiveChaos.ProfileFamily] in
/-- (RS1) One bump in free coordinates is `C³` jointly in `(t,z)` (composition of `β` with the affine map `freeCoordinate Tn`). -/
theorem bumpIn_contDiff (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (hβ : ContDiff ℝ 3 β) :
    ContDiff ℝ 3 (bumpIn Tn c β) := by
  have hf : ContDiff ℝ 3 (fun q : ℝ × Phase => freeCoordinate Tn q.1 q.2 - c) := by
    unfold freeCoordinate
    fun_prop
  exact hβ.comp hf

omit [RepulsiveChaos.ProfileFamily] in
/-- The slice derivative formula: `fderiv (v ↦ g (t,(z₁,v))) z₂ w = fderiv g (t,(z₁,z₂)) (0,(0,w))`. -/
theorem fderiv_slice_eq {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 3 g) (t : ℝ) (z : Phase) (w : Pos) :
    fderiv ℝ (fun v : Pos => g (t, (z.1, v))) z.2 w = fderiv ℝ g (t, z) (0, (0, w)) := by
  have hφ : HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase)) velL3 z.2 :=
    (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hdiff : DifferentiableAt ℝ g (t, (z.1, z.2)) := (hg.differentiable (by norm_num)) _
  have hc : HasFDerivAt (fun v : Pos => g (t, (z.1, v))) ((fderiv ℝ g (t, z)).comp velL3) z.2 :=
    hdiff.hasFDerivAt.comp z.2 hφ
  have hc' := hc.fderiv
  rw [hc']
  simp [velL3]

omit [RepulsiveChaos.ProfileFamily] in
/-- `velGrad` is `velVec` (the vector field of the gradient). -/
theorem velGrad_eq_velVec (g : ℝ × Phase → ℝ) (hg : ContDiff ℝ 3 g) (t : ℝ) (z : Phase) :
    velGrad g t z = velVec g (t, z) := by
  unfold velGrad gradient velVec
  congr 1
  exact ContinuousLinearMap.ext fun w => fderiv_slice_eq hg t z w

omit [RepulsiveChaos.ProfileFamily] in
/-- (RS2) For `g` of class `C³` in `(t,z)`: `velGrad` is `C²` and `velHess` is `C¹` jointly (needed for `pair_split_pointwise`, which asks `C¹` of both). -/
theorem velDerivs_contDiff {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 2 (fun z : ℝ × Phase => velGrad g z.1 z.2) ∧
    ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) := by
  have hd2 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (m := 2) (by norm_num)
  have hM : ContDiff ℝ 2 (fun q : ℝ × Phase => (fderiv ℝ g q).comp velL3) :=
    ContDiff.clm_comp hd2 contDiff_const
  have hVec : ContDiff ℝ 2 (velVec g) :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff.comp hM
  have hgrad : (fun z : ℝ × Phase => velGrad g z.1 z.2) = velVec g :=
    funext fun z => velGrad_eq_velVec g hg z.1 z.2
  have hd1 : ContDiff ℝ 1 (fderiv ℝ (velVec g)) := hVec.fderiv_right (m := 1) (by norm_num)
  have hHess : ∀ (t : ℝ) (z : Phase), velHess g t z = (fderiv ℝ (velVec g) (t, z)).comp velL3 := by
    intro t z
    unfold velHess
    have hfun : (fun v : Pos => velGrad g t (z.1, v)) = fun v => velVec g (t, (z.1, v)) :=
      funext fun v => velGrad_eq_velVec g hg t (z.1, v)
    rw [hfun]
    have hφ : HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase)) velL3 z.2 :=
      (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
    have hdiff : DifferentiableAt ℝ (velVec g) (t, (z.1, z.2)) := (hVec.differentiable (by norm_num)) _
    have hc := HasFDerivAt.comp z.2 hdiff.hasFDerivAt hφ
    exact hc.fderiv
  have hHfun : (fun z : ℝ × Phase => velHess g z.1 z.2) =
      fun z => (fderiv ℝ (velVec g) z).comp velL3 :=
    funext fun z => hHess z.1 z.2
  refine ⟨?_, ?_⟩
  · rw [hgrad]; exact hVec
  · rw [hHfun]
    exact hd1.clm_comp contDiff_const

/-- (RS3) Pointwise form of the chain rule on the slice: `‖D_v²(β(free - c))(t,z)‖ ≤ ‖D²β(free(Tn,t,z) - c)‖`, since `‖sliceM‖ ≤ 1`. -/
theorem velHess_bumpIn_le (Tn : ℝ) (β : Phase → ℝ) (hβ : ContDiff ℝ 3 β) (c : Phase) {t : ℝ}
    (hTn : 1 ≤ Tn) (ht0 : 0 ≤ t) (htT : t ≤ Tn) (z : Phase) :
    ‖velHess (bumpIn Tn c β) t z‖ ≤ ‖iteratedFDeriv ℝ 2 β (freeCoordinate Tn t z - c)‖ := by
  obtain ⟨z1, z2⟩ := z
  rw [norm_velHess_eq]
  show ‖iteratedFDeriv ℝ 2 (fun v : Pos => bumpIn Tn c β (t, (z1, v))) z2‖ ≤ _
  have hfun : (fun v : Pos => bumpIn Tn c β (t, (z1, v))) =
      fun v => β (sliceM Tn t v + sliceOff Tn z1 c) := by
    funext v
    unfold bumpIn
    rw [freeCoord_sub_eq_affine]
    rfl
  rw [hfun]
  have key := affine_iter_pointwise β hβ (sliceM Tn t) (sliceOff Tn z1 c) 2 (by norm_num) z2
  have hw : sliceM Tn t z2 + sliceOff Tn z1 c = freeCoordinate Tn t (z1, z2) - c := by
    rw [freeCoord_sub_eq_affine]
    rfl
  rw [hw] at key
  refine key.trans ?_
  have hL : ‖sliceM Tn t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (sliceM_norm_le Tn t hTn ht0 htT)
  calc ‖sliceM Tn t‖ ^ 2 * ‖iteratedFDeriv ℝ 2 β (freeCoordinate Tn t (z1, z2) - c)‖
      ≤ 1 * ‖iteratedFDeriv ℝ 2 β (freeCoordinate Tn t (z1, z2) - c)‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _


/-- Congruence of `velGrad` at one time. -/
theorem velGrad_congr_slice (g g' : ℝ × Phase → ℝ) (τ : ℝ) (z : Phase)
    (h : ∀ w : Phase, g (τ, w) = g' (τ, w)) : velGrad g τ z = velGrad g' τ z := by
  unfold velGrad
  congr 1
  funext v
  exact h (z.1, v)

/-- The gate `R` is the indicator of `S` on `(-1, Tn + 1)`. -/
theorem subSum_gate_filter {m : ℕ} (Tn : ℝ) (S : Finset (Fin m)) (R : Fin m → ℝ)
    (hR : ∀ k, R k = if k ∈ S then Tn + 1 else -1) (s : ℝ) (hs1 : -1 < s) (hs2 : s < Tn + 1) :
    Finset.univ.filter (fun k => s < R k) = S := by
  ext k
  rw [Finset.mem_filter, hR k]
  split_ifs with hk
  · exact ⟨fun _ => hk, fun _ => ⟨Finset.mem_univ k, hs2⟩⟩
  · exact ⟨fun h => absurd h.2 (not_lt.2 hs1.le), fun h => absurd h hk⟩

/-- On `(-1, Tn + 1)` the sub-sum of `S` is the gated sum with the gate `R`. -/
theorem subSum_eq_gate {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ) (S : Finset (Fin m))
    (R : Fin m → ℝ) (hR : ∀ k, R k = if k ∈ S then Tn + 1 else -1) (s : ℝ) (hs1 : -1 < s)
    (hs2 : s < Tn + 1) (w : Phase) :
    subSum Tn c β S (s, w) = gateSum Tn c R β (s, w) := by
  unfold subSum gateSum
  show ∑ α ∈ S, β α (freeCoordinate Tn s w - c α) =
    ∑ k, if s < R k then β k (freeCoordinate Tn s w - c k) else 0
  rw [← Finset.sum_filter, subSum_gate_filter Tn S R hR s hs1 hs2]

/-- (RS4) Score of a sub-sum: from the active-label bound `hA` to `StressScore p (14 A)`. -/
theorem subSum_score {m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (A : ℝ) (S : Finset (Fin m)) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (hTn : 1 ≤ Tn) (hpT : p.T ≤ Tn)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase, ∑ α ∈ S, ‖iteratedFDeriv ℝ i (β α) (w - c α)‖ ≤ A) :
    StressScore p (14 * A) (subSum Tn c β S) := by
  have hsmooth : ContDiff ℝ 3 (subSum Tn c β S) := by
    unfold subSum
    exact ContDiff.sum (fun α _ => bumpIn_contDiff Tn (c α) (β α) (hβ α))
  obtain ⟨hG2, hH1⟩ := velDerivs_contDiff hsmooth
  refine ⟨hsmooth.of_le (by norm_num), hG2.of_le (by norm_num), hH1, ?_⟩
  intro t ht z
  obtain ⟨R, hR⟩ : ∃ R : Fin m → ℝ, ∀ k, R k = if k ∈ S then Tn + 1 else -1 :=
    ⟨fun k => if k ∈ S then Tn + 1 else -1, fun k => rfl⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ p.T := ht.2
  have hgate_ne : ∀ k, t ≠ R k := by
    intro k
    rw [hR k]
    split_ifs
    · exact ne_of_lt (by linarith)
    · exact ne_of_gt (by linarith)
  have hA' : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ Finset.univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (β k) (w - c k)‖ ≤ A := by
    intro i hi w
    rw [subSum_gate_filter Tn S R hR t (by linarith) (by linarith)]
    exact hA i hi w
  have hslice := slice_half Tn t c R β hβ hTn ht0 (htT.trans hpT) hgate_ne A hA' z
  have hw : ∀ w : Phase, subSum Tn c β S (t, w) = gateSum Tn c R β (t, w) :=
    fun w => subSum_eq_gate Tn c β S R hR t (by linarith) (by linarith) w
  have e1 : velHess (subSum Tn c β S) t z = velHess (gateSum Tn c R β) t z :=
    velHess_congr_slice _ _ t z hw
  have e2 : (fun v : Pos => velHess (subSum Tn c β S) t (z.1, v)) =
      fun v => velHess (gateSum Tn c R β) t (z.1, v) :=
    funext fun v => velHess_congr_slice _ _ t (z.1, v) hw
  have e3 : (fun x : Pos => velGrad (subSum Tn c β S) t (x, z.2)) =
      fun x => velGrad (gateSum Tn c R β) t (x, z.2) :=
    funext fun x => velGrad_congr_slice _ _ t (x, z.2) hw
  have hI : ∀ᶠ y : ℝ × Phase in nhds (t, z), y.1 ∈ Ioo (-1 : ℝ) (Tn + 1) :=
    (continuous_fst.tendsto (t, z)).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hev : (fun y : ℝ × Phase => velHess (subSum Tn c β S) y.1 y.2) =ᶠ[nhds (t, z)]
      (fun y : ℝ × Phase => velHess (gateSum Tn c R β) y.1 y.2) := by
    filter_upwards [hI] with y hy
    exact velHess_congr_slice _ _ y.1 y.2
      (fun w => subSum_eq_gate Tn c β S R hR y.1 hy.1 hy.2 w)
  have e4 := hev.fderiv_eq (𝕜 := ℝ)
  rw [e1, e2, e3, e4]
  have hmono := mul_le_mul_of_nonneg_right (show (1 + p.T) ≤ (1 + Tn) by linarith)
    (add_nonneg (norm_nonneg (fderiv ℝ (fun x => velGrad (gateSum Tn c R β) t (x, z.2)) z.1))
      (norm_nonneg (fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum Tn c R β) y.1 y.2) (t, z)
        (1, (z.2, 0)))))
  linarith [hslice, hmono]

/-- A far-away bump has vanishing derivatives (it is locally zero there). -/
theorem bump_iter_far_zero (β : Phase → ℝ) (hfar : ∀ w : Phase, 20 < phaseEuclideanNorm w → β w = 0)
    (w : Phase) (hw : 20 < phaseEuclideanNorm w) (n : ℕ) : iteratedFDeriv ℝ n β w = 0 := by
  have hc : Continuous phaseEuclideanNorm := by
    unfold phaseEuclideanNorm
    fun_prop
  have hev : β =ᶠ[nhds w] (fun _ => (0 : ℝ)) := by
    filter_upwards [(hc.tendsto w).eventually (lt_mem_nhds hw)] with y hy
    exact hfar y hy
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  simp

/-- The lower bound of `positiveBump` on the ball of radius `20`. -/
theorem positiveBump_lower (w : Phase) (h : phaseEuclideanNorm w ≤ 20) :
    Real.exp (-Real.sqrt 401) ≤ positiveBump w := by
  unfold positiveBump
  apply Real.exp_le_exp.2
  have h0 : 0 ≤ phaseEuclideanNorm w := Real.sqrt_nonneg _
  have hsq : (phaseEuclideanNorm w) ^ 2 ≤ 400 := by nlinarith
  have hs : Real.sqrt (1 + (phaseEuclideanNorm w) ^ 2) ≤ Real.sqrt 401 :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- A monotone change of the score constant. -/
theorem stressScore_mono {p : StressParams} {C C' : ℝ} {g : ℝ × Phase → ℝ} (h : StressScore p C g)
    (hCC : C ≤ C') : StressScore p C' g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, fun t ht z => (h4 t ht z).trans hCC⟩

/-- (RS5) `Packed` for the test bumps: `A = C (1+Cb)`, `Jc = C Cb`, with `C = e^{√401} + 14 (4·21+1)^6`. -/
theorem packed_test : ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Tn Cb : ℝ) (b : RemovableBumps),
    p.T ≤ Tn → 1 ≤ Tn → 0 ≤ Cb → b.Valid p Cb →
    Packed p Tn b.center b.bump (C * (1 + Cb)) (C * Cb) := by
  refine ⟨Real.exp (Real.sqrt 401) + 14 * (4 * 21 + 1) ^ 6, by positivity, ?_⟩
  intro p Tn Cb b hpT hTn hCb hVal
  have hsep := hVal.2.2.1
  have hh : ∀ k, ContDiff ℝ 3 (b.bump k) := fun k => (hVal.2.2.2 k).1
  have hfar : ∀ k, ∀ w : Phase, 20 < phaseEuclideanNorm w → b.bump k w = 0 :=
    fun k => (hVal.2.2.2 k).2.1
  have hbd : ∀ k, ∀ w : Phase, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (b.bump k) w‖ ≤ Cb :=
    fun k w j hj => (hVal.2.2.2 k).2.2 w j hj
  have hK : (0:ℝ) ≤ (4 * 21 + 1) ^ 6 := by norm_num
  have hE : (0:ℝ) < Real.exp (Real.sqrt 401) := Real.exp_pos _
  refine ⟨hh, fun S => ?_, fun α t ht z => ?_⟩
  · have hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
        ∑ α ∈ S, ‖iteratedFDeriv ℝ i (b.bump α) (w - b.center α)‖ ≤ (4 * 21 + 1) ^ 6 * Cb := by
      intro i hi w
      have h1 := sum_iter_active_le S b.bump Cb hfar (fun k j hj w' => hbd k w' j hj)
        (fun k => w - b.center k) i hi
      have h2 := card_active_le b.center hsep S w
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hCb)
    have hsc := subSum_score p Tn b.center b.bump ((4 * 21 + 1) ^ 6 * Cb) S hh hTn hpT hA
    refine stressScore_mono hsc ?_
    nlinarith [mul_nonneg hE.le hCb, mul_nonneg hK hCb]
  · have hV := velHess_bumpIn_le Tn (b.bump α) (hh α) (b.center α) hTn ht.1 (ht.2.trans hpT) z
    refine hV.trans ?_
    by_cases hfz : 20 < phaseEuclideanNorm (freeCoordinate Tn t z - b.center α)
    · rw [bump_iter_far_zero (b.bump α) (hfar α) _ hfz 2, norm_zero]
      have hp := positiveBump_nonneg' (freeCoordinate Tn t z - b.center α)
      positivity
    · have hlow := positiveBump_lower (freeCoordinate Tn t z - b.center α) (not_lt.1 hfz)
      have hb := hbd α (freeCoordinate Tn t z - b.center α) 2 (by norm_num)
      have hexp : Real.exp (Real.sqrt 401) * Real.exp (-Real.sqrt 401) = 1 := by
        rw [← Real.exp_add]; simp
      have h1 : 1 ≤ Real.exp (Real.sqrt 401) * positiveBump (freeCoordinate Tn t z - b.center α) := by
        calc (1:ℝ) = Real.exp (Real.sqrt 401) * Real.exp (-Real.sqrt 401) := hexp.symm
          _ ≤ Real.exp (Real.sqrt 401) * positiveBump (freeCoordinate Tn t z - b.center α) :=
            mul_le_mul_of_nonneg_left hlow hE.le
      have hp0 : 0 ≤ positiveBump (freeCoordinate Tn t z - b.center α) := positiveBump_nonneg' _
      have hpos : 0 ≤ 14 * (4 * 21 + 1) ^ 6 * Cb * positiveBump (freeCoordinate Tn t z - b.center α) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 hCb, mul_nonneg hCb hp0, hpos]

/-- (RS6) `Packed` for the majorant: `A = Jc = C`, with `C` independent of `Cb`. -/
theorem packed_majorant : ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Tn : ℝ) {m : ℕ} (c : Fin m → Phase),
    (∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (c i - c j)) → p.T ≤ Tn → 1 ≤ Tn →
    Packed p Tn c (fun _ => positiveBump) C C := by
  obtain ⟨Cpk, hCpk, hpack⟩ := bump_packing
  have hsC := sqrtConst_nonneg
  have hK0 : 0 ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 := by
    apply mul_nonneg (by norm_num)
    exact pow_nonneg (mul_nonneg (by norm_num) (by linarith)) 3
  have hKC : 0 ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk := mul_nonneg hK0 hCpk.le
  refine ⟨14 * (6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk) + 6 * (24 * (sqrtConst + 1)) ^ 3 + 1, by linarith, ?_⟩
  intro p Tn m c hsep hpT hTn
  refine ⟨fun _ => positiveBump_contDiff, fun S => ?_, fun α t ht z => ?_⟩
  · have hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
        ∑ α ∈ S, ‖iteratedFDeriv ℝ i positiveBump (w - c α)‖ ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk := by
      intro i hi w
      calc ∑ α ∈ S, ‖iteratedFDeriv ℝ i positiveBump (w - c α)‖
          ≤ ∑ α ∈ S, 6 * (24 * (sqrtConst + 1)) ^ 3 * positiveBump (w - c α) :=
            Finset.sum_le_sum (fun α _ => positiveBump_iter_bound i hi _)
        _ = 6 * (24 * (sqrtConst + 1)) ^ 3 * ∑ α ∈ S, positiveBump (w - c α) := by
            rw [Finset.mul_sum]
        _ ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk :=
            mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun k _ _ => positiveBump_nonneg' _)).trans (hpack m c hsep w)) hK0
    have hsc := subSum_score p Tn c (fun _ => positiveBump) _ S (fun _ => positiveBump_contDiff) hTn hpT hA
    refine stressScore_mono hsc ?_
    linarith
  · have hV := velHess_bumpIn_le Tn positiveBump positiveBump_contDiff (c α) hTn ht.1 (ht.2.trans hpT) z
    refine hV.trans ?_
    have hb := positiveBump_iter_bound 2 (by norm_num) (freeCoordinate Tn t z - c α)
    have hp := positiveBump_nonneg' (freeCoordinate Tn t z - c α)
    have hC : 6 * (24 * (sqrtConst + 1)) ^ 3 ≤ 14 * (6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk) +
        6 * (24 * (sqrtConst + 1)) ^ 3 + 1 := by nlinarith
    exact hb.trans (mul_le_mul_of_nonneg_right hC hp)

end RepulsiveChaos.StressRest
end
