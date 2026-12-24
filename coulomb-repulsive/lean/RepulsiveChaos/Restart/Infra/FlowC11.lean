module
public import RepulsiveChaos.Restart.Infra.FieldBounds
public import RepulsiveChaos.Likelihood.Outer.Regularity
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter
open scoped Topology

/-- Second-order Taylor bound for a map with `M`-Lipschitz derivative (mean value inequality for
`G - DG(x)` on the ball of radius `‖y - x‖`). -/
lemma taylor_of_lip_fderiv {G : Pos → Pos} {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ y, DifferentiableAt ℝ G y)
    (hL : ∀ y z : Pos, ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ M * ‖y - z‖) (x y : Pos) :
    ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ M * ‖y - x‖ * ‖y - x‖ := by
  have hb : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ M * ‖y - x‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hL z x).trans (mul_le_mul_of_nonneg_left hz hM0)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le' (f := G) (C := M * ‖y - x‖)
    (s := Metric.closedBall x ‖y - x‖) (x := x) (y := y) (φ := fderiv ℝ G x)
    (fun z _ => hd z) hb (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])

/-- The structure of the derivative of a Vlasov field `z ↦ (z.2, G t z.1)`. -/
lemma vlasov_fderiv_apply (G : ℝ → Pos → Pos) (t : ℝ) (z h : Phase)
    (hG : DifferentiableAt ℝ (G t) z.1) :
    fderiv ℝ (vlasovField G t) z h = (h.2, fderiv ℝ (G t) z.1 h.1) := by
  have hd : HasFDerivAt (vlasovField G t)
      ((ContinuousLinearMap.snd ℝ Pos Pos).prod
        ((fderiv ℝ (G t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z := by
    have h1 : HasFDerivAt (fun p : Phase => p.2) (ContinuousLinearMap.snd ℝ Pos Pos) z :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt
    have h2 : HasFDerivAt (fun p : Phase => G t p.1)
        ((fderiv ℝ (G t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) z :=
      hG.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt
    exact h1.prodMk h2
  rw [hd.fderiv, ContinuousLinearMap.prod_apply]
  rfl

/-- Mean value inequality for a function with derivative `V` bounded by `A` on `uIcc t u`. -/
lemma norm_sub_le_of_deriv_bound {Y V : ℝ → Pos} {t u r A : ℝ}
    (hY : ∀ s ∈ uIcc t u, HasDerivAt Y (V s) s) (hV : ∀ s ∈ uIcc t u, ‖V s‖ ≤ A)
    (hr : r ∈ uIcc t u) : ‖Y r - Y t‖ ≤ A * |r - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Y) (f' := V)
    (s := uIcc t u) (x := t) (y := r) (C := A) (fun s hs => (hY s hs).hasDerivWithinAt) hV
    (convex_uIcc t u) left_mem_uIcc hr
  simpa [Real.norm_eq_abs] using h

/-- A vector `(a, 0)` has norm `‖a‖`. -/
lemma norm_pair_zero_le (a : Pos) : ‖((a, 0) : Phase)‖ ≤ ‖a‖ := by
  simp [Prod.norm_def]

/-- Abstract `C^{1,1}` estimates along a global flow `ψ` of `vlasovField G`. Only the times
`r ∈ uIcc t u` are constrained: `G r` is differentiable and `DG r` is `M`-Lipschitz there. -/
theorem flow_C11_abstract {G : ℝ → Pos → Pos} {ψ : ℝ → ℝ → Phase → Phase} {K : NNReal} {M : ℝ}
    (hFc : Continuous (Function.uncurry (vlasovField G)))
    (hFd : ∀ t, Differentiable ℝ (vlasovField G t))
    (hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (vlasovField G t) x‖ ≤ K)
    (hψ : IsTimeDepFlow (vlasovField G) ψ) (hM0 : 0 ≤ M) (hK1 : 1 ≤ (K : ℝ))
    {t u : ℝ} (hut : |u - t| ≤ 1)
    (hGd : ∀ r ∈ uIcc t u, ∀ y : Pos, DifferentiableAt ℝ (G r) y)
    (hGL : ∀ r ∈ uIcc t u, ∀ y z : Pos, ‖fderiv ℝ (G r) y - fderiv ℝ (G r) z‖ ≤ M * ‖y - z‖) :
    (∀ z, DifferentiableAt ℝ (ψ u t) z) ∧
    (∀ z e : Phase, ‖(fderiv ℝ (ψ u t) z e).1‖ ≤
        (1 + Real.exp (K:ℝ)) * ‖e.1‖ + Real.exp (K:ℝ) * |u - t| * ‖e.2‖ ∧
      ‖(fderiv ℝ (ψ u t) z e).2‖ ≤ Real.exp (K:ℝ) * ‖e‖) ∧
    (∀ z h : Phase, ‖ψ u t (z + h) - ψ u t z - fderiv ℝ (ψ u t) z h‖ ≤
        M * (1 + Real.exp (K:ℝ)) ^ 2 * Real.exp (K:ℝ) * (‖h.1‖ + |u - t| * ‖h.2‖) ^ 2) := by
  set E0 : ℝ := Real.exp (K:ℝ) with hE0
  have hE1 : 1 ≤ E0 := Real.one_le_exp (NNReal.coe_nonneg K)
  have hLip : ∀ s, LipschitzWith K (vlasovField G s) := fun s =>
    lipschitzWith_of_fderiv_bound_of_differentiable hFd hK s
  -- variation of the flow in the initial point
  have hvar : ∀ z : Phase, ∃ D : ℝ → Phase →L[ℝ] Phase, D t = ContinuousLinearMap.id ℝ Phase ∧
      (∀ r, HasDerivAt D ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r)) r) ∧
      ∀ r, HasFDerivAt (ψ r t) (D r) z := fun z =>
    flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hK hψ t z
  have hnorm : ∀ r z, ‖fderiv ℝ (ψ r t) z‖ ≤ Real.exp (K * |r - t|) :=
    fun r z => norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hψ r t z
  have hs1 : ∀ s ∈ uIcc t u, |s - t| ≤ 1 := fun s hs =>
    (Set.abs_sub_left_of_mem_uIcc hs).trans hut
  have hE_le : ∀ s ∈ uIcc t u, Real.exp (K * |s - t|) ≤ E0 := by
    intro s hs
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (hs1 s hs) (NNReal.coe_nonneg K)
    linarith
  have hEn : ∀ e : Phase, ‖e‖ ≤ ‖e.1‖ + ‖e.2‖ := fun e => by
    rw [Prod.norm_def]
    exact max_le (by linarith [norm_nonneg e.2]) (by linarith [norm_nonneg e.1])
  -- the derivative of a fixed vector along the variation
  have hDe : ∀ (D : ℝ → Phase →L[ℝ] Phase) (L : Phase →L[ℝ] Phase) (e : Phase) (s : ℝ),
      HasDerivAt D L s → HasDerivAt (fun r => D r e) (L e) s := by
    intro D L e s hD
    simpa using hD.clm_apply (hasDerivAt_const s e)
  -- the position part of a variation: `Y = (D · e).1`, `Y' = (D · e).2`
  have hlin_pos : ∀ z (e : Phase), ‖(fderiv ℝ (ψ u t) z e).1‖ ≤
      (1 + E0) * ‖e.1‖ + E0 * |u - t| * ‖e.2‖ := by
    intro z e
    obtain ⟨D, hD0, hD, hH⟩ := hvar z
    have hfd : ∀ r, fderiv ℝ (ψ r t) z = D r := fun r => (hH r).fderiv
    rw [hfd u]
    have hY : ∀ s ∈ uIcc t u, HasDerivAt (fun r => (D r e).1) ((D s e).2) s := by
      intro s hs
      have h1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
        (hDe D _ e s (hD s))
      have hfst : ((fderiv ℝ (vlasovField G s) (ψ s t z)).comp (D s) e).1 = (D s e).2 := by
        rw [ContinuousLinearMap.comp_apply,
          vlasov_fderiv_apply G s (ψ s t z) (D s e) (hGd s hs _)]
      exact h1.congr_deriv hfst
    have hV : ∀ s ∈ uIcc t u, ‖(D s e).2‖ ≤ E0 * ‖e‖ := by
      intro s hs
      have hn : ‖D s e‖ ≤ Real.exp (K * |s - t|) * ‖e‖ := by
        have h1 := hnorm s z
        rw [hfd s] at h1
        exact ((D s).le_opNorm e).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      exact (norm_snd_le _).trans (hn.trans (mul_le_mul_of_nonneg_right (hE_le s hs) (norm_nonneg _)))
    have hb := norm_sub_le_of_deriv_bound (r := u) (A := E0 * ‖e‖) hY hV right_mem_uIcc
    have hDt : (D t e) = e := by rw [hD0]; rfl
    simp only [hDt] at hb
    have hn := hEn e
    have hu0 := abs_nonneg (u - t)
    have hE0n : 0 ≤ E0 := by linarith
    have h2 : E0 * ‖e‖ * |u - t| ≤ E0 * (‖e.1‖ + ‖e.2‖) * |u - t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hE0n) hu0
    have h3 : E0 * ‖e.1‖ * |u - t| ≤ E0 * ‖e.1‖ := by
      have := mul_le_mul_of_nonneg_left hut (mul_nonneg hE0n (norm_nonneg e.1))
      linarith
    have h4 : ‖(D u e).1‖ ≤ ‖e.1‖ + E0 * ‖e‖ * |u - t| := by
      have := norm_sub_norm_le (D u e).1 e.1
      linarith [norm_sub_le (D u e).1 e.1]
    nlinarith [norm_nonneg e.1, norm_nonneg e.2, mul_nonneg hE0n (norm_nonneg e.2), hu0]
  -- the velocity part
  have hvel : ∀ z (e : Phase), ‖(fderiv ℝ (ψ u t) z e).2‖ ≤ E0 * ‖e‖ := by
    intro z e
    obtain ⟨D, hD0, hD, hH⟩ := hvar z
    have h1 := hnorm u z
    rw [(hH u).fderiv] at h1
    rw [(hH u).fderiv]
    have hn : ‖D u e‖ ≤ E0 * ‖e‖ :=
      ((D u).le_opNorm e).trans (mul_le_mul_of_nonneg_right
        (h1.trans (hE_le u right_mem_uIcc)) (norm_nonneg _))
    exact (norm_snd_le _).trans hn
  -- the position part of a flow difference
  have hfst_flow : ∀ (p : Phase) (s : ℝ), HasDerivAt (fun r => (ψ r t p).1) (ψ s t p).2 s :=
    fun p s => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s (hψ.deriv t p s)
  have hΔ : ∀ z (h : Phase), ∀ r ∈ uIcc t u,
      ‖(ψ r t (z + h)).1 - (ψ r t z).1‖ ≤ (1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖) := by
    intro z h r hr
    have hY : ∀ s ∈ uIcc t u, HasDerivAt (fun r => (ψ r t (z + h)).1 - (ψ r t z).1)
        ((ψ s t (z + h)).2 - (ψ s t z).2) s :=
      fun s _ => (hfst_flow (z + h) s).sub (hfst_flow z s)
    have hV : ∀ s ∈ uIcc t u, ‖(ψ s t (z + h)).2 - (ψ s t z).2‖ ≤ E0 * ‖h‖ := by
      intro s hs
      have hl := timedepFlow_lipschitz_in_initial hLip hψ s t (z + h) z
      rw [add_sub_cancel_left] at hl
      have h2 : ‖(ψ s t (z + h)).2 - (ψ s t z).2‖ ≤ ‖ψ s t (z + h) - ψ s t z‖ := by
        have := norm_snd_le (ψ s t (z + h) - ψ s t z)
        simpa using this
      exact h2.trans (hl.trans (mul_le_mul_of_nonneg_right (hE_le s hs) (norm_nonneg _)))
    have hb := norm_sub_le_of_deriv_bound (r := r) (A := E0 * ‖h‖) hY hV hr
    have h0 : (ψ t t (z + h)).1 - (ψ t t z).1 = h.1 := by
      rw [hψ.self, hψ.self]; simp

    rw [h0] at hb
    have hnr := norm_le_insert' ((ψ r t (z + h)).1 - (ψ r t z).1) h.1
    have hab : |r - t| ≤ |u - t| := Set.abs_sub_left_of_mem_uIcc hr
    have hu1 := hut
    have hu0 := abs_nonneg (u - t)
    have hE0n : 0 ≤ E0 := by linarith
    have hn := hEn h
    have h2 : E0 * ‖h‖ * |r - t| ≤ E0 * (‖h.1‖ + ‖h.2‖) * |u - t| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn hE0n) hab (abs_nonneg _)
        (mul_nonneg hE0n (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h3 : E0 * ‖h.1‖ * |u - t| ≤ E0 * ‖h.1‖ := by
      have := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hE0n (norm_nonneg h.1))
      linarith
    nlinarith [norm_nonneg h.1, norm_nonneg h.2, mul_nonneg hE0n (norm_nonneg h.2)]
  -- the second-order remainder
  have hrem : ∀ z (h : Phase), ‖ψ u t (z + h) - ψ u t z - fderiv ℝ (ψ u t) z h‖ ≤
      M * (1 + E0) ^ 2 * E0 * (‖h.1‖ + |u - t| * ‖h.2‖) ^ 2 := by
    intro z h
    obtain ⟨D, hD0, hD, hH⟩ := hvar z
    rw [(hH u).fderiv]
    have hm0 : 0 ≤ ‖h.1‖ + |u - t| * ‖h.2‖ := by positivity
    have hWd : ∀ r, HasDerivAt (fun r => ψ r t (z + h) - ψ r t z - D r h)
        ((vlasovField G r (ψ r t (z + h)) - vlasovField G r (ψ r t z)) -
          ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r)) h) r := by
      intro r
      have h1 := hψ.deriv t (z + h) r
      have h2 := hψ.deriv t z r
      have h3 : HasDerivAt (fun r => D r h) ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r) h) r :=
        hDe D _ h r (hD r)
      exact (h1.sub h2).sub h3
    have h0 : ψ t t (z + h) - ψ t t z - D t h = 0 := by
      rw [hψ.self, hψ.self, hD0]; simp
    have hε0 : 0 ≤ M * ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) *
        ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) :=
      mul_nonneg (mul_nonneg hM0 (mul_nonneg (by linarith) hm0)) (mul_nonneg (by linarith) hm0)
    have hbound : ∀ r ∈ uIcc t u,
        ‖(vlasovField G r (ψ r t (z + h)) - vlasovField G r (ψ r t z)) -
          ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r)) h‖ ≤
        K * ‖ψ r t (z + h) - ψ r t z - D r h‖ +
          M * ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) * ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) := by
      intro r hr
      have hΔr := hΔ z h r hr
      have hKn : (0:ℝ) ≤ K := NNReal.coe_nonneg K
      have hGr := taylor_of_lip_fderiv (G := G r) hM0 (fun y => hGd r hr y)
        (fun y y' => hGL r hr y y') (ψ r t z).1 (ψ r t (z + h)).1
      have hW2 : ‖fderiv ℝ (G r) (ψ r t z).1 (ψ r t (z + h) - ψ r t z - D r h).1‖ ≤
          K * ‖(ψ r t (z + h) - ψ r t z - D r h).1‖ := by
        have hA := ((fderiv ℝ (vlasovField G r) (ψ r t z)).le_opNorm
          ((ψ r t (z + h) - ψ r t z - D r h).1, 0)).trans
          (mul_le_mul_of_nonneg_right (hK r (ψ r t z)) (norm_nonneg _))
        have hB : fderiv ℝ (G r) (ψ r t z).1 (ψ r t (z + h) - ψ r t z - D r h).1 =
            (fderiv ℝ (vlasovField G r) (ψ r t z)
              ((ψ r t (z + h) - ψ r t z - D r h).1, 0)).2 := by
          rw [vlasov_fderiv_apply G r (ψ r t z) _ (hGd r hr _)]
        rw [hB]
        exact (norm_snd_le _).trans (hA.trans (mul_le_mul_of_nonneg_left
          (norm_pair_zero_le _) hKn))
      have e1 : ((vlasovField G r (ψ r t (z + h)) - vlasovField G r (ψ r t z)) -
          ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r)) h).1 =
          (ψ r t (z + h) - ψ r t z - D r h).2 := by
        rw [ContinuousLinearMap.comp_apply,
          vlasov_fderiv_apply G r (ψ r t z) (D r h) (hGd r hr _)]
        simp [vlasovField, Prod.snd_sub]
      have e2 : ((vlasovField G r (ψ r t (z + h)) - vlasovField G r (ψ r t z)) -
          ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r)) h).2 =
          ((G r (ψ r t (z + h)).1 - G r (ψ r t z).1 -
              fderiv ℝ (G r) (ψ r t z).1 ((ψ r t (z + h)).1 - (ψ r t z).1)) +
            fderiv ℝ (G r) (ψ r t z).1 (ψ r t (z + h) - ψ r t z - D r h).1) := by
        rw [ContinuousLinearMap.comp_apply,
          vlasov_fderiv_apply G r (ψ r t z) (D r h) (hGd r hr _)]
        have hD1 : (D r h).1 = (ψ r t (z + h)).1 - (ψ r t z).1 -
            (ψ r t (z + h) - ψ r t z - D r h).1 := by
          simp only [Prod.fst_sub]; abel
        have hsnd : (vlasovField G r (ψ r t (z + h)) - vlasovField G r (ψ r t z)).2 =
            G r (ψ r t (z + h)).1 - G r (ψ r t z).1 := by
          simp [vlasovField, Prod.snd_sub]
        rw [Prod.snd_sub, hsnd, hD1]
        simp only [map_sub]
        abel
      have hNW := norm_snd_le (ψ r t (z + h) - ψ r t z - D r h)
      have hNW1 := norm_fst_le (ψ r t (z + h) - ψ r t z - D r h)
      have hTay := hGr
      rw [Prod.norm_def]
      apply max_le
      · rw [e1]
        have hWK : ‖ψ r t (z + h) - ψ r t z - D r h‖ ≤
            K * ‖ψ r t (z + h) - ψ r t z - D r h‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hK1
        linarith
      · rw [e2]
        have hn := norm_add_le (G r (ψ r t (z + h)).1 - G r (ψ r t z).1 -
            fderiv ℝ (G r) (ψ r t z).1 ((ψ r t (z + h)).1 - (ψ r t z).1))
          (fderiv ℝ (G r) (ψ r t z).1 (ψ r t (z + h) - ψ r t z - D r h).1)
        have hKW : K * ‖(ψ r t (z + h) - ψ r t z - D r h).1‖ ≤
            K * ‖ψ r t (z + h) - ψ r t z - D r h‖ :=
          mul_le_mul_of_nonneg_left hNW1 hKn
        have hΔsq' : M * ‖(ψ r t (z + h)).1 - (ψ r t z).1‖ * ‖(ψ r t (z + h)).1 - (ψ r t z).1‖ ≤
            M * ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) *
              ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) := by
          calc M * ‖(ψ r t (z + h)).1 - (ψ r t z).1‖ * ‖(ψ r t (z + h)).1 - (ψ r t z).1‖
              = M * (‖(ψ r t (z + h)).1 - (ψ r t z).1‖ * ‖(ψ r t (z + h)).1 - (ψ r t z).1‖) := by ring
            _ ≤ M * (((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖)) *
                ((1 + E0) * (‖h.1‖ + |u - t| * ‖h.2‖))) :=
                mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) hΔr) hM0
            _ = _ := by ring
        linarith
    have hgr := CoulombCutoff.norm_le_gronwall_two_sided (K := (K:ℝ)) (a := t) (b := u)
      (w := fun r => ψ r t (z + h) - ψ r t z - D r h)
      (w' := fun r => (vlasovField G r (ψ r t (z + h)) - vlasovField G r (ψ r t z)) -
        ((fderiv ℝ (vlasovField G r) (ψ r t z)).comp (D r)) h)
      hWd hbound h0 (NNReal.coe_nonneg K) hε0
    have h1 : |u - t| * Real.exp (K * |u - t|) ≤ E0 := by
      have := mul_le_mul hut (hE_le u right_mem_uIcc) (Real.exp_pos _).le zero_le_one
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hε0
    refine hgr.trans ?_
    calc _ = _ * (|u - t| * Real.exp (K * |u - t|)) := by ring
      _ ≤ _ * E0 := h2
      _ = M * (1 + E0) ^ 2 * E0 * (‖h.1‖ + |u - t| * ‖h.2‖) ^ 2 := by ring
  have hdiff : ∀ z, DifferentiableAt ℝ (ψ u t) z := fun z => by
    obtain ⟨D, -, -, hH⟩ := hvar z
    exact (hH u).differentiableAt
  exact ⟨hdiff, fun z e => ⟨hlin_pos z e, hvel z e⟩, fun z h => hrem z h⟩

/-- (ST1) Reference flow `C^{1,1}` in the initial phase: `φ u t` is differentiable, its derivative
satisfies `‖(Dφ e).1‖ ≤ Λ(‖e.1‖ + |u-t| ‖e.2‖)` and `‖(Dφ e).2‖ ≤ Λ‖e‖`, and the second-order
remainder is `Λ(‖h.1‖ + |u-t|‖h.2‖)²`. Constants depend only on `(T, pad, C, c)`. Proof: a global
flow `ψ` of the clamped field `vlasovField G` agrees with `φ` on a window containing `t, u`
(`outer_reference_extension`); `G r = E f r` on `uIcc t u` by surjectivity of `φ r t`; the abstract
estimates `flow_C11_abstract` then apply with `DG` `M`-Lipschitz (`field_fderiv_lipschitz`). -/
theorem reference_flow_C11 (T pad C c : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t ∈ paddedWindow T pad, ∀ u ∈ paddedWindow T pad, |u-t| ≤ 1 →
        (∀ z, DifferentiableAt ℝ (φ u t) z) ∧
        (∀ (z e : Phase), ‖(fderiv ℝ (φ u t) z e).1‖ ≤ Λ*(‖e.1‖+(|u-t|)*‖e.2‖) ∧
          ‖(fderiv ℝ (φ u t) z e).2‖ ≤ Λ*‖e‖) ∧
        ∀ z h : Phase, ‖φ u t (z+h) - φ u t z - fderiv ℝ (φ u t) z h‖ ≤
          Λ*(‖h.1‖+(|u-t|)*‖h.2‖)^2 := by
  rcases le_or_gt C 0 with hC | hC
  · exact ⟨1, one_pos, fun f hf => absurd hf.C_pos (not_lt.2 hC)⟩
  rcases le_or_gt c 0 with hc | hc
  · exact ⟨1, one_pos, fun f hf => absurd hf.c_pos (not_lt.2 hc)⟩
  obtain ⟨M, hM0, hML⟩ := field_fderiv_lipschitz (T := T) (pad := pad) hC hc
  have hE1 : 1 ≤ Real.exp (1 + C) := Real.one_le_exp (by linarith)
  refine ⟨(1 + M) * (1 + Real.exp (1 + C)) ^ 3,
    mul_pos (by linarith) (pow_pos (by linarith) 3), ?_⟩
  intro f hf φ hφ t ht u hu hut
  have hmin : -pad < min t u := lt_min ht.1 hu.1
  have hmax : max t u < T + pad := max_lt ht.2 hu.2
  have hT := hf.T_pos
  have hP := hf.pad_pos
  set a : ℝ := (-pad + min t u) / 2 with ha_def
  set b : ℝ := (T + pad + max t u) / 2 with hb_def
  have ha : a ∈ paddedWindow T pad :=
    ⟨by rw [ha_def]; linarith, by rw [ha_def]; linarith [min_le_left t u, ht.2]⟩
  have hb : b ∈ paddedWindow T pad :=
    ⟨by rw [hb_def]; linarith [le_max_left t u, ht.1], by rw [hb_def]; linarith⟩
  have hab : a < b := by
    rw [ha_def, hb_def]; linarith [(min_le_left t u).trans (le_max_left t u)]
  obtain ⟨G, ψ, hFc, hFd, hDF, hKb, hψ, hagree⟩ := outer_reference_extension hf hφ.1 ha hb hab
  have hIoo : ∀ r ∈ uIcc t u, r ∈ Ioo a b := by
    intro r hr
    have hlo : min t u ≤ r ∧ r ≤ max t u := by
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(min_le_left t u).trans h1, h2.trans (le_max_right t u)⟩
      · exact ⟨(min_le_right t u).trans h1, h2.trans (le_max_left t u)⟩
    constructor <;> rw [ha_def] at * <;> rw [hb_def] at * <;> linarith [hlo.1, hlo.2]
  have hW : ∀ r ∈ uIcc t u, r ∈ paddedWindow T pad := fun r hr =>
    ⟨by linarith [(hIoo r hr).1, ha.1], by linarith [(hIoo r hr).2, hb.2]⟩
  have htW : t ∈ paddedWindow T pad := hW t left_mem_uIcc
  have hGE : ∀ r ∈ uIcc t u, G r = E f r := by
    intro r hr
    have hrW := hW r hr
    have hr' := hIoo r hr
    have ht' := hIoo t left_mem_uIcc
    funext y
    set w : Phase := (y, 0) with hw
    set z : Phase := φ t r w with hz
    have e1 : φ r t z = w := by
      rw [hz, hφ.1.comp r hrW t htW r hrW w, hφ.1.self r hrW w]
    have e2 : ψ r t z = w := by
      rw [← e1]; exact (congrFun (hagree r hr' t ht') z).symm
    have d1 : HasDerivAt (fun s => ψ s t z) (vlasovField G r (ψ r t z)) r := hψ.deriv t z r
    have d2 : HasDerivAt (fun s => φ s t z) ((φ r t z).2, E f r (φ r t z).1) r :=
      hφ.1.deriv t htW r hrW z
    have d2' : HasDerivAt (fun s => ψ s t z) ((φ r t z).2, E f r (φ r t z).1) r :=
      d2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hr'.1 hr'.2)
        (fun s hs => (congrFun (hagree s hs t ht') z).symm))
    have hu' := d1.unique d2'
    rw [e2, e1] at hu'
    exact congrArg Prod.snd hu'
  have hGd : ∀ r ∈ uIcc t u, ∀ y : Pos, DifferentiableAt ℝ (G r) y := by
    intro r hr y
    rw [hGE r hr]
    exact ((field_contDiff_two hf (hW r hr)).differentiable (by norm_num)).differentiableAt
  have hGL : ∀ r ∈ uIcc t u, ∀ y z' : Pos,
      ‖fderiv ℝ (G r) y - fderiv ℝ (G r) z'‖ ≤ M * ‖y - z'‖ := by
    intro r hr y z'
    rw [hGE r hr]
    exact hML f hf r (hW r hr) y z'
  have hK1 : (1:ℝ) ≤ 1 + C := by linarith
  obtain ⟨hd, hvel, hrem⟩ := flow_C11_abstract (K := ⟨1 + C, by linarith⟩) hFc hFd hDF hKb hψ
    hM0 hK1 hut hGd hGL
  have hφψ : φ u t = ψ u t :=
    hagree u (hIoo u right_mem_uIcc) t (hIoo t left_mem_uIcc)
  rw [hφψ]

  -- constants
  set E0 : ℝ := Real.exp (1 + C) with hE0
  set L : ℝ := (1 + M) * (1 + E0) ^ 3 with hL
  have hx : (1:ℝ) ≤ 1 + E0 := by linarith
  have hL1 : 1 + E0 ≤ L := by
    have hx2 : (1:ℝ) ≤ (1 + E0) ^ 2 := by nlinarith
    have h3 : (1 + E0) ≤ (1 + E0) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hx2 (by linarith : (0:ℝ) ≤ 1 + E0)
      nlinarith [this]
    have h4 : (1 + E0) ^ 3 ≤ (1 + M) * (1 + E0) ^ 3 :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hL2 : E0 ≤ L := by linarith
  have hL3 : M * (1 + E0) ^ 2 * E0 ≤ L := by
    have h4 : (1 + E0) ^ 2 * E0 ≤ (1 + E0) ^ 3 := by
      calc (1 + E0) ^ 2 * E0 ≤ (1 + E0) ^ 2 * (1 + E0) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = (1 + E0) ^ 3 := by ring
    have h5 : M * ((1 + E0) ^ 2 * E0) ≤ M * (1 + E0) ^ 3 := mul_le_mul_of_nonneg_left h4 hM0
    have h6 : (1 + E0) ^ 3 ≤ (1 + M) * (1 + E0) ^ 3 :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have h7 : L = (1 + E0) ^ 3 + M * (1 + E0) ^ 3 := by rw [hL]; ring
    have h8 : M * (1 + E0) ^ 2 * E0 = M * ((1 + E0) ^ 2 * E0) := by ring
    have h9 : (0:ℝ) ≤ (1 + E0) ^ 3 := by positivity
    rw [h8]
    linarith
  refine ⟨hd, fun z e => ⟨?_, ?_⟩, fun z h => ?_⟩
  · obtain ⟨hA0, -⟩ := hvel z e
    have hA : ‖(fderiv ℝ (ψ u t) z e).1‖ ≤
        (1 + E0) * ‖e.1‖ + E0 * |u - t| * ‖e.2‖ := hA0
    have ha0 := norm_nonneg e.1
    have hb0 : 0 ≤ |u - t| * ‖e.2‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have k1 := mul_le_mul_of_nonneg_right hL1 ha0
    have k2 := mul_le_mul_of_nonneg_right hL2 hb0
    have k3 : L * (‖e.1‖ + |u - t| * ‖e.2‖) = L * ‖e.1‖ + L * (|u - t| * ‖e.2‖) := by ring
    have k4 : E0 * |u - t| * ‖e.2‖ = E0 * (|u - t| * ‖e.2‖) := by ring
    rw [k3]
    linarith
  · obtain ⟨-, hB0⟩ := hvel z e
    have hB : ‖(fderiv ℝ (ψ u t) z e).2‖ ≤ E0 * ‖e‖ := hB0
    exact hB.trans (mul_le_mul_of_nonneg_right hL2 (norm_nonneg e))
  · have hr : ‖ψ u t (z + h) - ψ u t z - fderiv ℝ (ψ u t) z h‖ ≤
        M * (1 + E0) ^ 2 * E0 * (‖h.1‖ + |u - t| * ‖h.2‖) ^ 2 := hrem z h
    exact hr.trans (mul_le_mul_of_nonneg_right hL3 (sq_nonneg _))

end RepulsiveChaos
