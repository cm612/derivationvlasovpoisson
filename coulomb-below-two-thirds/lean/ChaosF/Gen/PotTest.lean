module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.Proofs.WbScore

/-! # Part F, general velocity field: the signed test with a potential (step B, `gen_pot_test`)

`wb_score` (WbScore.lean) is the calculus of the score `s = score f` for the potential `h = -log f`.  Here the same
calculus is proved for any `PotData T pad C h s`: the velocity field `s = grad_v h` is only used through its bounds
`VelData` and the identity `grad`; the Vlasov equation of `f` is replaced by the clause `free` (the free derivative of
the velocity Jacobian is bounded).  The time regularity of the test is the clause `time` of `PotData`. -/

@[expose] public section

namespace ChaosF.Gen

open ChaosF ChaosF.Work ChaosF.Proofs MeasureTheory Set Finset Filter Topology InnerProductSpace
open Classical

/-- The general form of `wb_scoreStmt`: a test `g u z = h (t₀ + θ u) z` for a potential `h` with the data of `PotData`. -/
def PotTestStmt : Prop :=
  ∀ T pad C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ (h : ℝ → Phase → ℝ) (s : ℝ → Phase → Pos), 0 < pad → PotData T pad C h s →
    ∀ t₀ ∈ Icc 0 T, ∀ tf U : ℝ, 0 ≤ tf → t₀ + tf < T + pad → 0 ≤ U → U ≤ 1 → ∃ g : ℝ → Phase → ℝ, Test tf g ∅ ∧
      (∀ u ∈ Icc 0 tf, ∀ x v, ‖Hg g u x v‖ + U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ C') ∧
      (∀ u ∈ Icc 0 tf, ∀ v x x', ‖Ag g u x v - Ag g u x' v‖ ≤ C' * ‖x - x'‖) ∧
      (∀ u ∈ Ioo 0 tf, ∀ x v, ‖DHg g u x v‖ ≤ C') ∧
      (∀ u ∈ Icc 0 tf, ∀ z, wb_grad g u z = s (t₀ + u) z)

/-- The derivative of `x ↦ F (a, x)` is the derivative of `F` composed with the inclusion of the velocity. -/
theorem gen_fderiv_inr (F : Phase → Pos) (a b : Pos) (hF : DifferentiableAt ℝ F (a, b)) :
    fderiv ℝ (fun w : Pos => F (a, w)) b = (fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hin : HasFDerivAt (fun w : Pos => ((a, w) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  exact ((hF.hasFDerivAt).comp b hin).fderiv

/-- The left inverse of `M ↦ innerSL ∘ M` (the Riesz map is an isometric equivalence). -/
theorem gen_innerSL_eq (x : Pos) : innerSL ℝ x = (InnerProductSpace.toDual ℝ Pos x : Pos →L[ℝ] ℝ) := by
  ext z
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

/-- The velocity Jacobian along the free flow: its derivative is bounded by the clause `free`. -/
theorem gen_dhg_bound {L : ℝ → (Pos →L[ℝ] Pos)} {C : ℝ} (hC0 : 0 ≤ C) (hL : ‖deriv L 0‖ ≤ C) :
    ‖deriv (fun h : ℝ => (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).comp (L h)) 0‖ ≤ C := by
  have hΨb : ∀ M : Pos →L[ℝ] Pos, ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).comp M‖ ≤ ‖M‖ := fun M =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))
  by_cases hd : DifferentiableAt ℝ L 0
  · have hder : HasDerivAt (fun h => (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).comp (L h))
        ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).comp (deriv L 0)) 0 := by
      have := (hasDerivAt_const (0 : ℝ) (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)).clm_comp hd.hasDerivAt
      simpa using this
    rw [hder.deriv]
    exact (hΨb _).trans hL
  · have hnd : ¬ DifferentiableAt ℝ (fun h => (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).comp (L h)) 0 := by
      intro hΨd
      apply hd
      have hc := (differentiableAt_const ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap
        : (Pos →L[ℝ] ℝ) →L[ℝ] Pos)).clm_comp hΨd
      have e_eq : (fun y : ℝ => ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap : (Pos →L[ℝ] ℝ) →L[ℝ] Pos).comp
          ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).comp (L y))) = L := by
        funext y
        ext a
        simp [gen_innerSL_eq]
      rw [← e_eq]
      exact hc
    rw [deriv_zero_of_not_differentiableAt hnd]
    exact (le_of_eq (norm_zero (E := Pos →L[ℝ] (Pos →L[ℝ] ℝ)))).trans hC0

set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 3 in
/-- The signed test with a potential: the calculus of `wb_score` for `PotData`. -/
theorem gen_pot_test : PotTestStmt := by
  intro T pad C
  refine ⟨|C| ^ 2 + 3 * |C| + 1, by positivity, fun h s hpad hP t₀ ht₀ tf U htf htfT hU0 hU1 => ?_⟩
  have hC0 : 0 ≤ C := by
    have hw : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    exact hP.C_nonneg hw
  have hCa : |C| = C := abs_of_nonneg hC0
  rw [hCa]
  have hδ0 : 0 < min pad (T + pad - (t₀ + tf)) / 2 := by
    have : 0 < min pad (T + pad - (t₀ + tf)) := lt_min hpad (by linarith)
    positivity
  obtain ⟨θ, hθs, hθI, hθid⟩ := ChaosF.Proofs.wb_clamp htf hδ0
  have hwin : ∀ u, t₀ + θ u ∈ paddedWindow T pad := by
    intro u
    have h1 := hθI u
    have h2 : min pad (T + pad - (t₀ + tf)) / 2 ≤ pad / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h3 : min pad (T + pad - (t₀ + tf)) / 2 ≤ (T + pad - (t₀ + tf)) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [h1.1, ht₀.1], by linarith [h1.2]⟩
  set g : ℝ → Phase → ℝ := fun u z => h (t₀ + θ u) z with hg
  have hgz : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u) := fun u => hP.smooth _ (hwin u)
  have hgrad : ∀ u z, wb_grad g u z = s (t₀ + θ u) z := fun u z => (hP.grad _ (hwin u) z).symm
  have hsm : ∀ u, ContDiff ℝ 3 (s (t₀ + θ u)) := fun u => hP.slice _ (hwin u)
  have hd1 : ∀ u z, ‖fderiv ℝ (s (t₀ + θ u)) z‖ ≤ C := fun u z => by
    have h := hP.jets _ (hwin u) z 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hAg : ∀ u x v, Ag g u x v = innerSL ℝ (s (t₀ + θ u) (x, v)) := by
    intro u x v
    ext y
    rw [innerSL_apply_apply, ← hgrad u (x, v)]
    unfold Ag wb_grad gradient
    rw [toDual_symm_apply]
  have hHg : ∀ u x v, Hg g u x v = (innerSL ℝ).comp ((fderiv ℝ (s (t₀ + θ u)) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    intro u x v
    have e : (fun v => Ag g u x v) = fun v => innerSL ℝ (s (t₀ + θ u) (x, v)) := funext (hAg u x)
    have h1 := (((hsm u).differentiable (by norm_num)) (x, v)).hasFDerivAt.comp v
      ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    unfold Hg
    rw [e]
    exact ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).hasFDerivAt.comp v h1).fderiv
  have hR : ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  have hmapC : ContDiff ℝ 1 (fun p : ℝ × Phase => ((t₀ + θ p.1, p.2) : ℝ × Phase)) :=
    ((contDiff_const.add (hθs.comp contDiff_fst)).prodMk contDiff_snd).of_le (by norm_num)
  refine ⟨g, ⟨hgz, fun t ht => absurd ht (by simp), fun i hi a b _ _ _ _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun p => iteratedFDeriv ℝ i (h (t₀ + θ p.1)) p.2, ?_, fun u _ z => rfl⟩
    exact ((hP.time i hi).comp hmapC.contDiffOn (fun p _ => ⟨hwin p.1, mem_univ _⟩)).mono (subset_univ _)
  · intro u _ x v
    have h2 : ‖Hg g u x v‖ ≤ C := by
      rw [hHg]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul hR ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hd1 u _) hinr (norm_nonneg _) hC0)) (norm_nonneg _) zero_le_one).trans (le_of_eq (by ring))
    have h3 : ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ C := by
      set sx : Pos → Pos := fun v => s (t₀ + θ u) (x, v) with hsx
      have hsxs : ContDiff ℝ 3 sx := (hsm u).comp (contDiff_const.prodMk contDiff_id)
      have e : fderiv ℝ (fun v => g u (x, v)) = (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) ∘ sx := funext (fun v => hAg u x v)
      rw [← norm_iteratedFDeriv_fderiv, e]
      refine ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left (hsxs.contDiffAt (x := v))
        (n := 2) (WithTop.coe_le_coe.2 (by norm_num))).trans ?_
      have h4 : ‖iteratedFDeriv ℝ 2 sx v‖ ≤ C := by
        have hs' : ContDiff ℝ 3 (fun w : Phase => s (t₀ + θ u) ((x, 0) + w)) :=
          (hsm u).comp (contDiff_const.add contDiff_id)
        have e' : sx = (fun w : Phase => s (t₀ + θ u) ((x, 0) + w)) ∘ (ContinuousLinearMap.inr ℝ Pos Pos) := by
          funext y; simp [hsx]
        rw [e', (ContinuousLinearMap.inr ℝ Pos Pos).iteratedFDeriv_comp_right hs' v (i := 2) (WithTop.coe_le_coe.2 (by norm_num)),
          iteratedFDeriv_comp_add_left]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [prod_const, card_univ, Fintype.card_fin]
        refine (mul_le_mul (hP.jets _ (hwin u) _ 2 (by norm_num)) (pow_le_one₀ (norm_nonneg _) hinr)
          (pow_nonneg (norm_nonneg _) _) hC0).trans (mul_one _).le
      exact (mul_le_mul hR h4 (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have h5 : U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ C :=
      (mul_le_mul hU1 h3 (norm_nonneg _) zero_le_one).trans (one_mul _).le
    nlinarith [sq_nonneg C]
  · intro u _ v x x'
    rw [hAg, hAg, ← map_sub]
    refine ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).le_of_opNorm_le hR _).trans ?_
    rw [one_mul]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s (t₀ + θ u)) (s := Set.univ) (C := C)
      (fun p _ => ((hsm u).differentiable (by norm_num)) p) (fun p _ => hd1 u p) convex_univ
      (Set.mem_univ ((x', v) : Phase)) (Set.mem_univ ((x, v) : Phase))
    have e : ‖((x, v) : Phase) - (x', v)‖ = ‖x - x'‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (norm_nonneg _))
  · intro u hu x v
    have huθ : θ u = u := hθid u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htW : t₀ + u ∈ paddedWindow T pad := by
      have := hwin u
      rwa [huθ] at this
    have hL : ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos => s (t₀ + u + τ) (x + τ • v, w)) v) 0‖ ≤ C :=
      hP.free _ htW x v
    have hc : Tendsto (fun r : ℝ => u + r) (𝓝 0) (𝓝 u) := by
      simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun r : ℝ => u + r) (𝓝 0) (𝓝 (u + 0)))
    have hev : (fun r : ℝ => Hg g (u + r) (x + r • v) v) =ᶠ[𝓝 0]
        fun r => (ContinuousLinearMap.compL ℝ Pos Pos (Pos →L[ℝ] ℝ) (innerSL ℝ))
          (fderiv ℝ (fun w : Pos => s (t₀ + u + r) (x + r • v, w)) v) := by
      filter_upwards [hc.eventually (Ioo_mem_nhds hu.1 hu.2)] with r hr
      have h1 : θ (u + r) = u + r := hθid _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hW : t₀ + (u + r) ∈ paddedWindow T pad := by
        have := hwin (u + r)
        rwa [h1] at this
      have hdiff : DifferentiableAt ℝ (s (t₀ + (u + r))) (x + r • v, v) :=
        ((hP.slice _ hW).differentiable (by norm_num)) _
      rw [hHg, h1, show t₀ + u + r = t₀ + (u + r) by ring, gen_fderiv_inr _ _ _ hdiff]
      rfl
    unfold DHg
    rw [hev.deriv_eq]
    refine (gen_dhg_bound hC0 hL).trans ?_
    nlinarith [sq_nonneg C]
  · intro u hu z
    have huθ : θ u = u := hθid u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hgrad, huθ]

end ChaosF.Gen
