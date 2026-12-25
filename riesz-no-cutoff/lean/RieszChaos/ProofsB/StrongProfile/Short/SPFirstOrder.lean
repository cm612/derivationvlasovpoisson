module

public import RieszChaos.ProofsB.StrongProfile.SFDensityDiff
public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds
public import RieszChaos.ProofsB.StrongProfile.Short.SPDatumDecay
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# First-order phase derivative bound for the transported Gaussian

For a jointly `C¹` bounded Lipschitz field `E` on a short interval, the
transported density `spTransDens E` has a first phase derivative decaying
faster than any polynomial weight, uniformly on `[0, τ]`.  The proof is the
chain rule `fderiv spDatum(Φ) ∘ fderiv Φ`, the uniform Gronwall bound on
`fderiv Φ`, and the lower bound `⟨Φ⟩ ≥ (1/3)⟨z⟩` for the short-time flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## `C¹` regularity of the Vlasov field -/

lemma spVF_differentiable {E : ℝ → Pos → Pos}
    (hEd : ∀ t, Differentiable ℝ (E t)) (t : ℝ) :
    Differentiable ℝ (spVF E t) := by
  intro z
  have h1 : DifferentiableAt ℝ (fun w : Phase => w.2) z := differentiableAt_snd
  have h2 : DifferentiableAt ℝ (fun w : Phase => E t w.1) z :=
    ((hEd t) z.1).hasFDerivAt.comp z hasFDerivAt_fst |>.differentiableAt
  exact h1.prodMk h2

lemma spVF_fderiv_eq {E : ℝ → Pos → Pos}
    (hEd : ∀ t, Differentiable ℝ (E t)) (t : ℝ) (z : Phase) :
    fderiv ℝ (spVF E t) z =
      (ContinuousLinearMap.snd ℝ Pos Pos).prod
        ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) := by
  have h1 : HasFDerivAt (fun w : Phase => w.2)
      (ContinuousLinearMap.snd ℝ Pos Pos) z := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun w : Phase => E t w.1)
      ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) z :=
    ((hEd t) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hpair : HasFDerivAt (spVF E t)
      ((ContinuousLinearMap.snd ℝ Pos Pos).prod
        ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z := by
    simpa [spVF] using h1.prodMk h2
  exact hpair.fderiv

lemma spVF_fderiv_continuous {E : ℝ → Pos → Pos}
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2)) :
    Continuous (fun p : ℝ × Phase => fderiv ℝ (spVF E p.1) p.2) := by
  have hfun : (fun p : ℝ × Phase => fderiv ℝ (spVF E p.1) p.2) =
      fun p => (ContinuousLinearMap.snd ℝ Pos Pos).prod
        ((fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) := by
    funext p
    obtain ⟨t, z⟩ := p
    exact spVF_fderiv_eq hEd t z
  rw [hfun]
  have hmap : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hcomp : Continuous (fun p : ℝ × Phase =>
      (fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) :=
    hDEc.comp hmap |>.clm_comp continuous_const
  have hpair : Continuous (fun p : ℝ × Phase =>
      ((ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos),
        (fderiv ℝ (E p.1) p.2.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) :=
    continuous_const.prodMk hcomp
  let e := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Phase) (F := Pos) (G := Pos) ℝ
  have hEv : (⇑e : (Phase →L[ℝ] Pos) × (Phase →L[ℝ] Pos) → (Phase →L[ℝ] Pos × Pos))
      = fun q => q.1.prod q.2 := by
    funext q; rfl
  have := e.continuous.comp hpair
  simpa [hEv, Function.comp_def] using this

lemma spVF_fderiv_bound {E : ℝ → Pos → Pos}
    (hEd : ∀ t, Differentiable ℝ (E t)) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ D) (t : ℝ) (z : Phase) :
    ‖fderiv ℝ (spVF E t) z‖ ≤ max 1 D := by
  rw [spVF_fderiv_eq hEd t z]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  have hw2 : ‖w.2‖ ≤ max 1 D * ‖w‖ := by
    have hle : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    exact hle.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 D))
  have hw1 : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hfst : ‖(fderiv ℝ (E t) z.1) w.1‖ ≤ D * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hD t z.1) hw1 (norm_nonneg _) hD0)
  exact max_le hw2 (hfst.trans (mul_le_mul_of_nonneg_right (le_max_right 1 D) (norm_nonneg _)))

/-! ## Short-time lower bound for the Japanese bracket of the flow -/

lemma sp_flow_jb_ge {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (z : Phase) :
    (1 / 3 : ℝ) * japaneseBracket z ≤ japaneseBracket (spFlow E 0 t z) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have ht1 : t ≤ 1 := le_trans htτ (le_trans hτ1 (by norm_num))
  have hdisp := sp_flow_backward_displacement (E := E) (M := M) (L := L)
    (φ := spFlow E) hL0 hEc hLip hφ hM ht0 ht1 z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hdisp' : ‖spFlow E 0 t z - z‖ ≤ (1 / 4) * ‖z‖ + 1 / 16 := by
    have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by gcongr; exact le_trans htτ hτ1
    have h2 : 2 * M * t ≤ 1 / 16 := by
      have : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM0
      nlinarith
    linarith
  by_cases hz : (1 / 4 : ℝ) ≤ ‖z‖
  · have htri : ‖z‖ ≤ ‖spFlow E 0 t z‖ + ‖spFlow E 0 t z - z‖ := by
      have h := norm_add_le (z - spFlow E 0 t z) (spFlow E 0 t z)
      have e : (z - spFlow E 0 t z) + spFlow E 0 t z = z := by abel
      rw [e, norm_sub_rev] at h
      linarith
    have hΦge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖spFlow E 0 t z‖ := by
      have h16 : (1 / 16 : ℝ) ≤ (1 / 4) * ‖z‖ := by nlinarith
      linarith
    have hQΦ : (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ phaseNormSq (spFlow E 0 t z) := by
      have hsq1 : ((1 / 2 : ℝ) * ‖z‖) ^ 2 ≤ ‖spFlow E 0 t z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hΦge 2
      have hsq2 : ‖spFlow E 0 t z‖ ^ 2 ≤ phaseNormSq (spFlow E 0 t z) :=
        norm_sq_le_phaseNormSq _
      nlinarith
    have hQz : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := phaseNormSq_le_two_norm_sq z
    have hsq : (1 / 9 : ℝ) * japaneseBracket z ^ 2 ≤
        japaneseBracket (spFlow E 0 t z) ^ 2 := by
      rw [japaneseBracket_sq, japaneseBracket_sq]
      have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
      nlinarith [hQΦ, hQz, hQ0]
    have hjb0 : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
    have hjb1 : 0 ≤ japaneseBracket (spFlow E 0 t z) :=
      (japaneseBracket_pos _).le
    calc (1 / 3 : ℝ) * japaneseBracket z
        = Real.sqrt (((1 / 3 : ℝ) * japaneseBracket z) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (japaneseBracket (spFlow E 0 t z) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = japaneseBracket (spFlow E 0 t z) := Real.sqrt_sq hjb1
  · push Not at hz
    have hQz : phaseNormSq z ≤ 1 / 8 := by
      have hsqle : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := phaseNormSq_le_two_norm_sq z
      have hsq0 : ‖z‖ ^ 2 ≤ (1 / 4) ^ 2 := by
        nlinarith [norm_nonneg z]
      nlinarith
    have hjbz : japaneseBracket z ≤ 2 := by
      have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
      have hpos := (japaneseBracket_pos z).le
      nlinarith
    have hjbΦ : 1 ≤ japaneseBracket (spFlow E 0 t z) :=
      one_le_japaneseBracket _
    nlinarith

/-- Polynomial weight of the flow image: `⟨Φ_{0,t} z⟩^{-q}` is controlled by
the same weight in `z`, uniformly on the short interval. -/
lemma sp_flow_jb_weight_le {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      japaneseBracket (spFlow E 0 t z) ^ (-q) ≤ A * japaneseBracket z ^ (-q) := by
  refine ⟨(1 / 3 : ℝ) ^ (-q), Real.rpow_nonneg (by norm_num) _, fun t ht z => ?_⟩
  have hge := sp_flow_jb_ge (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht.1 ht.2 z
  have hpos1 : 0 < japaneseBracket (spFlow E 0 t z) := japaneseBracket_pos _
  have hpos2 : 0 < (1 / 3 : ℝ) * japaneseBracket z := by
    have := japaneseBracket_pos z
    positivity
  have hle := Real.rpow_le_rpow_of_nonpos hpos2 hge (by linarith : -q ≤ 0)
  calc japaneseBracket (spFlow E 0 t z) ^ (-q)
      ≤ ((1 / 3 : ℝ) * japaneseBracket z) ^ (-q) := hle
    _ = (1 / 3 : ℝ) ^ (-q) * japaneseBracket z ^ (-q) := by
        rw [Real.mul_rpow (by norm_num) (japaneseBracket_pos z).le]

/-! ## First-order derivative bound for the transported Gaussian -/

theorem spTransDens_fderiv_decay {E : ℝ → Pos → Pos} {M L D τ : ℝ}
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    (hD : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ D)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      ‖fderiv ℝ (spTransDens E t) z‖ ≤ C * japaneseBracket z ^ (-q) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hFc := spVF_continuous_uncurry (E := E) hEc
  have hFd := spVF_differentiable (E := E) hEd
  have hDF := spVF_fderiv_continuous (E := E) hEd hDEc
  let K : NNReal := ⟨max 1 D, le_trans zero_le_one (le_max_left _ _)⟩
  have hK : ∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (spVF E t) z‖ ≤ K := by
    intro t z
    exact spVF_fderiv_bound (E := E) hEd hD0 hD t z
  obtain ⟨C0, hC00, hC0⟩ := spDatum_iteratedFDeriv_decay 1 q hq
  obtain ⟨A, hA0, hA⟩ := sp_flow_jb_weight_le (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ hq
  let B : ℝ := Real.exp ((max 1 D) * τ)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  refine ⟨C0 * A * B, mul_nonneg (mul_nonneg hC00 hA0) hB0, fun t ht z => ?_⟩
  have hΦdiff : DifferentiableAt ℝ (spFlow E 0 t) z :=
    (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hK hφ 0 t).1 z
  have hΦbound : ‖fderiv ℝ (spFlow E 0 t) z‖ ≤ B := by
    have h := (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hK hφ 0 t).2.2 z
    have hexp : Real.exp ((K : ℝ) * |(0 : ℝ) - t|) ≤ B := by
      apply Real.exp_le_exp.mpr
      have ht0 : 0 ≤ t := ht.1
      have habs : |(0 : ℝ) - t| = t := by rw [zero_sub, abs_neg, abs_of_nonneg ht0]
      rw [habs]
      have hKcoe : (K : ℝ) = max 1 D := rfl
      rw [hKcoe]
      exact mul_le_mul_of_nonneg_left ht.2 (le_trans zero_le_one (le_max_left _ _))
    exact h.trans hexp
  have hcomp : fderiv ℝ (spTransDens E t) z =
      (fderiv ℝ spDatum (spFlow E 0 t z)).comp (fderiv ℝ (spFlow E 0 t) z) := by
    have hgd : DifferentiableAt ℝ spDatum (spFlow E 0 t z) :=
      (spDatum_contDiff_one.differentiable one_ne_zero) _
    change fderiv ℝ (fun w => spDatum (spFlow E 0 t w)) z = _
    exact fderiv_comp z hgd hΦdiff
  rw [hcomp]
  have hop : ‖(fderiv ℝ spDatum (spFlow E 0 t z)).comp
      (fderiv ℝ (spFlow E 0 t) z)‖ ≤
      ‖fderiv ℝ spDatum (spFlow E 0 t z)‖ * ‖fderiv ℝ (spFlow E 0 t) z‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h1 := hC0 (spFlow E 0 t z)
  have h1' : ‖fderiv ℝ spDatum (spFlow E 0 t z)‖ ≤
      C0 * japaneseBracket (spFlow E 0 t z) ^ (-q) := by
    simpa [norm_iteratedFDeriv_one] using h1
  have h2 := hA t ht z
  have hjbΦ0 : 0 ≤ japaneseBracket (spFlow E 0 t z) ^ (-q) :=
    Real.rpow_nonneg (japaneseBracket_pos _).le _
  have hjbz0 : 0 ≤ japaneseBracket z ^ (-q) :=
    Real.rpow_nonneg (japaneseBracket_pos _).le _
  have hstep1 : ‖fderiv ℝ spDatum (spFlow E 0 t z)‖ *
        ‖fderiv ℝ (spFlow E 0 t) z‖ ≤ (C0 * japaneseBracket (spFlow E 0 t z) ^ (-q)) * B :=
    mul_le_mul h1' hΦbound (norm_nonneg _) (mul_nonneg hC00 hjbΦ0)
  have hstep2 : (C0 * japaneseBracket (spFlow E 0 t z) ^ (-q)) * B ≤
      (C0 * (A * japaneseBracket z ^ (-q))) * B := by
    have hA' : 0 ≤ A * japaneseBracket z ^ (-q) := mul_nonneg hA0 hjbz0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC00) hB0
  calc ‖(fderiv ℝ spDatum (spFlow E 0 t z)).comp
        (fderiv ℝ (spFlow E 0 t) z)‖
      ≤ ‖fderiv ℝ spDatum (spFlow E 0 t z)‖ * ‖fderiv ℝ (spFlow E 0 t) z‖ := hop
    _ ≤ (C0 * japaneseBracket (spFlow E 0 t z) ^ (-q)) * B := hstep1
    _ ≤ (C0 * (A * japaneseBracket z ^ (-q))) * B := hstep2
    _ = C0 * A * B * japaneseBracket z ^ (-q) := by ring

end RieszChaos.I1
