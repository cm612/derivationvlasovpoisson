module

public import RepulsiveChaos.Restart.Shell.Taylor.LagPair
public import RepulsiveChaos.Restart.Shell.Taylor.RowC2
public import RepulsiveChaos.Restart.Shell.Taylor.TaylorAlong
public import RepulsiveChaos.Restart.Shell.Taylor.LagDefs
public import RepulsiveChaos.Likelihood.TransportProof

/-! TS5: remainder of the centred score at one lag. The centred score is the pair score minus the
two row functions plus a constant (`centred_decomp`); the lag-linear terms of the pair score are
handled by TS4 (`lag_pair_remainder`), and the row functions by the second-order Taylor bound
(`shell_row_terms_C2` with `taylor_along`). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- The derivative of an odd map is even: `fderiv K (-x) = fderiv K x`. -/
theorem fderiv_odd_pt {K : Pos → Pos} (ho : ∀ x, K (-x) = -K x) (x : Pos) :
    fderiv ℝ K (-x) = fderiv ℝ K x := by
  by_cases hd : DifferentiableAt ℝ K x
  · have hfun : (fun y => K (-y)) = fun y => -K y := funext ho
    have hneg : HasFDerivAt (fun y => K (-y)) (-fderiv ℝ K x) x := by
      rw [hfun]; exact hd.hasFDerivAt.neg
    have hg : DifferentiableAt ℝ (fun y => K (-y)) x := hneg.differentiableAt
    have hKm : DifferentiableAt ℝ K (-x) := by
      have hf2 : DifferentiableAt ℝ (fun z : Pos => -z) (-x) := by fun_prop
      have hg2 : DifferentiableAt ℝ (fun y => K (-y)) ((fun z : Pos => -z) (-x)) := by
        simpa using hg
      have h := DifferentiableAt.comp (-x) hg2 hf2
      simpa [Function.comp_def] using h
    have hcomp : HasFDerivAt (fun y => K (-y))
        ((fderiv ℝ K (-x)).comp (-ContinuousLinearMap.id ℝ Pos)) x := by
      have h := hKm.hasFDerivAt.comp x (hasFDerivAt_id x).neg
      simpa [Function.comp_def] using h
    have heq := hcomp.unique hneg
    refine ContinuousLinearMap.ext fun v => ?_
    have h := congrArg (fun M : Pos →L[ℝ] Pos => M v) heq
    simpa using h
  · have hK' : ¬ DifferentiableAt ℝ K (-x) := by
      intro h
      apply hd
      have hK2 : K = fun y => -K (-y) := funext fun y => by
        have := ho (-y)
        rw [neg_neg] at this
        exact this
      rw [hK2]
      exact (h.comp x (differentiableAt_id.neg)).neg
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hK']

/-- The centred score is the pair score minus the two row functions plus a constant. -/
theorem centred_decomp (T pad C c : ℝ) {f : ℝ → Phase → ℝ} {K : Pos → Pos}
    (hKodd : ∀ x, K (-x) = -K x) (s : ℝ) (a b : Phase) :
    centredScore f K s a b = pairScore f K s a b - rowR f K s a - rowR f K s b +
      ∫ x, ∫ y, pairScore f K s x y ∂markLaw f s ∂markLaw f s := by
  have hsym : (fun x => pairScore f K s x b) = fun x => pairScore f K s b x :=
    funext fun x => tp_pairScore_symm (T := T) (pad := pad) (C := C) (c := c) (f := f) hKodd s x b
  unfold centredScore centreKernel rowR
  rw [hsym]

/-- Second-order row remainder in real numbers: the Taylor bound of a row term along a flow
displacement of size `w ℓ` is `A (Λ+Λ²) w²`. -/
lemma row_bound_real {A Λ L r ℓ w en pn dn : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hLℓ : L * ℓ = r) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hen : 0 ≤ en) (hen_le : en ≤ w * ℓ) (hpn : 0 ≤ pn) (hd : dn ≤ Λ * L ^ 2 * en ^ 2)
    (hp : pn ≤ Λ * en) : A * (dn + pn ^ 2) ≤ A * ((Λ + Λ ^ 2) * w ^ 2) := by
  have h1 : L * en ≤ w * r := by
    calc L * en ≤ L * (w * ℓ) := mul_le_mul_of_nonneg_left hen_le hL
      _ = w * r := by rw [← hLℓ]; ring
  have h2 : (L * en) ^ 2 ≤ (w * r) ^ 2 := pow_le_pow_left₀ (mul_nonneg hL hen) h1 2
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have hℓ2 : ℓ ^ 2 ≤ 1 := pow_le_one₀ hℓ0 hℓ1
  have hd' : dn ≤ Λ * w ^ 2 := by
    calc dn ≤ Λ * L ^ 2 * en ^ 2 := hd
      _ = Λ * (L * en) ^ 2 := by ring
      _ ≤ Λ * (w * r) ^ 2 := mul_le_mul_of_nonneg_left h2 hΛ
      _ = Λ * w ^ 2 * r ^ 2 := by ring
      _ ≤ Λ * w ^ 2 := mul_le_of_le_one_right (mul_nonneg hΛ (sq_nonneg w)) hr2
  have hp' : pn ^ 2 ≤ Λ ^ 2 * w ^ 2 := by
    calc pn ^ 2 ≤ (Λ * en) ^ 2 := pow_le_pow_left₀ hpn hp 2
      _ = Λ ^ 2 * en ^ 2 := by ring
      _ ≤ Λ ^ 2 * (w * ℓ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hen hen_le 2) (sq_nonneg Λ)
      _ = Λ ^ 2 * w ^ 2 * ℓ ^ 2 := by ring
      _ ≤ Λ ^ 2 * w ^ 2 := mul_le_of_le_one_right (mul_nonneg (sq_nonneg Λ) (sq_nonneg w)) hℓ2
  have hsum : dn + pn ^ 2 ≤ (Λ + Λ ^ 2) * w ^ 2 := by
    calc dn + pn ^ 2 ≤ Λ * w ^ 2 + Λ ^ 2 * w ^ 2 := add_le_add hd' hp'
      _ = (Λ + Λ ^ 2) * w ^ 2 := by ring
  exact mul_le_mul_of_nonneg_left hsum hA

/-- (TS5) Remainder of the centred score at one lag: TS4 plus two row remainders (TS3 for `rowR`, ST7); the double mean cancels; the second slot is
`lagLin` with the marks exchanged (`K` odd, `DK` even, `pairScore` symmetric). -/
theorem lag_remainder (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ z z' e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
        ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N →
        let w := (‖e‖+‖e'‖)/shellEll δ N late sh.r
        |centredScore f sh.kernel (t+u) (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e')) -
            centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z') -
            lagLin f sh.kernel N φ t u z z' e - lagLin f sh.kernel N φ t u z' z e'| ≤
          B/(max sh.r (coreRadius δ N))^2*
            (w^2*sh.r^3 + w^2*(if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0) +
             w*(if sh.crossesCore = true ∧ |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0)) := by
  obtain ⟨B4, small, hB4, hsm, hsm1, N₀4, h4⟩ :=
    lag_pair_remainder δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Λ, hΛ1, N₀f, hflow⟩ := flow_displacement δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ'
  obtain ⟨Br, hBr, N₀r, hrow⟩ := shell_row_terms_C2 δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨B4 + 2 * (Br * (Λ + Λ ^ 2)), small, ?_, hsm, hsm1, max N₀4 (max N₀f N₀r), ?_⟩
  · have := mul_nonneg hBr.le (add_nonneg hΛ0 (sq_nonneg Λ))
    linarith
  intro N f φ t late sh hN hS u hu z z' e e' hw hX
  have hN4 : N₀4 ≤ N := le_trans (le_max_left _ _) hN
  have hNf : N₀f ≤ N := le_trans (le_trans (le_max_left N₀f N₀r) (le_max_right _ _)) hN
  have hNr : N₀r ≤ N := le_trans (le_trans (le_max_right N₀f N₀r) (le_max_right _ _)) hN
  obtain ⟨hr0, hrR, -, -, hKodd, -, -, -, -, -, -, -, -⟩ := hS.valid
  have h4' := h4 N f φ t late sh hN4 hS u hu z z' e e' hw hX
  dsimp only at h4' ⊢
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hS.two_le
  have hN1r : (1:ℝ) ≤ N := by linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hR0 : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos hNpos _
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hNpos _
  have hτ1 : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hLav : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLpos : 0 < lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLav hτ1
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hℓpos : 0 < shellEll δ N late sh.r := by unfold shellEll; exact div_pos hr0 hLpos
  have hℓL : shellEll δ N late sh.r * lagEnd δ N late = sh.r := by
    unfold shellEll; field_simp
  have hℓ1 : shellEll δ N late sh.r ≤ 1 := by nlinarith only [hℓL, hrL, hLpos]
  obtain ⟨hs, hf1, hf2, hf3, hf4, hf5⟩ := hflow N f φ t late sh hNf hS u hu z e
  obtain ⟨-, hg1, hg2, hg3, hg4, hg5⟩ := hflow N f φ t late sh hNf hS u hu z' e'
  obtain ⟨hRC, hRd⟩ := hrow N f φ t sh hNr hS (t+u) hs
  set ℓ := shellEll δ N late sh.r with hℓdef
  set L := lagEnd δ N late with hLdef
  set w := (‖e‖ + ‖e'‖) / ℓ with hwdef
  have hwℓ : w * ℓ = ‖e‖ + ‖e'‖ := div_mul_cancel₀ _ hℓpos.ne'
  have hw0 : 0 ≤ w := div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hℓpos.le
  have hLℓ : L * ℓ = sh.r := by rw [mul_comm]; exact hℓL
  have hvalnn : 0 ≤ ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) :=
    add_nonneg hℓpos.le (le_min zero_le_one (add_nonneg hr0.le (norm_nonneg _)))
  have hrle1 : sh.r ≤ 1 := le_trans hrL hL1
  have hL0 : 0 ≤ L := hLpos.le
  have hen_le : ‖e‖ ≤ w * ℓ := by rw [hwℓ]; linarith [norm_nonneg e']
  have hen_le' : ‖e'‖ ≤ w * ℓ := by rw [hwℓ]; linarith [norm_nonneg e]
  set M2 := (max sh.r (coreRadius δ N)) ^ 2 with hM2def
  have hM2pos : 0 < M2 := pow_pos (lt_of_lt_of_le hr0 (le_max_left _ _)) 2
  have hA0 : 0 ≤ Br * sh.r ^ 3 / M2 := div_nonneg (mul_nonneg hBr.le (pow_nonneg hr0.le 3)) hM2pos.le
  have hRc : ContDiff ℝ 2 (rowR f sh.kernel (t + u)) := hRC
  have h1R : ∀ x, ‖iteratedFDeriv ℝ 1 (rowR f sh.kernel (t + u)) x‖ ≤ Br * sh.r ^ 3 / M2 :=
    fun x => hRd 1 (by norm_num) x
  have h2R : ∀ x, ‖iteratedFDeriv ℝ 2 (rowR f sh.kernel (t + u)) x‖ ≤ Br * sh.r ^ 3 / M2 :=
    fun x => hRd 2 le_rfl x
  have tp := taylor_along (rowR f sh.kernel (t + u)) hRc h1R h2R
    (φ (t+u) t z) (φ (t+u) t (z + stepUnscale N e)) (flowLin N φ t u z e)
  have tq := taylor_along (rowR f sh.kernel (t + u)) hRc h1R h2R
    (φ (t+u) t z') (φ (t+u) t (z' + stepUnscale N e')) (flowLin N φ t u z' e')
  have hR1 : |rowR f sh.kernel (t + u) (φ (t+u) t (z + stepUnscale N e))
      - rowR f sh.kernel (t + u) (φ (t+u) t z)
      - fderiv ℝ (rowR f sh.kernel (t + u)) (φ (t+u) t z) (flowLin N φ t u z e)|
      ≤ Br * sh.r ^ 3 / M2 * ((Λ + Λ ^ 2) * w ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact le_trans tp (row_bound_real hA0 hΛ0 hL0 hLℓ hℓpos.le hℓ1 hr0.le hrle1 (norm_nonneg e)
      hen_le (norm_nonneg _) hf5 hf2)
  have hR2 : |rowR f sh.kernel (t + u) (φ (t+u) t (z' + stepUnscale N e'))
      - rowR f sh.kernel (t + u) (φ (t+u) t z')
      - fderiv ℝ (rowR f sh.kernel (t + u)) (φ (t+u) t z') (flowLin N φ t u z' e')|
      ≤ Br * sh.r ^ 3 / M2 * ((Λ + Λ ^ 2) * w ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact le_trans tq (row_bound_real hA0 hΛ0 hL0 hLℓ hℓpos.le hℓ1 hr0.le hrle1 (norm_nonneg e')
      hen_le' (norm_nonneg _) hg5 hg2)
  have hKq : sh.kernel ((φ (t+u) t z').1 - (φ (t+u) t z).1)
      = -sh.kernel ((φ (t+u) t z).1 - (φ (t+u) t z').1) := by
    have h := hKodd ((φ (t+u) t z).1 - (φ (t+u) t z').1)
    rw [neg_sub] at h
    exact h
  have hdK : fderiv ℝ sh.kernel ((φ (t+u) t z').1 - (φ (t+u) t z).1)
      = fderiv ℝ sh.kernel ((φ (t+u) t z).1 - (φ (t+u) t z').1) := by
    have h := fderiv_odd_pt hKodd ((φ (t+u) t z).1 - (φ (t+u) t z').1)
    rw [neg_sub] at h
    exact h
  rw [centred_decomp T pad Cdata cdata hKodd, centred_decomp T pad Cdata cdata hKodd]
  unfold lagLin
  dsimp only
  rw [hKq, hdK]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_right,
    map_sub] at h4' ⊢
  have hY0 : 0 ≤ w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
      ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
      |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
      ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) := by
    apply add_nonneg
    · apply mul_nonneg (sq_nonneg w)
      split_ifs <;> first | exact hvalnn | exact le_refl _
    · apply mul_nonneg hw0
      split_ifs <;> first | exact hvalnn | exact le_refl _
  have hnn : 0 ≤ B4 / M2 * (w ^ 2 * sh.r ^ 3) + 2 * (Br * (Λ + Λ ^ 2)) / M2 * (w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
      ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
      |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
      ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0)) := by
    have h1 : 0 ≤ B4 / M2 * (w ^ 2 * sh.r ^ 3) :=
      mul_nonneg (div_nonneg hB4.le hM2pos.le) (mul_nonneg (sq_nonneg w) (pow_nonneg hr0.le 3))
    have h2 : 0 ≤ 2 * (Br * (Λ + Λ ^ 2)) / M2 := by
      have := mul_nonneg hBr.le (add_nonneg hΛ0 (sq_nonneg Λ))
      exact div_nonneg (by linarith) hM2pos.le
    exact add_nonneg h1 (mul_nonneg h2 hY0)
  have hfinal : B4 / M2 * (w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
        |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0))
      + Br * sh.r ^ 3 / M2 * ((Λ + Λ ^ 2) * w ^ 2) + Br * sh.r ^ 3 / M2 * ((Λ + Λ ^ 2) * w ^ 2)
      ≤ (B4 + 2 * (Br * (Λ + Λ ^ 2))) / M2 * (w ^ 2 * sh.r ^ 3 + w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
        |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0)) := by
    have e : (B4 + 2 * (Br * (Λ + Λ ^ 2))) / M2 * (w ^ 2 * sh.r ^ 3 + w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
        |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0))
        = B4 / M2 * (w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
        |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0))
        + Br * sh.r ^ 3 / M2 * ((Λ + Λ ^ 2) * w ^ 2) + Br * sh.r ^ 3 / M2 * ((Λ + Λ ^ 2) * w ^ 2)
        + (B4 / M2 * (w ^ 2 * sh.r ^ 3) + 2 * (Br * (Λ + Λ ^ 2)) / M2 * (w ^ 2 * (if ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0) + w * (if sh.crossesCore = true ∧
        |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball * sh.r * w ∧ ‖relRefPos φ t u z z'‖ ≤ ball * sh.r then
        ℓ + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0))) := by
      ring
    rw [e]
    linarith only [hnn]
  rw [abs_le]
  have e1 := abs_le.1 h4'
  have e2 := abs_le.1 hR1
  have e3 := abs_le.1 hR2
  constructor
  · linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, hfinal]
  · linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, hfinal]

end RepulsiveChaos
