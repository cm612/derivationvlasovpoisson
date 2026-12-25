module

public import ChaosF.Section7.Proofs.MkrMeanGen
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.FrozenMeanAffineError
public import ChaosF.Section5.Proofs.FieldIntegralJets

/-! Positions and velocities of the Vlasov path are affine in the launch offset up to `O(R² + τ⁴ R)`. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff

noncomputable def mkr_X (F : Pred) (N : ℕ) (s : ℝ) (z : Phase) (a : ℝ) (x : Pos) : Pos :=
  (F.E.φ a s (z.1 - scRf N • x, z.2)).1
noncomputable def mkr_V (F : Pred) (N : ℕ) (s : ℝ) (z : Phase) (a : ℝ) (x : Pos) : Pos :=
  (F.E.φ a s (z.1 - scRf N • x, z.2)).2

theorem mkr_res_split {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (X : Pos → V) (g : Pos → W) (L : V →L[ℝ] W) (c : W) (x : Pos) :
    mkr_res (fun y => c + L (X y) + g y) x = L (mkr_res X x) + mkr_res g x := by
  unfold mkr_res
  simp only [mkr_lin_apply, map_sub, map_sum, map_smul]
  have h : ∀ k : Fin 3, x k • (c + L (X (mkr_unit k)) + g (mkr_unit k) - (c + L (X 0) + g 0)) =
      x k • (L (X (mkr_unit k)) - L (X 0)) + x k • (g (mkr_unit k) - g 0) := by
    intro k
    rw [← smul_add]
    congr 1
    abel
  simp only [h, Finset.sum_add_distrib]
  abel

theorem mkr_res_hasDerivAt (f f' : ℝ → Pos → Pos) (a : ℝ) (x : Pos)
    (h : ∀ y, HasDerivAt (fun u => f u y) (f' a y) a) :
    HasDerivAt (fun u => mkr_res (f u) x) (mkr_res (f' a) x) a := by
  simp only [mkr_res, mkr_lin_apply]
  refine ((h x).sub (h 0)).sub ?_
  exact HasDerivAt.fun_sum fun k _ => ((h (mkr_unit k)).sub (h 0)).const_smul (x k)

theorem mkr_res_zero_affine (c : Pos) (r : ℝ) (x : Pos) : mkr_res (fun y : Pos => c - r • y) x = 0 := by
  have h := mkr_res_le (fun y : Pos => c - r • y) ((-r) • ContinuousLinearMap.id ℝ Pos) 0 le_rfl
    (fun y _ => by
      have he : c - r • y - (c - r • (0 : Pos)) - ((-r) • ContinuousLinearMap.id ℝ Pos) y = 0 := by
        have h1 : ((-r) • ContinuousLinearMap.id ℝ Pos) y = -(r • y) := neg_smul r y
        rw [h1, smul_zero, sub_zero, sub_neg_eq_add, sub_sub_cancel_left, neg_add_cancel]
      rw [he, norm_zero])
  have hx : ∀ x : Pos, ‖x‖ < 3 → mkr_res (fun y : Pos => c - r • y) x = 0 := fun x hx => by
    have := h x hx
    rw [mul_zero] at this
    exact norm_le_zero_iff.mp this
  -- the residual is affine in `x`
  have hlin : mkr_lin (fun y : Pos => c - r • y) x = (c - r • x) - (c - r • (0 : Pos)) := by
    rw [mkr_lin_apply]
    have hx' : x = ∑ k : Fin 3, x k • mkr_unit k := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
      simpa [mkr_unit] using this.symm
    have h1 : ∀ k : Fin 3, x k • (c - r • mkr_unit k - (c - r • (0 : Pos))) = -(r • (x k • mkr_unit k)) := by
      intro k
      rw [smul_zero, sub_zero, show c - r • mkr_unit k - c = -(r • mkr_unit k) by abel, smul_neg,
        smul_comm]
    simp only [h1, Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [← hx', smul_zero]
    abel
  unfold mkr_res
  rw [hlin]
  show c - r • x - (c - r • (0 : Pos)) - (c - r • x - (c - r • (0 : Pos))) = 0
  exact sub_self _

/-- The affine bounds for one path. -/
theorem mkr_path_affine {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (z : Phase) (hR : 0 < scRf N) (hτ : 0 ≤ scTau N)
    (hτ1 : scTau N ≤ 1) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (a : ℝ) (ha : a ∈ Icc F.α F.θ) :
    let K := 360 * Cf + 360 * Cf ^ 2 + 60 * Cf ^ 3
    let M := K * (scRf N ^ 2 + scTau N ^ 4 * scRf N)
    (∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (mkr_X F N s z a) x‖ ≤ scTau N ^ 2 * M) ∧
    (∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (mkr_V F N s z a) x‖ ≤ scTau N * M) ∧
    (∀ x : Pos, ‖mkr_X F N s z a x - mkr_X F N s z a 0‖ ≤ 2 * scRf N * ‖x‖) ∧
    (∀ x : Pos, ‖x‖ < 3 → ‖mkr_V F N s z a x - mkr_V F N s z a 0‖ ≤ 6 * Cf * scRf N * scTau N) := by
  intro K M
  set R := scRf N with hRd
  set τ := scTau N with hτd
  have hCf := h.env.data.C_pos.le
  have hpad := h.env.data.pad_pos
  have hI : ∀ r ∈ Icc F.α F.θ, r ∈ Icc 0 T := fun r hr =>
    ⟨h.ok.start.trans hr.1, by rw [← h.time]; exact hr.2.trans h.ok.stop⟩
  have hsI : s ∈ Icc F.α F.θ := h.mem
  have hsT := hI s hsI
  have hTe : F.E.T = T := h.time
  have hw : ∀ r ∈ Icc F.α F.θ, r ∈ paddedWindow F.E.T pad := fun r hr =>
    ⟨by linarith [(hI r hr).1], by rw [hTe]; linarith [(hI r hr).2]⟩
  have hdt : ∀ r ∈ Icc F.α F.θ, |r - s| ≤ τ := fun r hr =>
    abs_le.mpr ⟨by linarith [hr.1, hsI.2, h.ok.length], by linarith [hr.2, hsI.1, h.ok.length]⟩
  set X := mkr_X F N s z with hX
  set V := mkr_V F N s z with hV
  let e : ℝ → Pos → Pos := fun r => clampedField F.E.T pad F.E.f r
  obtain ⟨hEc, _, hEb⟩ := clampedField_jets h.env.data
  have heq : ∀ r ∈ Icc F.α F.θ, e r = ChaosF.E F.E.f r := by
    intro r hr
    have : r ∈ Icc (-pad/2) (F.E.T + pad/2) :=
      ⟨by linarith [(hI r hr).1], by rw [hTe]; linarith [(hI r hr).2]⟩
    show clampedField F.E.T pad F.E.f r = _
    unfold clampedField
    rw [fieldClamp_eq this]
  have heb : ∀ r, ∀ n ≤ 3, ∀ x, ‖iteratedFDeriv ℝ n (e r) x‖ ≤ Cf := fun r n hn x => hEb r n hn x
  have hec : ∀ r, ContDiff ℝ 2 (e r) := fun r => hEc.contDiff r
  have helip : ∀ r (x y : Pos), ‖e r y - e r x‖ ≤ Cf * ‖y - x‖ := by
    intro r x y
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun w _ => (hec r).differentiable (by norm_num) w) (fun w _ => ?_) convex_univ trivial trivial
    rw [← norm_iteratedFDeriv_one]
    exact heb r 1 (by norm_num) w
  have hetay : ∀ r (x y : Pos), ‖e r y - e r x - fderiv ℝ (e r) x (y - x)‖ ≤ Cf * ‖y - x‖ ^ 2 := by
    intro r x y
    exact (frozen_affine_error (e r) Set.univ isOpen_univ convex_univ (hec r).contDiffOn Cf hCf
      (fun w _ => heb r 2 (by norm_num) w) x y trivial trivial).1
  have hder : ∀ r ∈ Icc F.α F.θ, ∀ y : Pos,
      HasDerivAt (fun u => X u y) (V r y) r ∧ HasDerivAt (fun u => V u y) (e r (X r y)) r := by
    intro r hr y
    have hd := h.env.flow.deriv s (hw s hsI) r (hw r hr) (z.1 - R • y, z.2)
    rw [heq r hr]
    exact ⟨(ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r hd,
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r hd⟩
  have hXs : ∀ y, X s y = z.1 - R • y := fun y => by
    show (F.E.φ s s _).1 = _
    rw [h.env.flow.self s (hw s hsI)]
  have hVs : ∀ y, V s y = z.2 := fun y => by
    show (F.E.φ s s _).2 = _
    rw [h.env.flow.self s (hw s hsI)]
  have hprop : ∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖X r x - X r 0‖ ≤ 2 * R * ‖x‖ := by
    intro r hr x
    have hh := nc_phase_propagation T pad Cf cf F.E h.env hTe s r hsT (hI r hr)
      (z.1 - R • x, z.2) (z.1 - R • (0 : Pos), z.2)
    have he : Real.exp (max 1 Cf * |r - s|) ≤ 2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdt r hr)
        (le_trans zero_le_one (le_max_left _ _)))).trans hexp
    have hn : ‖((z.1 - R • x, z.2) : Phase) - (z.1 - R • (0 : Pos), z.2)‖ = R * ‖x‖ := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, smul_zero, sub_zero,
        sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR.le]
      exact max_eq_left (mul_nonneg hR.le (norm_nonneg _))
    refine (norm_fst_le _).trans (hh.trans ?_)
    rw [hn]
    exact (mul_le_mul_of_nonneg_left he (mul_nonneg hR.le (norm_nonneg _))).trans_eq (by ring)
  have hprop3 : ∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 → ‖X r x - X r 0‖ ≤ 6 * R := by
    intro r hr x hx
    exact (hprop r hr x).trans ((mul_le_mul_of_nonneg_left hx.le (by positivity)).trans_eq (by ring))
  -- integration from the launch time
  have hint : ∀ (G G' : ℝ → Pos), (∀ r ∈ Icc F.α F.θ, HasDerivAt G (G' r) r) → G s = 0 →
      ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Icc F.α F.θ, ‖G' r‖ ≤ B) → ∀ r ∈ Icc F.α F.θ, ‖G r‖ ≤ B * τ := by
    intro G G' hd h0 B hB hb r hr
    have hh := (convex_Icc F.α F.θ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) hb hsI hr
    rw [h0, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hdt r hr) hB)
  have hstep : ∀ B : ℝ, 0 ≤ B →
      (∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (fun y => e r (X r y)) x‖ ≤ B) →
      (∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (V r) x‖ ≤ B * τ) ∧
      (∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (X r) x‖ ≤ B * τ * τ) := by
    intro B hB hQ
    have hVr : ∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (V r) x‖ ≤ B * τ := by
      intro r hr x hx
      refine hint (fun u => mkr_res (V u) x) (fun u => mkr_res (fun y => e u (X u y)) x)
        (fun u hu => mkr_res_hasDerivAt V (fun u y => e u (X u y)) u x (fun y => (hder u hu y).2))
        ?_ B hB (fun u hu => hQ u hu x hx) r hr
      have : V s = fun _ => z.2 - (0 : ℝ) • (0 : Pos) := by
        funext y; rw [hVs, smul_zero, sub_zero]
      show mkr_res (V s) x = 0
      have hz : V s = fun y => z.2 - (0:ℝ) • y := by funext y; rw [hVs, zero_smul, sub_zero]
      rw [hz]
      exact mkr_res_zero_affine z.2 0 x
    refine ⟨hVr, fun r hr x hx => ?_⟩
    refine hint (fun u => mkr_res (X u) x) (fun u => mkr_res (V u) x)
      (fun u hu => mkr_res_hasDerivAt X V u x (fun y => (hder u hu y).1))
      ?_ (B * τ) (mul_nonneg hB hτ) (fun u hu => hVr u hu x hx) r hr
    show mkr_res (X s) x = 0
    have hz : X s = fun y => z.1 - R • y := funext hXs
    rw [hz]
    exact mkr_res_zero_affine z.1 R x
  -- the force residual
  have hQ0 : ∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 →
      ‖mkr_res (fun y => e r (X r y)) x‖ ≤ 60 * Cf * R := by
    intro r hr x hx
    have hh := mkr_res_le (fun y => e r (X r y)) 0 (6 * Cf * R) (by positivity) (fun y hy => by
      rw [show (0 : Pos →L[ℝ] Pos) y = 0 from rfl, sub_zero]
      exact (helip r _ _).trans ((mul_le_mul_of_nonneg_left (hprop3 r hr y hy) hCf).trans_eq (by ring))) x hx
    exact hh.trans_eq (by ring)
  have hQ1 : ∀ B : ℝ, (∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 → ‖mkr_res (X r) x‖ ≤ B) →
      ∀ r ∈ Icc F.α F.θ, ∀ x : Pos, ‖x‖ < 3 →
        ‖mkr_res (fun y => e r (X r y)) x‖ ≤ Cf * B + 360 * Cf * R ^ 2 := by
    intro B hB r hr x hx
    set L := fderiv ℝ (e r) (X r 0) with hL
    set g : Pos → Pos := fun y => e r (X r y) - e r (X r 0) - L (X r y - X r 0) with hg
    have he : (fun y => e r (X r y)) = fun y => (e r (X r 0) - L (X r 0)) + L (X r y) + g y := by
      funext y
      rw [hg]
      simp only [map_sub]
      abel
    rw [he, mkr_res_split (X r) g L]
    have hLn : ‖L‖ ≤ Cf := by
      rw [hL, ← norm_iteratedFDeriv_one]
      exact heb r 1 (by norm_num) _
    have hg0 : g 0 = 0 := by rw [hg]; simp
    have hgr : ‖mkr_res g x‖ ≤ 10 * (36 * Cf * R ^ 2) := by
      refine mkr_res_le g 0 (36 * Cf * R ^ 2) (by positivity) (fun y hy => ?_) x hx
      rw [show (0 : Pos →L[ℝ] Pos) y = 0 from rfl, sub_zero, hg0, sub_zero]
      refine (hetay r _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hprop3 r hr y hy) 2) hCf).trans_eq
        (by ring)
    refine (norm_add_le _ _).trans (add_le_add ?_ (hgr.trans_eq (by ring)))
    exact (L.le_opNorm _).trans (mul_le_mul hLn (hB r hr x hx) (norm_nonneg _) hCf)
  have h1 := hstep (60 * Cf * R) (by positivity) hQ0
  have h2 := hQ1 _ h1.2
  have h3 := hstep _ (by positivity) h2
  have h4 := hQ1 _ h3.2
  have h5 := hstep _ (by positivity) h4
  have hM : Cf * ((Cf * (60 * Cf * R * τ * τ) + 360 * Cf * R ^ 2) * τ * τ) + 360 * Cf * R ^ 2 ≤ M := by
    have e1 : Cf * ((Cf * (60 * Cf * R * τ * τ) + 360 * Cf * R ^ 2) * τ * τ) + 360 * Cf * R ^ 2 =
        60 * Cf ^ 3 * (τ ^ 4 * R) + 360 * Cf ^ 2 * (τ ^ 2 * R ^ 2) + 360 * Cf * R ^ 2 := by ring
    have e2 : τ ^ 2 * R ^ 2 ≤ R ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hτ hτ1)
    have e3 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 360 * Cf ^ 2 by positivity)
    have e4 : 0 ≤ 360 * Cf * (τ ^ 4 * R) := by positivity
    have e5 : 0 ≤ 360 * Cf ^ 2 * (τ ^ 4 * R) := by positivity
    have e6 : 0 ≤ 60 * Cf ^ 3 * R ^ 2 := by positivity
    rw [e1]
    have e7 : M = (360 * Cf + 360 * Cf ^ 2 + 60 * Cf ^ 3) * (R ^ 2 + τ ^ 4 * R) := rfl
    rw [e7]
    linear_combination e3 + e4 + e5 + e6
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => hprop a ha x, fun x hx => ?_⟩
  · refine (h5.2 a ha x hx).trans ?_
    have := mul_le_mul_of_nonneg_left hM (sq_nonneg τ)
    exact le_trans (le_of_eq (by ring)) this
  · refine (h5.1 a ha x hx).trans ?_
    have := mul_le_mul_of_nonneg_left hM hτ
    exact le_trans (le_of_eq (by ring)) this
  · have hh := hint (fun u => V u x - V u 0) (fun u => e u (X u x) - e u (X u 0))
      (fun u hu => (hder u hu x).2.sub (hder u hu 0).2) (by rw [hVs, hVs, sub_self])
      (6 * Cf * R) (by positivity)
      (fun u hu => (helip u _ _).trans ((mul_le_mul_of_nonneg_left (hprop3 u hu x hx) hCf).trans_eq (by ring)))
      a ha
    exact hh

end ChaosF.S7
