module

public import CoulombCutoff.Long.S7Fluct.RepeatAux
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Infra.VP.Transport

/-!
# Fluctuation-specific inputs of the repetition of Proposition 5 (rev3 §7)

Part of node B.7.3 (rev3 L2208-2234; plan `harness/notes/repeat_plan/PLAN.md`, Part C): the facts
on `ψ = ∇_v b_s` and `ℓ = b_s` that replace, in the ψ-generic §4 chain, the score-specific steps
of Proposition 5. Not consumed yet (the generic layer, plan Part D, will use them).

* `fluctDerivLong`: the explicit derivative
  `√N d/ds⟨𝒵_N(s), b_s⟩ = ∑_i (ψ(z_i)·ΔF_i - 𝓛_s b_s(x_i)) + N ∫ 𝓛_s b_s dμ^f_s` (L2217-2220);
* `hasDNDerivAt_fluctDerivLong` (C1): it is the derivative of `fluctSum` along every particle
  flow (chain rule for the jointly `C¹` map `(s, z) ↦ b_s(z)`, the adjoint equation, transport of
  `f` along the characteristics); these two (and their helpers) live in `IdentityAux.lean`,
  upstream of `Identity.lean` (B.7.2 uses them);
* `fluctDerivLong_add_RcalU_le` (C2, `eq:replace`): `|fluctDerivLong + 𝓡_b| ≤ C` at every
  configuration (C1, B.7.2, uniqueness of derivatives);
* `vGrad_hasDerivAt_along` (C3): `𝔇_0 ψ = -∇_x b_s` along the characteristics (L2232-2233),
  from the second-order expansion `vGrad_along_second_order` (C3a) and the continuity of
  `∇_x b` along the characteristic (`xGrad_along_continuousAt`);
* `vGrad_differentiableAt_window` (C4): joint differentiability of `ψ` on the window;
* `T1fluct`, `quadFluct`, `fluct_taylor_identity` (C5): `eq:taylor` with `ℓ = b_s`.

Differs from the paper: C1 and C2 are stated for `s ∈ [0, T]` (the paper: on the window); C3 is
proved by a difference-quotient argument which avoids the joint continuity of `∇²b` (not part
of `IsAdjointEquation`/`AdjointC2b`); C4 by the pull-back along the flow (paper: implicit).

Main declarations: `fluctDerivLong_add_RcalU_le`,
`xGrad`, `vGrad_hasDerivAt_along`, `vGrad_differentiableAt_window`, `T1fluct`, `quadFluct`,
`fluct_taylor_identity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- **C2** (`eq:replace` for the fluctuation, rev3 L2220-2226): `|fluctDerivLong + 𝓡_b| ≤ C` at
every configuration, uniformly (B.7.2, C1 and uniqueness of derivatives along a particle flow,
which exists, `exists_particleFlow`; B.7.3). -/
theorem fluctDerivLong_add_RcalU_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      |fluctDerivLong ω f b Kε s Z + fluctRcalU (referenceDensity ϕ Cg W fin φ N) b Kε s Z| ≤
        C := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  obtain ⟨C, hC⟩ := fluct_derivative_identity_long ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  refine ⟨C, fun f φ hsol b hb hbC N hN Kε hK s hs Z => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := (mul_nonneg_iff_of_pos_right (by positivity)).1 hK.lipConst_nonneg
  obtain ⟨Φ, hΦ⟩ := exists_particleFlow (N := N) hε hC₀ hK
  obtain ⟨d, hd, hdC⟩ := hC f φ hsol b hb hbC N hN Kε hK Φ hΦ s hs Z
  have h1 := hasDNDerivAt_fluctDerivLong hdata.sign hdata.time_pos hdata.datum hsol.solution
    hsol.initial hb hbC hΦ hs Z
  have hde : d = fluctDerivLong ω f b Kε s Z := HasDerivAt.unique hd h1
  rw [← hde]
  unfold fluctRcalU pairwiseSum
  rw [← sub_eq_add_neg]
  exact hdC

/-! ## `𝔇_0 ψ = -∇_x b_s` (C3) -/

/-- `∇_x b_s(z)` (B.7.3). -/
noncomputable def xGrad (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : Pos :=
  gradient (fun x : Pos => b s (x, z.2)) z.1

/-! ### Helpers for C3a (B.7.3) -/

/-- The components of the derivative of a path in phase space (B.7.3 helper). -/
theorem hasDerivAt_phase_fst_snd {γ : ℝ → Phase} {γ' : Phase} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (γ s).1) γ'.1 t ∧ HasDerivAt (fun s => (γ s).2) γ'.2 t :=
  ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h⟩

/-- Mean value bound on `[[s, u]]`: `‖g u - g s‖ ≤ B |u - s|` (B.7.3 helper). -/
theorem norm_sub_le_of_hasDerivAt_uIcc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → F} {s u B : ℝ} (hg : ∀ r ∈ Set.uIcc s u, HasDerivAt g (g' r) r)
    (hB : ∀ r ∈ Set.uIcc s u, ‖g' r‖ ≤ B) : ‖g u - g s‖ ≤ B * |u - s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hg r hr).hasDerivWithinAt) hB (convex_uIcc s u) Set.left_mem_uIcc
    Set.right_mem_uIcc
  rwa [Real.norm_eq_abs] at this

/-- `⟪∇_v b_s(z), h⟫ = D b_s(z)(0, h)` (B.7.3 helper). -/
theorem inner_vGrad_eq_fderiv_apply {b : ℝ → Phase → ℝ} {s : ℝ} {z : Phase}
    (hd : DifferentiableAt ℝ (b s) z) (h : Pos) :
    inner ℝ (vGrad b s z) h = fderiv ℝ (b s) z ((0 : Pos), h) := by
  have hin : HasFDerivAt (fun v : Pos => ((z.1, v) : Phase))
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hv : HasFDerivAt (fun v : Pos => b s (z.1, v))
      ((fderiv ℝ (b s) z).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) z.2 :=
    hd.hasFDerivAt.comp z.2 hin
  unfold vGrad gradient
  rw [hv.fderiv, InnerProductSpace.toDual_symm_apply]
  simp

/-- `⟪∇_x b_s(z), h⟫ = D b_s(z)(h, 0)` (B.7.3 helper). -/
theorem inner_xGrad_eq_fderiv_apply {b : ℝ → Phase → ℝ} {s : ℝ} {z : Phase}
    (hd : DifferentiableAt ℝ (b s) z) (h : Pos) :
    inner ℝ (xGrad b s z) h = fderiv ℝ (b s) z (h, (0 : Pos)) := by
  have hin : HasFDerivAt (fun x : Pos => ((x, z.2) : Phase))
      ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hx : HasFDerivAt (fun x : Pos => b s (x, z.2))
      ((fderiv ℝ (b s) z).comp ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) z.1 :=
    hd.hasFDerivAt.comp z.1 hin
  unfold xGrad gradient
  rw [hx.fderiv, InnerProductSpace.toDual_symm_apply]
  simp

/-- A `C¹` function with `‖∇g‖ ≤ L` is `L`-Lipschitz (B.7.3 helper). -/
theorem norm_sub_le_of_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {L : ℝ} (hg : Differentiable ℝ g)
    (hL : ∀ a, ‖fderiv ℝ g a‖ ≤ L) (a b : E) : ‖g a - g b‖ ≤ L * ‖a - b‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun z _ => hg z)
    (fun z _ => hL z) convex_univ (Set.mem_univ b) (Set.mem_univ a)

/-- `‖φ_{r,s}(x, v') - φ_{r,s}(x, v)‖ ≤ Cχ ‖v' - v‖` (`char_c2`; B.7.3 helper). -/
theorem AdjointInput.char_vel_lip {ω T CA Cχ C0 CE : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (H : AdjointInput ω f φ T CA Cχ C0 CE) {r s : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) (T + 1)) (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) (x v v' : Pos) :
    ‖φ r s (x, v') - φ r s (x, v)‖ ≤ Cχ * ‖v' - v‖ := by
  obtain ⟨hc, hb⟩ := H.char_c2 r hr s hs
  have := norm_sub_le_of_fderiv_le (hc.differentiable (by norm_num)) (fun z => (hb z).1)
    ((x, v') : Phase) (x, v)
  have e : ‖((x, v') : Phase) - (x, v)‖ = ‖v' - v‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
    exact max_eq_right (norm_nonneg _)
  rwa [e] at this

/-- Positions along two characteristics from `(x, v)` and `(x, v')` at time `s`:
`‖X_{u,s}(x, v') - X_{u,s}(x, v)‖ ≤ Cχ ‖v' - v‖ |u - s|` (B.7.3 helper). -/
theorem AdjointInput.char_pos_diff_le {ω T CA Cχ C0 CE : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (H : AdjointInput ω f φ T CA Cχ C0 CE) {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (hseg : ∀ r ∈ Set.uIcc s u, r ∈ Set.Icc (-1 : ℝ) (T + 1)) (x v v' : Pos) :
    ‖(φ u s (x, v')).1 - (φ u s (x, v)).1‖ ≤ Cχ * ‖v' - v‖ * |u - s| := by
  have hd : ∀ r ∈ Set.uIcc s u, HasDerivAt (fun r => (φ r s (x, v')).1 - (φ r s (x, v)).1)
      ((φ r s (x, v')).2 - (φ r s (x, v)).2) r := fun r _ =>
    (hasDerivAt_phase_fst_snd (H.char.deriv s (x, v') r)).1.sub
      (hasDerivAt_phase_fst_snd (H.char.deriv s (x, v) r)).1
  have := norm_sub_le_of_hasDerivAt_uIcc hd (B := Cχ * ‖v' - v‖) fun r hr =>
    (norm_snd_le (φ r s (x, v') - φ r s (x, v))).trans (H.char_vel_lip (hseg r hr) hs x v v')
  simpa [H.char.self] using this

/-- Velocities along the same two characteristics, with `L` a Lipschitz constant of the
field: `‖V_{u,s}(x, v') - V_{u,s}(x, v) - (v' - v)‖ ≤ L Cχ ‖v' - v‖ |u - s|²`
(B.7.3 helper). -/
theorem AdjointInput.char_vel_diff_le {ω T CA Cχ C0 CE : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (H : AdjointInput ω f φ T CA Cχ C0 CE) {L : ℝ} (hL : 0 ≤ L)
    (hE : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ a a' : Pos,
      ‖selfField ω f r a - selfField ω f r a'‖ ≤ L * ‖a - a'‖) {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (hseg : ∀ r ∈ Set.uIcc s u, r ∈ Set.Icc (-1 : ℝ) (T + 1)) (x v v' : Pos) :
    ‖(φ u s (x, v')).2 - (φ u s (x, v)).2 - (v' - v)‖ ≤ L * Cχ * ‖v' - v‖ * |u - s| ^ 2 := by
  have hd : ∀ r ∈ Set.uIcc s u, HasDerivAt
      (fun r => (φ r s (x, v')).2 - (φ r s (x, v)).2 - (v' - v))
      (selfField ω f r (φ r s (x, v')).1 - selfField ω f r (φ r s (x, v)).1) r := fun r _ => by
    have := ((hasDerivAt_phase_fst_snd (H.char.deriv s (x, v') r)).2.sub
      (hasDerivAt_phase_fst_snd (H.char.deriv s (x, v) r)).2).sub_const (v' - v)
    simpa using this
  have hχ0 : 0 ≤ Cχ := le_trans zero_le_one H.one_le_Cχ
  have := norm_sub_le_of_hasDerivAt_uIcc hd (B := L * (Cχ * ‖v' - v‖ * |u - s|)) fun r hr => by
    refine (hE r (hseg r hr) _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    refine (H.char_pos_diff_le hs (fun r' hr' => hseg r' (Set.uIcc_subset_uIcc_left hr hr'))
      x v v').trans ?_
    exact mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hr) (by positivity)
  have e : (φ s s (x, v')).2 - (φ s s (x, v)).2 - (v' - v) = 0 := by simp [H.char.self]
  rw [e, sub_zero] at this
  calc _ ≤ L * (Cχ * ‖v' - v‖ * |u - s|) * |u - s| := this
    _ = L * Cχ * ‖v' - v‖ * |u - s| ^ 2 := by ring

/-- Positions to second order:
`‖X_{u,s}(x, v') - X_{u,s}(x, v) - (u - s)(v' - v)‖ ≤ L Cχ ‖v' - v‖ |u - s|³`
(B.7.3 helper). -/
theorem AdjointInput.char_pos_diff_sub_le {ω T CA Cχ C0 CE : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (H : AdjointInput ω f φ T CA Cχ C0 CE) {L : ℝ} (hL : 0 ≤ L)
    (hE : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ a a' : Pos,
      ‖selfField ω f r a - selfField ω f r a'‖ ≤ L * ‖a - a'‖) {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (hseg : ∀ r ∈ Set.uIcc s u, r ∈ Set.Icc (-1 : ℝ) (T + 1)) (x v v' : Pos) :
    ‖(φ u s (x, v')).1 - (φ u s (x, v)).1 - (u - s) • (v' - v)‖ ≤
      L * Cχ * ‖v' - v‖ * |u - s| ^ 3 := by
  have hd : ∀ r ∈ Set.uIcc s u, HasDerivAt
      (fun r => (φ r s (x, v')).1 - (φ r s (x, v)).1 - (r - s) • (v' - v))
      ((φ r s (x, v')).2 - (φ r s (x, v)).2 - (v' - v)) r := fun r _ => by
    have h1 := (hasDerivAt_phase_fst_snd (H.char.deriv s (x, v') r)).1.sub
      (hasDerivAt_phase_fst_snd (H.char.deriv s (x, v) r)).1
    have h2 : HasDerivAt (fun r : ℝ => (r - s) • (v' - v)) (v' - v) r := by
      have := ((hasDerivAt_id r).sub_const s).smul_const (v' - v)
      rwa [one_smul] at this
    exact h1.sub h2
  have hχ0 : 0 ≤ Cχ := le_trans zero_le_one H.one_le_Cχ
  have := norm_sub_le_of_hasDerivAt_uIcc hd (B := L * Cχ * ‖v' - v‖ * |u - s| ^ 2) fun r hr => by
    refine (H.char_vel_diff_le hL hE hs
      (fun r' hr' => hseg r' (Set.uIcc_subset_uIcc_left hr hr')) x v v').trans ?_
    have h := Set.abs_sub_left_of_mem_uIcc hr
    have : |r - s| ^ 2 ≤ |u - s| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e : (φ s s (x, v')).1 - (φ s s (x, v)).1 - (s - s) • (v' - v) = 0 := by
    simp [H.char.self]
  rw [e, sub_zero] at this
  calc _ ≤ L * Cχ * ‖v' - v‖ * |u - s| ^ 2 * |u - s| := this
    _ = L * Cχ * ‖v' - v‖ * |u - s| ^ 3 := by ring

/-- The `b`-increment: with `‖∇A_r‖ ≤ C_A Λ` (`src_c2`),
`|(b_u(φ_{u,s}(x, v')) - b_s(x, v')) - (b_u(φ_{u,s}(x, v)) - b_s(x, v))| ≤
C_A Λ Cχ ‖v' - v‖ |u - s|²` (B.7.3 helper). -/
theorem AdjointInput.adjoint_incr_le {ω T CA Cχ C0 CE Λ : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (H : AdjointInput ω f φ T CA Cχ C0 CE)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (hseg : ∀ r ∈ Set.uIcc s u, r ∈ Set.Ioo (-1 : ℝ) (T + 1)) (x v v' : Pos) :
    |(b u (φ u s (x, v')) - b s (x, v')) - (b u (φ u s (x, v)) - b s (x, v))| ≤
      CA * Λ * Cχ * ‖v' - v‖ * |u - s| ^ 2 := by
  have hseg' : ∀ r ∈ Set.uIcc s u, r ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun r hr => Set.Ioo_subset_Icc_self (hseg r hr)
  have hd : ∀ r ∈ Set.uIcc s u, HasDerivAt
      (fun r => b r (φ r s (x, v')) - b r (φ r s (x, v)))
      (-adjointSource ω f b r (φ r s (x, v')).1 - -adjointSource ω f b r (φ r s (x, v)).1) r :=
    fun r hr => (H.hasDerivAt_along hb s (x, v') (hseg r hr)).sub
      (H.hasDerivAt_along hb s (x, v) (hseg r hr))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hbC.bound s hs 0 (by norm_num) (x, v))
  have hχ0 : 0 ≤ Cχ := le_trans zero_le_one H.one_le_Cχ
  have hA : ∀ r ∈ Set.uIcc s u, ∀ a a' : Pos,
      ‖adjointSource ω f b r a - adjointSource ω f b r a'‖ ≤ CA * Λ * ‖a - a'‖ := by
    intro r hr a a'
    have hc := H.src_c2 r (hseg' r hr) b Λ ⟨hbC.contDiff r (hseg' r hr), hbC.bound r (hseg' r hr)⟩
    refine norm_sub_le_of_fderiv_le (hc.1.differentiable (by norm_num)) (fun y => ?_) a a'
    have := hc.2 1 (by norm_num) y
    rwa [norm_iteratedFDeriv_one] at this
  have := norm_sub_le_of_hasDerivAt_uIcc hd (B := CA * Λ * (Cχ * ‖v' - v‖ * |u - s|))
    fun r hr => by
      rw [neg_sub_neg]
      refine (hA r hr _ _).trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg H.CA_nonneg hΛ))
      have h1 : ‖(φ r s (x, v)).1 - (φ r s (x, v')).1‖ ≤ Cχ * ‖v' - v‖ * |r - s| := by
        rw [norm_sub_rev]
        exact H.char_pos_diff_le hs
          (fun r' hr' => hseg' r' (Set.uIcc_subset_uIcc_left hr hr')) x v v'
      exact h1.trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hr)
        (by positivity))
  rw [Real.norm_eq_abs] at this
  have e : (b u (φ u s (x, v')) - b s (x, v')) - (b u (φ u s (x, v)) - b s (x, v)) =
      (b u (φ u s (x, v')) - b u (φ u s (x, v))) -
        (b s (φ s s (x, v')) - b s (φ s s (x, v))) := by
    rw [H.char.self, H.char.self]; ring
  rw [e]
  calc _ ≤ CA * Λ * (Cχ * ‖v' - v‖ * |u - s|) * |u - s| := this
    _ = CA * Λ * Cχ * ‖v' - v‖ * |u - s| ^ 2 := by ring

/-- **C3a**: second-order expansion of `∇_v b` along a characteristic: near `s`,
`‖∇_v b_u(φ_{u,s} z) - ∇_v b_s(z) + (u - s) ∇_x b_u(φ_{u,s} z)‖ ≤ K (u - s)²`.

Informal proof (rev3 L2232-2233, without joint continuity of `∇²b`): fix `e`, `|e| = 1`, `h > 0`,
`z_h = z + h(0, e)`. (i) `m(u) = b_u(φ_{u,s} z_h) - b_u(φ_{u,s} z)` has
`m'(u) = -A_u(X_{u,s} z_h) + A_u(X_{u,s} z)` (`AdjointInput.hasDerivAt_along`), and
`|X_{u,s} z_h - X_{u,s} z| ≤ C_χ h |u - s|` (the positions agree at `u = s`, the velocities differ
by `≤ C_χ h`, `char_c2`), `‖∇A_u‖ ≤ C_A Λ` (`src_c2`), so `|m(u) - m(s)| ≤ C h (u - s)²`.
(ii) For the flow, `X_{u,s} z_h - X_{u,s} z = (u - s) h e + O(h (u - s)²)` and
`V_{u,s} z_h - V_{u,s} z = h e + O(h (u - s)²)` (integrate `Ẋ = V`, `V̇ = E(X)`, `‖∇E‖ ≤ C`).
(iii) Taylor at order 2 for `b_u` (`‖∇²b_u‖ ≤ Λ`) at `φ_{u,s} z` and for `b_s` at `z` gives
`m(u) = h[(u - s) ∇_x b_u(φ_{u,s} z)·e + ∇_v b_u(φ_{u,s} z)·e] + O(h (u - s)²) + O(h²)` and
`m(s) = h ∇_v b_s(z)·e + O(h²)`. Divide by `h`, let `h → 0`, take the sup over `e`.

Lean proof: the limit `h → 0` is replaced by a Lipschitz bound on the velocity slice
`g(v') = b_u(φ_{u,s}(x, v')) - b_s(x, v') - D b_u(w)(φ_{u,s}(x, v') - (x + (u - s)v', v'))`:
`|g(v') - g(v)| ≤ K (u - s)² |v' - v|` (`AdjointInput.adjoint_incr_le`,
`char_pos_diff_sub_le`, `char_vel_diff_le`), so `‖Dg(v)‖ ≤ K (u - s)²`
(`HasFDerivAt.le_of_lip'`), and `Dg(v) = ⟪∇_v b_u(w) - ∇_v b_s(z) + (u - s)∇_x b_u(w), ·⟫`. -/
theorem vGrad_along_second_order {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ u, |u - s| < δ →
      ‖vGrad b u (φ u s z) - vGrad b s z + (u - s) • xGrad b u (φ u s z)‖ ≤ K * (u - s) ^ 2 := by
  obtain ⟨CA, Cχ, C0, CE, hIn⟩ := adjointInput_long ω hω T hT W n fin hD
  have H := hIn f hf h0 φ hφ
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  have V := hC f hf h0 φ hφ
  have hsI : s ∈ Set.Icc (-1 : ℝ) (T + 1) := Set.Ioo_subset_Icc_self hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (V.field_le s hsI 0)
  have hE : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ a a' : Pos,
      ‖selfField ω f r a - selfField ω f r a'‖ ≤ C * ‖a - a'‖ := fun r hr a a' =>
    norm_sub_le_of_fderiv_le ((V.field_contDiff r hr).differentiable (by norm_num))
      (V.fderiv_field_le r hr) a a'
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hbC.bound s hsI 0 (by norm_num) z)
  have hχ0 : 0 ≤ Cχ := le_trans zero_le_one H.one_le_Cχ
  have hCA := H.CA_nonneg
  set K := CA * Λ * Cχ + Λ * (C * Cχ) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, min 1 (min (s + 1) (T + 1 - s)),
    lt_min one_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2])), fun u hu => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hseg : ∀ r ∈ Set.uIcc s u, r ∈ Set.Ioo (-1 : ℝ) (T + 1) := by
    intro r hr
    have h := Set.abs_sub_left_of_mem_uIcc hr
    obtain ⟨a1, a2⟩ := abs_lt.1 (h.trans_lt hu2)
    obtain ⟨b1, b2⟩ := abs_lt.1 (h.trans_lt hu3)
    exact ⟨by linarith, by linarith⟩
  have hseg' : ∀ r ∈ Set.uIcc s u, r ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun r hr => Set.Ioo_subset_Icc_self (hseg r hr)
  have huI : u ∈ Set.Icc (-1 : ℝ) (T + 1) := hseg' u Set.right_mem_uIcc
  rcases z with ⟨x, v⟩
  set w := φ u s (x, v) with hw
  have hbu : ContDiff ℝ 2 (b u) := hbC.contDiff u huI
  have hbs : ContDiff ℝ 2 (b s) := hbC.contDiff s hsI
  have hφu : ContDiff ℝ 2 (φ u s) := (H.char_c2 u huI s hsI).1
  set Du := fderiv ℝ (b u) w with hDu
  have hDuΛ : ‖Du‖ ≤ Λ := by
    have := hbC.bound u huI 1 (by norm_num) w
    rwa [norm_iteratedFDeriv_one] at this
  set J : Pos →L[ℝ] Phase := (0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos) with hJ
  set P : Pos →L[ℝ] Phase :=
    ((u - s) • ContinuousLinearMap.id ℝ Pos).prod (ContinuousLinearMap.id ℝ Pos) with hP
  have hin : HasFDerivAt (fun v' : Pos => ((x, v') : Phase)) J v :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h1 : HasFDerivAt (fun v' : Pos => φ u s (x, v')) ((fderiv ℝ (φ u s) (x, v)).comp J) v :=
    (hφu.differentiable (by norm_num) (x, v)).hasFDerivAt.comp v hin
  have h2 : HasFDerivAt (fun v' => b u (φ u s (x, v')))
      (Du.comp ((fderiv ℝ (φ u s) (x, v)).comp J)) v :=
    (hbu.differentiable (by norm_num) w).hasFDerivAt.comp v h1
  have h3 : HasFDerivAt (fun v' => b s (x, v')) ((fderiv ℝ (b s) (x, v)).comp J) v :=
    (hbs.differentiable (by norm_num) (x, v)).hasFDerivAt.comp v hin
  have h4 : HasFDerivAt (fun v' : Pos => ((x + (u - s) • v', v') : Phase)) P v := by
    have e : (fun v' : Pos => ((x + (u - s) • v', v') : Phase)) =
        fun v' => ((x, (0 : Pos)) : Phase) + P v' := by
      funext v'
      ext <;> simp [hP]
    rw [e]
    exact (P.hasFDerivAt (x := v)).const_add _
  have h5 := Du.hasFDerivAt.comp v (h1.sub h4)
  have hgd := (h2.sub h3).sub h5
  have hlip : ∀ v' : Pos,
      ‖(b u (φ u s (x, v')) - b s (x, v') -
          Du (φ u s (x, v') - ((x + (u - s) • v', v') : Phase))) -
        (b u (φ u s (x, v)) - b s (x, v) -
          Du (φ u s (x, v) - ((x + (u - s) • v, v) : Phase)))‖ ≤
        K * (u - s) ^ 2 * ‖v' - v‖ := by
    intro v'
    set Δ : Phase := (φ u s (x, v') - ((x + (u - s) • v', v') : Phase)) -
      (φ u s (x, v) - ((x + (u - s) • v, v) : Phase)) with hΔ
    have hΔ1 : Δ.1 = (φ u s (x, v')).1 - (φ u s (x, v)).1 - (u - s) • (v' - v) := by
      simp only [hΔ, Prod.fst_sub]
      rw [smul_sub]; abel
    have hΔ2 : Δ.2 = (φ u s (x, v')).2 - (φ u s (x, v)).2 - (v' - v) := by
      simp only [hΔ, Prod.snd_sub]
      abel
    have hus : |u - s| ≤ 1 := hu1.le
    have hcube : |u - s| ^ 3 ≤ |u - s| ^ 2 := by
      have : |u - s| ^ 3 = |u - s| ^ 2 * |u - s| := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hus
    have hΔn : ‖Δ‖ ≤ C * Cχ * ‖v' - v‖ * |u - s| ^ 2 := by
      rw [Prod.norm_def, hΔ1, hΔ2]
      refine max_le ?_ (H.char_vel_diff_le hC0 hE hsI hseg' x v v')
      refine (H.char_pos_diff_sub_le hC0 hE hsI hseg' x v v').trans ?_
      exact mul_le_mul_of_nonneg_left hcube (by positivity)
    have hA := H.adjoint_incr_le hb hbC hsI hseg x v v'
    have e : (b u (φ u s (x, v')) - b s (x, v') -
          Du (φ u s (x, v') - ((x + (u - s) • v', v') : Phase))) -
        (b u (φ u s (x, v)) - b s (x, v) -
          Du (φ u s (x, v) - ((x + (u - s) • v, v) : Phase))) =
        ((b u (φ u s (x, v')) - b s (x, v')) - (b u (φ u s (x, v)) - b s (x, v))) - Du Δ := by
      simp only [hΔ, map_sub]; ring
    rw [e, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have hD : |Du Δ| ≤ Λ * (C * Cχ * ‖v' - v‖ * |u - s| ^ 2) := by
      rw [← Real.norm_eq_abs]
      exact (Du.le_opNorm Δ).trans (mul_le_mul hDuΛ hΔn (norm_nonneg _) hΛ)
    have hsq : |u - s| ^ 2 = (u - s) ^ 2 := sq_abs _
    rw [hsq] at hA hD
    calc _ ≤ CA * Λ * Cχ * ‖v' - v‖ * (u - s) ^ 2 + Λ * (C * Cχ * ‖v' - v‖ * (u - s) ^ 2) :=
          add_le_add hA hD
      _ = K * (u - s) ^ 2 * ‖v' - v‖ := by rw [hK]; ring
  have hnorm := hgd.le_of_lip' (by positivity) (Filter.Eventually.of_forall hlip)
  set D' := Du.comp ((fderiv ℝ (φ u s) (x, v)).comp J) - (fderiv ℝ (b s) (x, v)).comp J -
    Du.comp ((fderiv ℝ (φ u s) (x, v)).comp J - P) with hD'
  set Y := vGrad b u w - vGrad b s (x, v) + (u - s) • xGrad b u w with hY
  have hYe : ∀ e : Pos, inner ℝ Y e = D' e := by
    intro e
    have hPe : P e = (u - s) • ((e, (0 : Pos)) : Phase) + ((0 : Pos), e) := by
      ext <;> simp [hP]
    have hJe : J e = ((0 : Pos), e) := by simp [hJ]
    have hdu : DifferentiableAt ℝ (b u) w := hbu.differentiable (by norm_num) w
    have hds : DifferentiableAt ℝ (b s) (x, v) := hbs.differentiable (by norm_num) (x, v)
    rw [hY, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_vGrad_eq_fderiv_apply hdu, inner_vGrad_eq_fderiv_apply hds,
      inner_xGrad_eq_fderiv_apply hdu]
    have hD'e : D' e = Du (P e) - fderiv ℝ (b s) (x, v) (J e) := by
      have h : D' e = Du (fderiv ℝ (φ u s) (x, v) (J e)) - fderiv ℝ (b s) (x, v) (J e) -
          Du (fderiv ℝ (φ u s) (x, v) (J e) - P e) := by
        rw [hD']; rfl
      rw [h, map_sub]
      abel
    rw [hD'e, hPe, hJe, map_add, map_smul, smul_eq_mul]
    ring
  have hYY : ‖Y‖ * ‖Y‖ ≤ K * (u - s) ^ 2 * ‖Y‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, hYe Y]
    exact (le_abs_self _).trans ((D'.le_opNorm Y).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  rcases (norm_nonneg Y).eq_or_lt with h0' | hpos
  · rw [← h0']; positivity
  · exact le_of_mul_le_mul_right hYY hpos

/-- **C3b**: `u ↦ ∇_x b_u(φ_{u,s} z)` is continuous at `s` (B.7.3): `b` is jointly `C¹` on the
open window (`IsAdjointEquation.contDiffOn`), so
`(u, w) ↦ D b(u, w)` is continuous there (`ContDiffOn.continuousOn_fderiv_of_isOpen`);
`∇_x b_u(w) = (toDual)⁻¹ (D b(u, w) ∘ (0, inl))` (as `gradient_slice_eq` for the velocity), and
`u ↦ (u, φ_{u,s} z)` is continuous (`IsVlasovCharacteristic.continuous`) with value `(s, z)` at
`u = s`. -/
theorem xGrad_along_continuousAt {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    ContinuousAt (fun u => xGrad b u (φ u s z)) s := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  set J : Pos →L[ℝ] ℝ × Phase :=
    (0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) with hJ
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hγ : Continuous (fun u : ℝ => ((u, φ u s z) : ℝ × Phase)) :=
    continuous_id.prodMk ((IsVlasovCharacteristic.continuous hω' hf hφ).comp
      (by fun_prop : Continuous fun u : ℝ => (u, s, z)))
  have hfd : ContinuousOn (fun p => fderiv ℝ B p) (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
    hb.contDiffOn.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hc0 : ContinuousAt (fun p => fderiv ℝ B p) ((s, φ s s z) : ℝ × Phase) :=
    hfd.continuousAt (hopen.mem_nhds
      (show ((s, φ s s z) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) from
        ⟨hs, trivial⟩))
  have hc1 : ContinuousAt (fun u => fderiv ℝ B (u, φ u s z)) s :=
    ContinuousAt.comp (g := fun p => fderiv ℝ B p) (f := fun u : ℝ => ((u, φ u s z) : ℝ × Phase))
      (x := s) hc0 hγ.continuousAt
  have hc2 : ContinuousAt (fun u => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ B (u, φ u s z)).comp J)) s :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp
      (hc1.clm_comp continuousAt_const)
  refine hc2.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  have hu' : ((u, φ u s z) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) :=
    ⟨hu, trivial⟩
  have hBd : HasFDerivAt B (fderiv ℝ B (u, φ u s z)) (u, φ u s z) :=
    ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds hu')).hasFDerivAt
  have hin : HasFDerivAt (fun x : Pos => ((u, (x, (φ u s z).2)) : ℝ × Phase)) J (φ u s z).1 :=
    (hasFDerivAt_const u _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have hx : HasFDerivAt (fun x : Pos => b u (x, (φ u s z).2))
      ((fderiv ℝ B (u, φ u s z)).comp J) (φ u s z).1 := by
    have := hBd.comp (φ u s z).1 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  unfold xGrad gradient
  rw [hx.fderiv]

/-- **C3** (`𝔇_0 ψ = -∇_x b_s` along the characteristics, rev3 L2232-2233; B.7.3):
`d/du ∇_v b_u(φ_{u,s} z)|_{u = s} = -∇_x b_s(z)`. From the second-order expansion (C3a) and the
continuity of `∇_x b` along the characteristic (C3b):
`ψ_u(φ_{u,s} z) - ψ_s(z) + (u - s)∇_x b_s(z) = -(u - s)(∇_x b_u(φ_{u,s} z) - ∇_x b_s(z)) + O((u-s)²)`. -/
theorem vGrad_hasDerivAt_along {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    HasDerivAt (fun u => vGrad b u (φ u s z)) (-xGrad b s z) s := by
  obtain ⟨K, δ, hδ, hK⟩ := vGrad_along_second_order hω hT hD hf h0 hφ hb hbC hs z
  have hc := xGrad_along_continuousAt hω hf hφ hb hs z
  have hself : φ s s z = z := hφ.self s z
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc' := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  obtain ⟨δ', hδ', hδ'c⟩ := hc'
  have hK0 : 0 ≤ |K| := abs_nonneg K
  filter_upwards [Metric.ball_mem_nhds s (lt_min hδ (lt_min hδ'
    (show (0 : ℝ) < ε / (2 * (|K| + 1)) by positivity)))] with u hu
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have h1 := hK u hu1
  have h2 : ‖xGrad b u (φ u s z) - xGrad b s z‖ < ε / 2 := by
    have := hδ'c (x := u) (by rwa [Real.dist_eq])
    rwa [dist_eq_norm, hself] at this
  have heq : vGrad b u (φ u s z) - vGrad b s (φ s s z) - (u - s) • -xGrad b s z =
      (vGrad b u (φ u s z) - vGrad b s z + (u - s) • xGrad b u (φ u s z)) -
        (u - s) • (xGrad b u (φ u s z) - xGrad b s z) := by
    rw [hself, smul_sub, smul_neg]; abel
  rw [heq, Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hus : |u - s| * |u - s| ≤ |u - s| * (ε / (2 * (|K| + 1))) :=
    mul_le_mul_of_nonneg_left hu3.le (abs_nonneg _)
  have hK' : K * (u - s) ^ 2 ≤ (|K| + 1) * (|u - s| * |u - s|) := by
    rw [abs_mul_abs_self, ← sq]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (sq_nonneg _)
  have hK'' : (|K| + 1) * (|u - s| * (ε / (2 * (|K| + 1)))) = |u - s| * (ε / 2) := by
    field_simp
  have h3 : |u - s| * ‖xGrad b u (φ u s z) - xGrad b s z‖ ≤ |u - s| * (ε / 2) :=
    mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left hus (show (0 : ℝ) ≤ |K| + 1 by positivity)
  linarith

/-! ## Joint differentiability of `ψ` (C4) -/

/-- `(u, w) ↦ ∇_x b_u(w)` is continuous at every point of the window (`b` jointly `C¹`;
B.7.3 helper, as `xGrad_along_continuousAt`). -/
theorem xGrad_continuousAt {ω T : ℝ} {f b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (w : Phase) :
    ContinuousAt (fun p : ℝ × Phase => xGrad b p.1 p.2) (s, w) := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  set J : Pos →L[ℝ] ℝ × Phase :=
    (0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) with hJ
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hfd : ContinuousOn (fun p => fderiv ℝ B p) (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
    hb.contDiffOn.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hmem : ((s, w) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) :=
    ⟨hs, trivial⟩
  have hc0 : ContinuousAt (fun p => fderiv ℝ B p) ((s, w) : ℝ × Phase) :=
    hfd.continuousAt (hopen.mem_nhds hmem)
  have hc2 : ContinuousAt (fun p : ℝ × Phase => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ B p).comp J)) (s, w) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp
      (hc0.clm_comp continuousAt_const)
  refine hc2.congr ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  have hBd : HasFDerivAt B (fderiv ℝ B p) p :=
    ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds hp)).hasFDerivAt
  have hin : HasFDerivAt (fun x : Pos => ((p.1, (x, p.2.2)) : ℝ × Phase)) J p.2.1 :=
    (hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have hx : HasFDerivAt (fun x : Pos => b p.1 (x, p.2.2)) ((fderiv ℝ B p).comp J) p.2.1 := by
    have := hBd.comp p.2.1 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  unfold xGrad gradient
  rw [hx.fderiv]

/-- **C4**: `ψ = ∇_v b` is jointly differentiable at every point of the window.

Informal proof (no joint continuity of `∇²b` needed): pull back by the flow,
`ψ̂(u, y) = ψ(u, φ_{u,0} y)`. Its time derivative is `-∇_x b_u(φ_{u,0} y)` (C3 with the group
law `IsVlasovCharacteristic.comp`), jointly continuous (`b` jointly `C¹`); for each `u` it is
`C¹` in `y` (`b_u ∈ C²`, `φ_{u,0} ∈ C²`, `char_c2`) with `y`-derivative continuous in `(u, y)`
(Hölder bounds of `VPBoundsLong.flow_holder`, `AdjointInput.char_init`); hence `ψ̂` is jointly
differentiable (`hasFDerivAt_uncurry_of_hasDerivAt_fst`, Infra/Flow/JointC2). Then
`ψ(u, w) = ψ̂(u, φ_{0,u} w)` with `(u, w) ↦ (u, φ_{0,u} w)` jointly `C¹`
(`IsVlasovCharacteristic.contDiff_one_initial`), and the chain rule applies.

Lean proof: base time `s` instead of `0`, `ψ̂(u, y) = ψ_u(φ_{u,s} y)`; only differentiability of
`ψ̂(s, ·) = ψ_s` at `z` is needed (`hasFDerivAt_uncurry_of_hasDerivAt_fst` asks for the second
partial at the point only), so the Hölder bounds are not used. -/
theorem vGrad_differentiableAt_window {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    DifferentiableAt ℝ (fun q : ℝ × Phase => vGrad b q.1 q.2) (s, z) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  set g : ℝ → Phase → Pos := fun u y => vGrad b u (φ u s y) with hg
  set g₁ : ℝ → Phase → Pos := fun u y => -xGrad b u (φ u s y) with hg₁
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  -- the time partial of the pull-back (C3 and the group law)
  have h1 : ∀ᶠ p in 𝓝 ((s, z) : ℝ × Phase), HasDerivAt (g · p.2) (g₁ p.1 p.2) p.1 := by
    filter_upwards [hopen.mem_nhds (show ((s, z) : ℝ × Phase) ∈ _ from ⟨hs, trivial⟩)]
      with p hp
    have hC3 := vGrad_hasDerivAt_along hω hT hD hf h0 hφ hb hbC hp.1 (φ p.1 s p.2)
    have e : (fun u => vGrad b u (φ u p.1 (φ p.1 s p.2))) = (g · p.2) := by
      funext u
      simp only [hg]
      rw [IsVlasovCharacteristic.comp hω' hf hφ u p.1 s p.2]
    rw [e] at hC3
    exact hC3
  -- its continuity
  have hγ : Continuous (fun p : ℝ × Phase => ((p.1, φ p.1 s p.2) : ℝ × Phase)) :=
    continuous_fst.prodMk ((IsVlasovCharacteristic.continuous hω' hf hφ).comp
      (by fun_prop : Continuous fun p : ℝ × Phase => (p.1, s, p.2)))
  have hc : ContinuousAt (fun p : ℝ × Phase => g₁ p.1 p.2) (s, z) :=
    (ContinuousAt.comp (g := fun p : ℝ × Phase => xGrad b p.1 p.2)
      (f := fun p : ℝ × Phase => ((p.1, φ p.1 s p.2) : ℝ × Phase)) (x := ((s, z) : ℝ × Phase))
      (xGrad_continuousAt hb hs (φ s s z)) hγ.continuousAt).neg
  -- the space derivative at time `s`
  have hbs : ContDiff ℝ 2 (b s) := hbC.contDiff s (Set.Ioo_subset_Icc_self hs)
  have hgs : g s = vGrad b s := by
    funext y
    simp only [hg, hφ.self]
  have hvd : DifferentiableAt ℝ (vGrad b s) z := by
    have e : vGrad b s = fun y => velGrad (fderiv ℝ (b s) y) :=
      funext fun y => vGrad_eq_velGrad (hbs.differentiable (by norm_num) y)
    rw [e]
    exact velGrad.differentiableAt.comp z
      ((hbs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
  have h2 : HasFDerivAt (g s) (fderiv ℝ (vGrad b s) z) z := by
    rw [hgs]
    exact hvd.hasFDerivAt
  have hψ := (hasFDerivAt_uncurry_of_hasDerivAt_fst h1 hc h2).differentiableAt
  -- push forward by `(u, w) ↦ (u, φ_{s,u} w)`
  set m : ℝ × Phase → ℝ × Phase := fun q => (q.1, φ s q.1 q.2) with hm
  have hmd : DifferentiableAt ℝ m (s, z) :=
    differentiableAt_fst.prodMk
      ((IsVlasovCharacteristic.contDiff_one_initial hω' hf hφ s).differentiable one_ne_zero (s, z))
  have hm0 : m (s, z) = (s, z) := by simp [hm, hφ.self]
  have hψ' : DifferentiableAt ℝ (fun p : ℝ × Phase => g p.1 p.2) (m (s, z)) := by
    rw [hm0]
    exact hψ
  have hcomp := hψ'.comp (s, z) hmd
  have e : (fun q : ℝ × Phase => vGrad b q.1 q.2) = (fun p : ℝ × Phase => g p.1 p.2) ∘ m := by
    funext q
    simp only [Function.comp_apply, hm, hg]
    rw [IsVlasovCharacteristic.comp hω' hf hφ q.1 s q.1 q.2, hφ.self]
  rw [e]
  exact hcomp

/-! ## The Taylor identity with `ℓ = b` (C5) -/

/-- `T_1 = ∑_i (b(z_i) - b(z̃_i) + ψ(z̃_i)·d_i)`, `d_i = ṽ_i - v_i` (`eq:taylor` with `ℓ = b_s`,
rev3 L1281, L2231; B.7.3). -/
noncomputable def T1fluct (b : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z Zt : Config N) : ℝ :=
  ∑ i, (b t (Z i) - b t (Zt i) + inner ℝ (vGrad b t (Zt i)) ((Zt i).2 - (Z i).2))

/-- The quadratic remainder `∑_i ((D_vψ)(z̃_i) e_i - (D_xψ)(z̃_i) d_i)·d_i` (the second sum of
`taylorRHS` with `ψ = ∇_v b`; B.7.3). -/
noncomputable def quadFluct (b : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Zt : Config N)
    (dv ev : Fin N → Pos) : ℝ :=
  ∑ i, inner ℝ
    (fderiv ℝ (fun v : Pos => vGrad b t ((Zt i).1, v)) (Zt i).2 (ev i) -
      fderiv ℝ (fun x : Pos => vGrad b t (x, (Zt i).2)) (Zt i).1 (dv i))
    (dv i)

/-- `⟪∇_x b_t(z), h⟫ = D b(t, z)(0, h, 0)` on the window (B.7.3 helper). -/
theorem inner_xGrad_eq_fderiv {ω T : ℝ} {f b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) (h : Pos) :
    inner ℝ (xGrad b t z) h =
      fderiv ℝ (fun p : ℝ × Phase => b p.1 p.2) (t, z) ((0 : ℝ), (h, (0 : Pos))) := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hBd : HasFDerivAt B (fderiv ℝ B (t, z)) (t, z) :=
    ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds ⟨ht, trivial⟩)).hasFDerivAt
  set J : Pos →L[ℝ] ℝ × Phase :=
    (0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) with hJ
  have hin : HasFDerivAt (fun x : Pos => ((t, (x, z.2)) : ℝ × Phase)) J z.1 :=
    (hasFDerivAt_const t _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have hx : HasFDerivAt (fun x : Pos => b t (x, z.2)) ((fderiv ℝ B (t, z)).comp J) z.1 := by
    have := hBd.comp z.1 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  unfold xGrad gradient
  rw [hx.fderiv, InnerProductSpace.toDual_symm_apply]
  simp [hJ]

/-- `⟪∇_v b_t(z), h⟫ = D b(t, z)(0, 0, h)` on the window (B.7.3 helper). -/
theorem inner_vGrad_eq_fderiv {ω T : ℝ} {f b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) (h : Pos) :
    inner ℝ (vGrad b t z) h =
      fderiv ℝ (fun p : ℝ × Phase => b p.1 p.2) (t, z) ((0 : ℝ), ((0 : Pos), h)) := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hBd : HasFDerivAt B (fderiv ℝ B (t, z)) (t, z) :=
    ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds ⟨ht, trivial⟩)).hasFDerivAt
  set J : Pos →L[ℝ] ℝ × Phase :=
    (0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) with hJ
  have hin : HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase)) J z.2 :=
    (hasFDerivAt_const t _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hv : HasFDerivAt (fun v : Pos => b t (z.1, v)) ((fderiv ℝ B (t, z)).comp J) z.2 := by
    have := hBd.comp z.2 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  unfold vGrad gradient
  rw [hv.fderiv, InnerProductSpace.toDual_symm_apply]
  simp [hJ]

/-- `b` along a differentiable path `γ`, `γ'(t) = (u, w)` (B.7.3 helper; the adjoint equation):
`d/ds b_s(γ(s)) = -𝓛_t b_t(x) + ∇_x b_t(γ)·(u - v) + ∇_v b_t(γ)·(w - E_t(x))`, `γ(t) = (x, v)`. -/
theorem hasDerivAt_adjoint_path {ω T : ℝ} {f b : ℝ → Phase → ℝ}
    (hb : IsAdjointEquation ω f T b) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1))
    {γ : ℝ → Phase} {u w : Pos} (hγ : HasDerivAt γ (u, w) t) :
    HasDerivAt (fun s => b s (γ s))
      (-adjointSource ω f b t (γ t).1 + inner ℝ (xGrad b t (γ t)) (u - (γ t).2) +
        inner ℝ (vGrad b t (γ t)) (w - selfField ω f t (γ t).1)) t := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hBd : HasFDerivAt B (fderiv ℝ B (t, γ t)) (t, γ t) :=
    ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds ⟨ht, trivial⟩)).hasFDerivAt
  have hp : HasDerivAt (fun s => ((s, γ s) : ℝ × Phase)) ((1 : ℝ), (u, w)) t :=
    (hasDerivAt_id t).prodMk hγ
  have hcomp := hBd.comp_hasDerivAt t hp
  set E := selfField ω f t (γ t).1 with hE
  have hsplit : ((1 : ℝ), (u, w)) = ((1 : ℝ), ((γ t).2, E)) + ((0 : ℝ), (u - (γ t).2, (0 : Pos))) +
      ((0 : ℝ), ((0 : Pos), w - E)) := by
    ext <;> simp
  have heq := hb.equation t ht (γ t).1 (γ t).2
  simp only [Prod.mk.eta] at heq
  have hval : fderiv ℝ B (t, γ t) ((1 : ℝ), (u, w)) =
      -adjointSource ω f b t (γ t).1 + inner ℝ (xGrad b t (γ t)) (u - (γ t).2) +
        inner ℝ (vGrad b t (γ t)) (w - E) := by
    rw [hsplit, map_add, map_add, heq, inner_xGrad_eq_fderiv hb ht, inner_vGrad_eq_fderiv hb ht]
  rw [← hval]
  exact hcomp

/-- `ψ = ∇_v b` along a differentiable path `γ`, `γ'(t) = (u, w)`, where `ψ` is jointly
differentiable at `(t, γ(t))` (B.7.3 helper; C3 and the chain rule along the characteristic):
`d/ds ψ_s(γ(s)) = -∇_x b_t(γ) + D_xψ (u - v) + D_vψ (w - E_t(x))`. -/
theorem hasDerivAt_vGrad_path {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1)) {γ : ℝ → Phase} {u w : Pos}
    (hγ : HasDerivAt γ (u, w) t)
    (hψ : DifferentiableAt ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (t, γ t)) :
    HasDerivAt (fun s => vGrad b s (γ s))
      (-xGrad b t (γ t) + fderiv ℝ (fun x : Pos => vGrad b t (x, (γ t).2)) (γ t).1 (u - (γ t).2) +
        fderiv ℝ (fun v : Pos => vGrad b t ((γ t).1, v)) (γ t).2
          (w - selfField ω f t (γ t).1)) t := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  set Ψ : ℝ × Phase → Pos := fun p => vGrad b p.1 p.2 with hΨ
  set z := γ t with hz
  set L := fderiv ℝ Ψ (t, z) with hL
  have hΨd : HasFDerivAt Ψ L (t, z) := hψ.hasFDerivAt
  set E := selfField ω f t z.1 with hE
  have hc : HasDerivAt (fun r => φ r t z) (z.2, E) t := by
    have := hφ.deriv t z t
    rwa [hφ.self] at this
  have hc' : HasDerivAt (fun r => ((r, φ r t z) : ℝ × Phase)) ((1 : ℝ), (z.2, E)) t :=
    (hasDerivAt_id t).prodMk hc
  have hcomp1 := hΨd.comp_hasDerivAt_of_eq t hc' (by simp [hφ.self])
  have hC3 := vGrad_hasDerivAt_along hω hT hD hf h0 hφ hb hbC ht z
  have e1 : L ((1 : ℝ), (z.2, E)) = -xGrad b t z := hcomp1.unique hC3
  have hxp : HasFDerivAt (fun x : Pos => vGrad b t (x, z.2))
      (L.comp ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod
        (0 : Pos →L[ℝ] Pos)))) z.1 := by
    have hin : HasFDerivAt (fun x : Pos => ((t, (x, z.2)) : ℝ × Phase))
        ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) z.1 :=
      (hasFDerivAt_const t _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    have := hΨd.comp z.1 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hΨ] using this
  have hvp : HasFDerivAt (fun v : Pos => vGrad b t (z.1, v))
      (L.comp ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod
        (ContinuousLinearMap.id ℝ Pos)))) z.2 := by
    have hin : HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase))
        ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) z.2 :=
      (hasFDerivAt_const t _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have := hΨd.comp z.2 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hΨ] using this
  have hp : HasDerivAt (fun s => ((s, γ s) : ℝ × Phase)) ((1 : ℝ), (u, w)) t :=
    (hasDerivAt_id t).prodMk hγ
  have hcomp := hΨd.comp_hasDerivAt t hp
  have hsplit : ((1 : ℝ), (u, w)) = ((1 : ℝ), (z.2, E)) + ((0 : ℝ), (u - z.2, (0 : Pos))) +
      ((0 : ℝ), ((0 : Pos), w - E)) := by
    ext <;> simp
  have hval : L ((1 : ℝ), (u, w)) = -xGrad b t z +
      fderiv ℝ (fun x : Pos => vGrad b t (x, z.2)) z.1 (u - z.2) +
      fderiv ℝ (fun v : Pos => vGrad b t (z.1, v)) z.2 (w - E) := by
    rw [hsplit, map_add, map_add, e1, hxp.fderiv, hvp.fderiv]
    simp
  rw [← hval]
  exact hcomp

/-- **C5**: the Taylor identity with `ℓ = b` (rev3 L1281-1300, L2231-2234; analogue
of `taylor_identity`): along a particle trajectory `Z(s)` and a differentiable path `Z̃(s)` with
the same positions, `d/ds T_1 = fluctDerivLong(Z) - fluctDerivLong(Z̃) + quad`, i.e.
`𝓡(Z) + 𝔇_N T_1 = 𝓡(Z̃) + quad` for `𝓡 = -fluctDerivLong`.

Informal proof, `d_i = ṽ_i - v_i`, `e_i = ṽ_i' - E(x_i)`, `x̃_i = x_i`:
(i) `d/ds b_s(z_i) = -A(x_i) + ψ(z_i)·(F_i - E(x_i))` (`hasDerivAt_adjoint_particle_long`);
(ii) `d/ds b_s(z̃_i) = D b(s, z̃_i)(1, v_i, ṽ_i') = -A(x_i) - ∇_x b(z̃_i)·d_i + ψ(z̃_i)·e_i`
(chain rule, split `(1, v_i, ṽ_i') = (1, ṽ_i, E(x_i)) + (0, -d_i, e_i)`, the adjoint equation);
(iii) `d/ds ψ_s(z̃_i)·d_i = (Dψ(s, z̃_i)(1, v_i, ṽ_i'))·d_i + ψ(z̃_i)·(ṽ_i' - F_i)` with
`Dψ(s, z̃_i)(1, ṽ_i, E(x_i)) = -∇_x b_s(z̃_i)` (C3 and the chain rule along the characteristic,
using `hψ`), so `Dψ(s, z̃_i)(1, v_i, ṽ_i') = -∇_x b_s(z̃_i) - D_xψ d_i + D_vψ e_i`.
Summing (i) - (ii) + (iii): the `A(x_i)` and `∇_x b·d_i` terms cancel and
`ψ(z̃_i)·(e_i - (ṽ_i' - F_i)) = ψ(z̃_i)·(F_i - E(x_i))`; `F_i(Z̃) = F_i(Z)` since the forces
depend on positions only, and the mean terms `N ∫ A` of the two `fluctDerivLong` cancel. -/
theorem fluct_taylor_identity {ω T Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {N : ℕ} {Kε : Pos → Pos} (Φ : ℝ → Config N → Config N) (hΦ : IsParticleFlow Kε Φ)
    (Z₀ : Config N) (Zt : ℝ → Config N) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1))
    (hx : ∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1) (hZt : DifferentiableAt ℝ Zt t)
    (hψ : ∀ i, DifferentiableAt ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (t, Zt t i)) :
    HasDerivAt (fun s => T1fluct b s (Φ s Z₀) (Zt s))
      (fluctDerivLong ω f b Kε t (Φ t Z₀) - fluctDerivLong ω f b Kε t (Zt t) +
        quadFluct b t (Zt t) (fun i => (Zt t i).2 - (Φ t Z₀ i).2)
          (fun i => deriv (fun s => (Zt s i).2) t - selfField ω f t (Zt t i).1)) t := by
  classical
  set Z := Φ t Z₀ with hZ
  have hzi : ∀ i, HasDerivAt (fun s => Φ s Z₀ i) ((Z i).2, particleForce Kε Z i) t := fun i => by
    have := hasDerivAt_pi.1 (hΦ.deriv Z₀ t) i
    simpa [particleField] using this
  have hxeq : ∀ i, (Zt t i).1 = (Z i).1 := fun i => hx.self_of_nhds i
  have hzt : ∀ i, HasDerivAt (fun s => Zt s i) ((Z i).2, deriv (fun s => (Zt s i).2) t) t := by
    intro i
    have h1 : HasDerivAt (fun s => Zt s i) (deriv Zt t i) t := hasDerivAt_pi.1 hZt.hasDerivAt i
    have h3 : HasDerivAt (fun s => (Zt s i).1) (Z i).2 t :=
      (hasDerivAt_phase_fst_snd (hzi i)).1.congr_of_eventuallyEq (hx.mono fun s hs => hs i)
    have h4 : (deriv Zt t i).1 = (Z i).2 := (hasDerivAt_phase_fst_snd h1).1.unique h3
    have h6 : deriv (fun s => (Zt s i).2) t = (deriv Zt t i).2 := (hasDerivAt_phase_fst_snd h1).2.deriv
    rw [h6, ← h4]
    exact h1
  have hF : ∀ i, particleForce Kε (Zt t) i = particleForce Kε Z i := by
    intro i
    unfold particleForce
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxeq i, hxeq j]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasDerivAt
      (fun s => b s (Φ s Z₀ i) - b s (Zt s i) +
        inner ℝ (vGrad b s (Zt s i)) ((Zt s i).2 - (Φ s Z₀ i).2))
      ((-adjointSource ω f b t (Z i).1 + inner ℝ (xGrad b t (Z i)) ((Z i).2 - (Z i).2) +
          inner ℝ (vGrad b t (Z i)) (particleForce Kε Z i - selfField ω f t (Z i).1)) -
        (-adjointSource ω f b t (Zt t i).1 +
          inner ℝ (xGrad b t (Zt t i)) ((Z i).2 - (Zt t i).2) +
          inner ℝ (vGrad b t (Zt t i))
            (deriv (fun s => (Zt s i).2) t - selfField ω f t (Zt t i).1)) +
        (inner ℝ (vGrad b t (Zt t i))
            (deriv (fun s => (Zt s i).2) t - particleForce Kε Z i) +
          inner ℝ (-xGrad b t (Zt t i) +
            fderiv ℝ (fun x : Pos => vGrad b t (x, (Zt t i).2)) (Zt t i).1
              ((Z i).2 - (Zt t i).2) +
            fderiv ℝ (fun v : Pos => vGrad b t ((Zt t i).1, v)) (Zt t i).2
              (deriv (fun s => (Zt s i).2) t - selfField ω f t (Zt t i).1))
            ((Zt t i).2 - (Z i).2))) t := by
    intro i _
    have h1 := hasDerivAt_adjoint_path hb ht (hzi i)
    have h2 := hasDerivAt_adjoint_path hb ht (hzt i)
    have h3 := hasDerivAt_vGrad_path hω hT hD hf h0 hb hbC ht (hzt i) (hψ i)
    have hd : HasDerivAt (fun s => (Zt s i).2 - (Φ s Z₀ i).2)
        (deriv (fun s => (Zt s i).2) t - particleForce Kε Z i) t :=
      (hasDerivAt_phase_fst_snd (hzt i)).2.sub (hasDerivAt_phase_fst_snd (hzi i)).2
    exact (h1.sub h2).add (h3.inner ℝ hd)
  have hsum := HasDerivAt.sum hterm
  unfold T1fluct
  convert hsum using 1
  · funext s
    simp only [Finset.sum_apply]
  · unfold fluctDerivLong quadFluct
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF i, hxeq i]
    simp only [sub_self, inner_zero_right, add_zero, map_sub, inner_add_left, inner_neg_left,
      inner_sub_left, inner_sub_right, hxeq i]
    ring

end CoulombCutoff
