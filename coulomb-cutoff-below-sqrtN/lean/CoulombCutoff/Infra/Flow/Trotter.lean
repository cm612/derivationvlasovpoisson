module

public import CoulombCutoff.Infra.Flow.Shears
public import CoulombCutoff.Infra.Flow.Variation
public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.TimeDependent

/-!
# Lie--Trotter splitting for Hamiltonian-type fields

Infrastructure I2, node A.I2.2 (PLAN §3; time-dependent version, needed by A.I4.3). Approximates
the two-parameter flow of `(x, v) ↦ (v, G(t, x))` by compositions of the volume-preserving
shears of A.I2.1: one step from `t` to `t + h` is "stream for time `h`, then kick for time `h`
with the field frozen at time `t`". The splitting error is `o(h)` per step uniformly on compacts
(`G` continuous in `t`, Lipschitz in `x`), hence `o(1)` for `n` steps.
Also the inverse iterates (steps in reverse order with `-h`), converging to the backward flow, so
that Liouville (A.I2.3) can pass to the limit for the map and its inverse.

Main declarations: `trotterStep`, `trotterStepInv`, `trotterIter`, `trotterIterInv`,
`trotterIterInv_trotterIter`, `trotterIter_trotterIterInv`, `trotter_tendstoUniformlyOn`,
`trotterInv_tendstoUniformlyOn`.
-/

@[expose] public section

namespace CoulombCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hamiltonian-type field `(x, v) ↦ (v, G(t, x))` on `E × E` (A.I2.2; `E = Pos` gives
`vlasovField`, see `vlasovField_eq_hamField`). -/
def hamField (G : ℝ → E → E) (t : ℝ) (z : E × E) : E × E := (z.2, G t z.1)

omit [NormedSpace ℝ E] in
/-- If `G t` is `K`-Lipschitz then `hamField G t` is `max 1 K`-Lipschitz for the max norm
of `E × E`. -/
theorem lipschitzWith_hamField {K : NNReal} {G : ℝ → E → E}
    (hG : ∀ t, LipschitzWith K (G t)) (t : ℝ) : LipschitzWith (max 1 K) (hamField G t) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h1 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist (G t z.1) (G t z'.1) ≤ K * dist z z' :=
    ((hG t).dist_le_mul _ _).trans (by gcongr; rw [Prod.dist_eq]; exact le_max_left _ _)
  have hm : (1 : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_left _ _
  have hK : (K : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [hamField, hamField, Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only
    nlinarith [dist_nonneg (x := z) (y := z')]
  · simp only
    nlinarith [dist_nonneg (x := z) (y := z')]

omit [NormedSpace ℝ E] in
/-- Joint continuity of `hamField G` from joint continuity of `G`. -/
theorem continuous_hamField {G : ℝ → E → E} (hcont : Continuous (fun p : ℝ × E => G p.1 p.2)) :
    Continuous (Function.uncurry (hamField G)) := by
  show Continuous (fun p : ℝ × (E × E) => (p.2.2, G p.1 p.2.1))
  exact (continuous_snd.comp continuous_snd).prodMk
    (hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

/-- The Vlasov field of `TimeDependent.lean` is `hamField` for `E = Pos`. -/
theorem vlasovField_eq_hamField (G : ℝ → Pos → Pos) : vlasovField G = hamField G := rfl

/-- One splitting step from time `t` with step `h`: stream, then kick (field frozen at `t`). -/
def trotterStep (G : ℝ → E → E) (t h : ℝ) : (E × E) → (E × E) := vShear h (G t) ∘ xShear h

/-- The inverse of `trotterStep`: undo the kick, then undo the streaming. -/
def trotterStepInv (G : ℝ → E → E) (t h : ℝ) : (E × E) → (E × E) :=
  xShear (-h) ∘ vShear (-h) (G t)

/-- `n` splitting steps of size `h` starting at time `t₀` (A.I2.2). -/
def trotterIter (G : ℝ → E → E) (t₀ h : ℝ) : ℕ → (E × E) → (E × E)
  | 0 => id
  | k + 1 => trotterStep G (t₀ + k * h) h ∘ trotterIter G t₀ h k

/-- The inverse of `trotterIter G t₀ h n` (steps in reverse order). -/
def trotterIterInv (G : ℝ → E → E) (t₀ h : ℝ) : ℕ → (E × E) → (E × E)
  | 0 => id
  | k + 1 => trotterIterInv G t₀ h k ∘ trotterStepInv G (t₀ + k * h) h

/-- A.I2.2: `trotterIterInv` is a left inverse of `trotterIter`. -/
theorem trotterIterInv_trotterIter (G : ℝ → E → E) (t₀ h : ℝ) (n : ℕ) (z : (E × E)) :
    trotterIterInv G t₀ h n (trotterIter G t₀ h n z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    have : trotterStepInv G (t₀ + k * h) h (trotterStep G (t₀ + k * h) h (trotterIter G t₀ h k z))
        = trotterIter G t₀ h k z := by
      simp [trotterStep, trotterStepInv, xShear, vShear]
    simp only [trotterIter, trotterIterInv, Function.comp_apply]
    rw [this]
    exact ih z

/-- A.I2.2: `trotterIterInv` is a right inverse of `trotterIter`. -/
theorem trotterIter_trotterIterInv (G : ℝ → E → E) (t₀ h : ℝ) (n : ℕ) (z : (E × E)) :
    trotterIter G t₀ h n (trotterIterInv G t₀ h n z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    have : trotterStep G (t₀ + k * h) h (trotterStepInv G (t₀ + k * h) h z) = z := by
      have hx : z.1 + (-(h • z.2) + h • h • G (t₀ + ↑k * h) z.1) +
          (h • z.2 + -(h • h • G (t₀ + ↑k * h) z.1)) = z.1 := by abel
      simp [trotterStep, trotterStepInv, xShear, vShear, hx]
    simp only [trotterIter, trotterIterInv, Function.comp_apply]
    rw [ih]
    exact this

section Aux

open Set

/-- Euler-step local error: if `w' = f` and `f` varies by at most `ε` on `[s, s+h]`, then
`‖w(s+h) - w(s) - h f(s)‖ ≤ ε |h|`. -/
theorem euler_local_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w f : ℝ → E} {s h ε : ℝ}
    (hw : ∀ r ∈ uIcc s (s + h), HasDerivAt w (f r) r)
    (hf : ∀ r ∈ uIcc s (s + h), ‖f r - f s‖ ≤ ε) :
    ‖w (s + h) - w s - h • f s‖ ≤ ε * |h| := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => w r - (r - s) • f s) (f' := fun r => f r - f s) (C := ε)
    (s := uIcc s (s + h)) (x := s) (y := s + h)
    (fun r hr => by
      have := (hw r hr).sub (((hasDerivAt_id r).sub_const s).smul_const (f s))
      convert this.hasDerivWithinAt using 1
      · rfl
      · simp)
    hf (convex_uIcc _ _) (left_mem_uIcc) (right_mem_uIcc)
  calc ‖w (s + h) - w s - h • f s‖ = ‖w (s + h) - h • f s - w s‖ := by rw [sub_right_comm]
    _ ≤ ε * |h| := by simpa using key

/-- Discrete Gronwall (Lady Windermere's fan): `e₀ = 0`, `e_{k+1} ≤ Λ e_k + c` give
`e_k ≤ c k Λ^k`. -/
theorem discrete_gronwall {e : ℕ → ℝ} {Λ c : ℝ} (hΛ : 1 ≤ Λ) (hc : 0 ≤ c) (N : ℕ)
    (h0 : e 0 = 0) (hs : ∀ k < N, e (k + 1) ≤ Λ * e k + c) :
    ∀ k ≤ N, e k ≤ c * k * Λ ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have h1 := hs k (by omega)
    have hΛ0 : 0 ≤ Λ := by linarith
    have hp : 1 ≤ Λ ^ k := one_le_pow₀ hΛ
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    calc e (k+1) ≤ Λ * e k + c := h1
      _ ≤ Λ * (c * k * Λ ^ k) + c := by gcongr
      _ ≤ c * (k + 1) * Λ ^ (k + 1) := by
        have h2 : 1 ≤ Λ ^ k * Λ := one_le_mul_of_one_le_of_one_le hp hΛ
        rw [pow_succ]
        nlinarith [mul_nonneg hc (sub_nonneg.2 h2)]


/-- Coordinate form of `trotterStep`. -/
theorem trotterStep_apply (G : ℝ → E → E) (t h : ℝ) (z : (E × E)) :
    trotterStep G t h z = (z.1 + h • z.2, z.2 + h • G t (z.1 + h • z.2)) := rfl

/-- Coordinate form of `trotterStepInv`. -/
theorem trotterStepInv_apply (G : ℝ → E → E) (t h : ℝ) (z : (E × E)) :
    trotterStepInv G t h z =
      (z.1 + (-h) • (z.2 + (-h) • G t z.1), z.2 + (-h) • G t z.1) := rfl

/-- Stability of one step. -/
theorem trotterStep_dist_le {K : ℝ} (hK : 0 ≤ K) {G : ℝ → E → E}
    (hG : ∀ t x y, ‖G t x - G t y‖ ≤ K * ‖x - y‖) (t h : ℝ) (a b : (E × E)) :
    ‖trotterStep G t h a - trotterStep G t h b‖ ≤ (1 + |h|) * (1 + K * |h|) * ‖a - b‖ := by
  set M := ‖a - b‖ with hM
  have h1 : ‖a.1 - b.1‖ ≤ M := by simpa [hM] using norm_fst_le (a - b)
  have h2 : ‖a.2 - b.2‖ ≤ M := by simpa [hM] using norm_snd_le (a - b)
  have hh := abs_nonneg h
  have hM0 : 0 ≤ M := norm_nonneg _
  set p := a.1 + h • a.2 with hp
  set q := b.1 + h • b.2 with hq
  have hpq : ‖p - q‖ ≤ (1 + |h|) * M := by
    have : p - q = (a.1 - b.1) + h • (a.2 - b.2) := by simp only [hp, hq, smul_sub]; abel
    rw [this]
    calc _ ≤ ‖a.1 - b.1‖ + ‖h • (a.2 - b.2)‖ := norm_add_le _ _
      _ ≤ M + |h| * M := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr
      _ = _ := by ring
  have hGp := hG t p q
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [trotterStep_apply, Prod.fst_sub]
    calc _ ≤ _ := hpq
      _ ≤ _ := by nlinarith [mul_nonneg hK hh, mul_nonneg (mul_nonneg hK hh) hM0, mul_nonneg hh hM0]
  · simp only [trotterStep_apply, Prod.snd_sub]
    have : a.2 + h • G t p - (b.2 + h • G t q) = (a.2 - b.2) + h • (G t p - G t q) := by
      simp only [smul_sub]; abel
    rw [this]
    calc _ ≤ ‖a.2 - b.2‖ + ‖h • (G t p - G t q)‖ := norm_add_le _ _
      _ ≤ M + |h| * (K * ((1 + |h|) * M)) := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hGp.trans (by gcongr)
      _ ≤ _ := by nlinarith [mul_nonneg hK hh, mul_nonneg (mul_nonneg hK hh) hM0, mul_nonneg hh hM0, mul_nonneg (mul_nonneg hK (mul_nonneg hh hh)) hM0]

/-- Stability of one inverse step. -/
theorem trotterStepInv_dist_le {K : ℝ} (hK : 0 ≤ K) {G : ℝ → E → E}
    (hG : ∀ t x y, ‖G t x - G t y‖ ≤ K * ‖x - y‖) (t h : ℝ) (a b : (E × E)) :
    ‖trotterStepInv G t h a - trotterStepInv G t h b‖ ≤ (1 + |h|) * (1 + K * |h|) * ‖a - b‖ := by
  set M := ‖a - b‖ with hM
  have h1 : ‖a.1 - b.1‖ ≤ M := by simpa [hM] using norm_fst_le (a - b)
  have h2 : ‖a.2 - b.2‖ ≤ M := by simpa [hM] using norm_snd_le (a - b)
  have hh := abs_nonneg h
  have hM0 : 0 ≤ M := norm_nonneg _
  set p := a.2 + (-h) • G t a.1 with hp
  set q := b.2 + (-h) • G t b.1 with hq
  have hpq : ‖p - q‖ ≤ (1 + K * |h|) * M := by
    have : p - q = (a.2 - b.2) + (-h) • (G t a.1 - G t b.1) := by simp only [hp, hq, smul_sub]; abel
    rw [this]
    calc _ ≤ ‖a.2 - b.2‖ + ‖(-h) • (G t a.1 - G t b.1)‖ := norm_add_le _ _
      _ ≤ M + |h| * (K * M) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        gcongr
        exact (hG t _ _).trans (by gcongr)
      _ = _ := by ring
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [trotterStepInv_apply, Prod.fst_sub]
    have : a.1 + (-h) • (a.2 + (-h) • G t a.1) - (b.1 + (-h) • (b.2 + (-h) • G t b.1))
        = (a.1 - b.1) + (-h) • (p - q) := by simp only [hp, hq, smul_sub]; abel
    rw [this]
    calc _ ≤ ‖a.1 - b.1‖ + ‖(-h) • (p - q)‖ := norm_add_le _ _
      _ ≤ M + |h| * ((1 + K * |h|) * M) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK hh, mul_nonneg (mul_nonneg hK hh) hM0, mul_nonneg hh hM0, mul_nonneg (mul_nonneg hK (mul_nonneg hh hh)) hM0]
  · simp only [trotterStepInv_apply, Prod.snd_sub]
    calc _ ≤ _ := hpq
      _ ≤ _ := by nlinarith [mul_nonneg hK hh, mul_nonneg (mul_nonneg hK hh) hM0, mul_nonneg hh hM0]

/-- Stability of the iterates. -/
theorem trotterIter_dist_le {K : ℝ} (hK : 0 ≤ K) {G : ℝ → E → E}
    (hG : ∀ t x y, ‖G t x - G t y‖ ≤ K * ‖x - y‖) (t₀ h : ℝ) (n : ℕ) (a b : (E × E)) :
    ‖trotterIter G t₀ h n a - trotterIter G t₀ h n b‖ ≤
      ((1 + |h|) * (1 + K * |h|)) ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp [trotterIter]
  | succ k ih =>
    simp only [trotterIter, Function.comp_apply]
    calc _ ≤ _ := trotterStep_dist_le hK hG _ _ _ _
      _ ≤ (1 + |h|) * (1 + K * |h|) * (((1 + |h|) * (1 + K * |h|)) ^ k * ‖a - b‖) := by gcongr
      _ = _ := by ring

/-- Stability of the inverse iterates. -/
theorem trotterIterInv_dist_le {K : ℝ} (hK : 0 ≤ K) {G : ℝ → E → E}
    (hG : ∀ t x y, ‖G t x - G t y‖ ≤ K * ‖x - y‖) (t₀ h : ℝ) (n : ℕ) (a b : (E × E)) :
    ‖trotterIterInv G t₀ h n a - trotterIterInv G t₀ h n b‖ ≤
      ((1 + |h|) * (1 + K * |h|)) ^ n * ‖a - b‖ := by
  induction n generalizing a b with
  | zero => simp [trotterIterInv]
  | succ k ih =>
    simp only [trotterIterInv, Function.comp_apply]
    calc _ ≤ _ := ih _ _
      _ ≤ ((1 + |h|) * (1 + K * |h|)) ^ k * ((1 + |h|) * (1 + K * |h|) * ‖a - b‖) := by
        gcongr; exact trotterStepInv_dist_le hK hG _ _ _ _
      _ = _ := by ring


end Aux

section Main

open Set

variable [FiniteDimensional ℝ E]

/-- A.I2.2 (I2, Lie--Trotter): `n+1` steps of size `T/(n+1)` converge, uniformly on bounded sets,
to the flow from `t₀` to `t₀ + T`. -/
theorem trotter_tendstoUniformlyOn {K : NNReal} {G : ℝ → E → E}
    (hcont : Continuous (fun p : ℝ × E => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → (E × E) → (E × E)} (hφ : IsTimeDepFlow (hamField G) φ) (t₀ T R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : (E × E)) => trotterIter G t₀ (T / (n + 1)) (n + 1) z)
      (φ (t₀ + T) t₀) Filter.atTop (Metric.closedBall 0 R) := by
  classical
  have hFL : ∀ t, LipschitzWith (max 1 K) (hamField G t) := lipschitzWith_hamField hG
  have hFc : Continuous (Function.uncurry (hamField G)) := by
    show Continuous (fun p : ℝ × (E × E) => (p.2.2, G p.1 p.2.1))
    exact (continuous_snd.comp continuous_snd).prodMk
      (hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hcomp := timedepFlow_comp hFc hFL hφ
  have hlip := timedepFlow_lipschitz_in_initial hFL hφ
  have hKr : (0 : ℝ) ≤ K := K.coe_nonneg
  have hGd : ∀ t x y, ‖G t x - G t y‖ ≤ (K : ℝ) * ‖x - y‖ := fun t x y => by
    have := (hG t).dist_le_mul x y
    simpa [dist_eq_norm] using this
  set J : Set ℝ := uIcc t₀ (t₀ + T) with hJ
  set Lr : ℝ := ((max 1 K : NNReal) : ℝ) with hLr
  have hcw0 : Continuous (fun r => φ r t₀ 0) :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv t₀ 0 r).continuousAt
  obtain ⟨B₀, hB₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (f := fun r => φ r t₀ 0) (s := J) hcw0.continuousOn
  set B : ℝ := |B₀| + Real.exp (Lr * |T|) * |R| with hB
  have hB0 : 0 ≤ B := by positivity
  have hbound : ∀ z : (E × E), ‖z‖ ≤ R → ∀ r ∈ J, ‖φ r t₀ z‖ ≤ B := by
    intro z hz r hr
    have h1 := hlip r t₀ z 0
    have h2 : |r - t₀| ≤ |T| := by
      have := abs_sub_left_of_mem_uIcc hr
      simpa using this
    have h3 : Real.exp (Lr * |r - t₀|) ≤ Real.exp (Lr * |T|) := by
      gcongr
    have h4 : ‖φ r t₀ z‖ ≤ ‖φ r t₀ 0‖ + ‖φ r t₀ z - φ r t₀ 0‖ := by
      have := norm_add_le (φ r t₀ 0) (φ r t₀ z - φ r t₀ 0)
      simpa using this
    have h5 : ‖z - 0‖ ≤ |R| := by simpa using hz.trans (le_abs_self R)
    calc ‖φ r t₀ z‖ ≤ ‖φ r t₀ 0‖ + ‖φ r t₀ z - φ r t₀ 0‖ := h4
      _ ≤ |B₀| + Real.exp (Lr * |T|) * |R| := by
        refine add_le_add ((hB₀ r hr).trans (le_abs_self _)) (h1.trans ?_)
        calc _ ≤ Real.exp (Lr * |T|) * ‖z - 0‖ := by gcongr
          _ ≤ _ := by gcongr
  set S : Set (ℝ × (E × E)) := J ×ˢ Metric.closedBall 0 B with hS
  have hSc : IsCompact S := isCompact_uIcc.prod (isCompact_closedBall 0 B)
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn
    (f := Function.uncurry (hamField G)) hFc.continuousOn
  set M₁ : ℝ := max M 0 with hM₁
  have hUC := Metric.uniformContinuousOn_iff.1
    (hSc.uniformContinuousOn_of_continuous hFc.continuousOn)
  -- local error
  have hloc : ∀ ε > 0, ∃ δ > 0, ∀ z : (E × E), ‖z‖ ≤ R → ∀ s ∈ J, ∀ h : ℝ, s + h ∈ J →
      |h| * (1 + M₁) < δ →
      ‖φ (s + h) t₀ z - trotterStep G s h (φ s t₀ z)‖ ≤ |h| * (ε + K * B * |h|) := by
    intro ε hε
    obtain ⟨δ, hδ, hUCδ⟩ := hUC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro z hz s hs h hsh hδh
    set w : ℝ → (E × E) := fun r => φ r t₀ z with hw
    have hwd : ∀ r, HasDerivAt w (hamField G r (w r)) r := fun r => hφ.deriv t₀ z r
    have hsub : uIcc s (s + h) ⊆ J := uIcc_subset_uIcc hs hsh
    have hwB : ∀ r ∈ J, ‖w r‖ ≤ B := fun r hr => hbound z hz r hr
    have hFM : ∀ r ∈ J, ‖hamField G r (w r)‖ ≤ M₁ := fun r hr =>
      (hM (r, w r) ⟨hr, by simpa using hwB r hr⟩).trans (le_max_left _ _)
    have hwr : ∀ r ∈ uIcc s (s + h), ‖w r - w s‖ ≤ M₁ * |h| := by
      intro r hr
      have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := w) (f' := fun r => hamField G r (w r)) (C := M₁) (s := uIcc s (s + h))
        (x := s) (y := r) (fun r _ => (hwd r).hasDerivWithinAt)
        (fun r hr => hFM r (hsub hr)) (convex_uIcc _ _) left_mem_uIcc hr
      have hr' : ‖r - s‖ ≤ |h| := by
        have := abs_sub_left_of_mem_uIcc hr
        simpa using this
      calc _ ≤ M₁ * ‖r - s‖ := key
        _ ≤ M₁ * |h| := by gcongr
    have hf : ∀ r ∈ uIcc s (s + h),
        ‖hamField G r (w r) - hamField G s (w s)‖ ≤ ε := by
      intro r hr
      have hr' : |r - s| ≤ |h| := by
        have := abs_sub_left_of_mem_uIcc hr
        simpa using this
      have hd : dist (r, w r) (s, w s) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hM0 : 0 ≤ M₁ := le_max_right _ _
        constructor
        · rw [Real.dist_eq]
          nlinarith [abs_nonneg h, mul_nonneg (abs_nonneg h) hM0]
        · rw [dist_eq_norm]
          nlinarith [abs_nonneg h, mul_nonneg (abs_nonneg h) hM0, hwr r hr]
      have := hUCδ (r, w r) ⟨hsub hr, by simpa using hwB r (hsub hr)⟩
        (s, w s) ⟨hs, by simpa using hwB s hs⟩ hd
      rw [dist_eq_norm] at this
      exact this.le
    have h1 := euler_local_error (fun r hr => hwd r) hf
    have h2 : w s + h • hamField G s (w s) - trotterStep G s h (w s)
        = (0, h • (G s (w s).1 - G s ((w s).1 + h • (w s).2))) := by
      ext <;> simp [hamField, trotterStep_apply, smul_sub]
    have h3 : ‖w s + h • hamField G s (w s) - trotterStep G s h (w s)‖
        ≤ |h| * (K * B * |h|) := by
      rw [h2, Prod.norm_def]
      simp only [norm_zero]
      refine max_le (by positivity) ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h6 : ‖(w s).1 - ((w s).1 + h • (w s).2)‖ ≤ |h| * B := by
        have : (w s).1 - ((w s).1 + h • (w s).2) = -(h • (w s).2) := by abel
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs]
        gcongr
        exact (norm_snd_le _).trans (hwB s hs)
      have h7 := (hGd s (w s).1 ((w s).1 + h • (w s).2)).trans
        (mul_le_mul_of_nonneg_left h6 hKr)
      calc |h| * ‖G s (w s).1 - G s ((w s).1 + h • (w s).2)‖ ≤ |h| * (K * (|h| * B)) := by
            gcongr
        _ = _ := by ring
    have h4 : w (s + h) - trotterStep G s h (w s)
        = (w (s + h) - w s - h • hamField G s (w s))
          + (w s + h • hamField G s (w s) - trotterStep G s h (w s)) := by abel
    show ‖w (s + h) - trotterStep G s h (w s)‖ ≤ _
    rw [h4]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ ε * |h| + |h| * (K * B * |h|) := add_le_add h1 h3
      _ = _ := by ring
  have hmem : ∀ (N k : ℕ), 0 < N → k ≤ N → t₀ + (k:ℝ) * (T / N) ∈ J := by
    intro N k hN hk
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have hθ0 : 0 ≤ (k:ℝ)/N := by positivity
    have hθ1 : (k:ℝ)/N ≤ 1 := by rw [div_le_one hNr]; exact_mod_cast hk
    have : t₀ + (k:ℝ) * (T / N) = t₀ + ((k:ℝ)/N) * T := by ring
    rw [this, hJ, mem_uIcc]
    rcases le_total 0 T with hT | hT
    · left; constructor <;> nlinarith [mul_nonneg hθ0 hT, mul_le_mul_of_nonneg_right hθ1 hT]
    · right; constructor <;> nlinarith [mul_nonneg hθ0 (neg_nonneg.2 hT),
        mul_le_mul_of_nonneg_right hθ1 (neg_nonneg.2 hT)]
  have hM0 : 0 ≤ M₁ := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  set Q := Real.exp ((1 + (K:ℝ)) * |T|) with hQ
  have hQpos : 0 < Q := Real.exp_pos _
  set ε := η / (2 * (|T| + 1) * Q) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hlocδ⟩ := hloc ε hε0
  set θ := min (δ / (1 + M₁)) (η / (2 * (|T| * K * B + 1) * Q)) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hlim : Filter.Tendsto (fun n : ℕ => T / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev := (Metric.tendsto_nhds.1 hlim) θ hθ0
  filter_upwards [hev] with n hn z hz
  have hz' : ‖z‖ ≤ R := by simpa using hz
  have hnpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hNr : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
  set h : ℝ := T / ((n:ℝ) + 1) with hh
  have hhθ : |h| < θ := by simpa [Real.dist_eq] using hn
  have hNh : ((n + 1 : ℕ) : ℝ) * |h| = |T| := by
    rw [hNr, hh, abs_div, abs_of_pos hnpos]; field_simp
  have hNh' : ((n + 1 : ℕ) : ℝ) * h = T := by
    rw [hNr, hh]; field_simp
  have hmemk : ∀ k ≤ n + 1, t₀ + (k:ℝ) * h ∈ J := by
    intro k hk
    have := hmem (n + 1) k (by omega) hk
    rwa [hNr] at this
  have hδh : |h| * (1 + M₁) < δ := by
    have : |h| < δ / (1 + M₁) := hhθ.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  set Λ : ℝ := (1 + |h|) * (1 + K * |h|) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have := abs_nonneg h
    nlinarith [mul_nonneg hKr this, mul_nonneg this (mul_nonneg hKr this)]
  set c : ℝ := |h| * (ε + K * B * |h|) with hc
  have hc0 : 0 ≤ c := by positivity
  set e : ℕ → ℝ := fun k => ‖φ (t₀ + (k:ℝ) * h) t₀ z - trotterIter G t₀ h k z‖ with he
  have he0 : e 0 = 0 := by simp [he, trotterIter, hφ.self]
  have hstep : ∀ k < n + 1, e (k + 1) ≤ Λ * e k + c := by
    intro k hk
    have hs := hmemk k hk.le
    have hs' := hmemk (k + 1) hk
    have hseq : t₀ + ((k + 1 : ℕ) : ℝ) * h = (t₀ + (k:ℝ) * h) + h := by push_cast; ring
    rw [hseq] at hs'
    have hl := hlocδ z hz' (t₀ + (k:ℝ) * h) hs h hs' hδh
    show ‖φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) t₀ z - trotterIter G t₀ h (k + 1) z‖ ≤ _
    rw [hseq]
    simp only [trotterIter, Function.comp_apply]
    calc _ ≤ ‖φ (t₀ + (k:ℝ) * h + h) t₀ z - trotterStep G (t₀ + (k:ℝ) * h) h (φ (t₀ + (k:ℝ) * h) t₀ z)‖
          + ‖trotterStep G (t₀ + (k:ℝ) * h) h (φ (t₀ + (k:ℝ) * h) t₀ z)
            - trotterStep G (t₀ + (k:ℝ) * h) h (trotterIter G t₀ h k z)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ c + Λ * e k := add_le_add hl (trotterStep_dist_le hKr hGd _ _ _ _)
      _ = _ := by ring
  have hgr := discrete_gronwall hΛ1 hc0 (n + 1) he0 hstep (n + 1) le_rfl
  have hend : e (n + 1) = dist (φ (t₀ + T) t₀ z) (trotterIter G t₀ h (n + 1) z) := by
    simp only [he, hNh', dist_eq_norm]
  change dist _ (trotterIter G t₀ h (n + 1) z) < η
  rw [← hend]
  refine lt_of_le_of_lt hgr ?_
  have hΛQ : Λ ^ (n + 1) ≤ Q := by
    have h1 : Λ ≤ Real.exp ((1 + (K:ℝ)) * |h|) := by
      have a1 := Real.add_one_le_exp |h|
      have a2 := Real.add_one_le_exp (K * |h|)
      have : Real.exp ((1 + (K:ℝ)) * |h|) = Real.exp |h| * Real.exp (K * |h|) := by
        rw [← Real.exp_add]; ring_nf
      rw [this, hΛ]
      have := abs_nonneg h
      gcongr <;> linarith
    calc Λ ^ (n + 1) ≤ Real.exp ((1 + (K:ℝ)) * |h|) ^ (n + 1) := by gcongr
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * ((1 + (K:ℝ)) * |h|)) := (Real.exp_natCast_mul _ _).symm
      _ = Q := by rw [hQ]; congr 1; rw [← hNh]; ring
  have hA1 : |T| * ε * Q ≤ η / 2 := by
    have : (|T| + 1) * ε * Q * 2 = η := by
      rw [hε]; field_simp
    nlinarith [mul_nonneg hε0.le hQpos.le]
  have hA2 : |T| * K * B * |h| * Q < η / 2 := by
    have h1 : |h| < η / (2 * (|T| * K * B + 1) * Q) := hhθ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have hP : 0 ≤ |T| * K * B := by positivity
    nlinarith [mul_nonneg (abs_nonneg h) hQpos.le, mul_nonneg hP (mul_nonneg (abs_nonneg h) hQpos.le)]
  calc c * ((n + 1 : ℕ) : ℝ) * Λ ^ (n + 1) ≤ c * ((n + 1 : ℕ) : ℝ) * Q := by gcongr
    _ = |T| * ε * Q + |T| * K * B * |h| * Q := by
      rw [hc, show |h| * (ε + K * B * |h|) * ((n + 1 : ℕ) : ℝ) * Q
        = (((n + 1 : ℕ) : ℝ) * |h|) * (ε + K * B * |h|) * Q by ring, hNh]
      ring
    _ < η := by linarith


/-- Growth factor of the stability constant. -/
theorem trotter_stab_pow_le {K : ℝ} (hK : 0 ≤ K) (T : ℝ) (n : ℕ) :
    ((1 + |T / ((n:ℝ) + 1)|) * (1 + K * |T / ((n:ℝ) + 1)|)) ^ (n + 1)
      ≤ Real.exp ((1 + K) * |T|) := by
  have hnpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hNr : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
  set h : ℝ := T / ((n:ℝ) + 1) with hh
  have hNh : ((n + 1 : ℕ) : ℝ) * |h| = |T| := by
    rw [hNr, hh, abs_div, abs_of_pos hnpos]; field_simp
  have h1 : (1 + |h|) * (1 + K * |h|) ≤ Real.exp ((1 + K) * |h|) := by
    have a1 := Real.add_one_le_exp |h|
    have a2 := Real.add_one_le_exp (K * |h|)
    have : Real.exp ((1 + K) * |h|) = Real.exp |h| * Real.exp (K * |h|) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have := abs_nonneg h
    gcongr <;> linarith
  calc _ ≤ Real.exp ((1 + K) * |h|) ^ (n + 1) := by gcongr
    _ = Real.exp (((n + 1 : ℕ) : ℝ) * ((1 + K) * |h|)) := (Real.exp_natCast_mul _ _).symm
    _ = _ := by congr 1; rw [← hNh]; ring

/-- A.I2.2: the inverse iterates converge, uniformly on bounded sets, to the backward flow
`φ_{t₀, t₀+T}` (so that A.I2.3 applies to the maps and their inverses). -/
theorem trotterInv_tendstoUniformlyOn {K : NNReal} {G : ℝ → E → E}
    (hcont : Continuous (fun p : ℝ × E => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → (E × E) → (E × E)} (hφ : IsTimeDepFlow (hamField G) φ) (t₀ T R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : (E × E)) => trotterIterInv G t₀ (T / (n + 1)) (n + 1) z)
      (φ t₀ (t₀ + T)) Filter.atTop (Metric.closedBall 0 R) := by
  classical
  have hFL : ∀ t, LipschitzWith (max 1 K) (hamField G t) := lipschitzWith_hamField hG
  have hFc : Continuous (Function.uncurry (hamField G)) := by
    show Continuous (fun p : ℝ × (E × E) => (p.2.2, G p.1 p.2.1))
    exact (continuous_snd.comp continuous_snd).prodMk
      (hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hcomp := timedepFlow_comp hFc hFL hφ
  have hlip := timedepFlow_lipschitz_in_initial hFL hφ
  have hKr : (0 : ℝ) ≤ K := K.coe_nonneg
  have hGd : ∀ t x y, ‖G t x - G t y‖ ≤ (K : ℝ) * ‖x - y‖ := fun t x y => by
    have := (hG t).dist_le_mul x y
    simpa [dist_eq_norm] using this
  set Lr : ℝ := ((max 1 K : NNReal) : ℝ) with hLr
  set R₂ : ℝ := ‖φ t₀ (t₀ + T) 0‖ + Real.exp (Lr * |T|) * |R| with hR₂
  have hw : ∀ z : (E × E), ‖z‖ ≤ R → ‖φ t₀ (t₀ + T) z‖ ≤ R₂ := by
    intro z hz
    have h1 := hlip t₀ (t₀ + T) z 0
    have h3 : Real.exp (Lr * |t₀ - (t₀ + T)|) ≤ Real.exp (Lr * |T|) := by
      have : |t₀ - (t₀ + T)| = |T| := by rw [show t₀ - (t₀ + T) = -T by ring, abs_neg]
      rw [this]
    have h5 : ‖z - 0‖ ≤ |R| := by simpa using hz.trans (le_abs_self R)
    have h4 := norm_add_le (φ t₀ (t₀ + T) 0) (φ t₀ (t₀ + T) z - φ t₀ (t₀ + T) 0)
    simp only [add_sub_cancel] at h4
    refine h4.trans (add_le_add le_rfl (h1.trans ?_))
    calc _ ≤ Real.exp (Lr * |T|) * ‖z - 0‖ := by gcongr
      _ ≤ _ := by gcongr
  have hfwd := trotter_tendstoUniformlyOn hcont hG hφ t₀ T R₂
  rw [Metric.tendstoUniformlyOn_iff] at hfwd
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  set Q := Real.exp ((1 + (K:ℝ)) * |T|) with hQ
  have hQpos : 0 < Q := Real.exp_pos _
  filter_upwards [hfwd (η / Q) (by positivity)] with n hn z hz
  have hz' : ‖z‖ ≤ R := by simpa using hz
  set h : ℝ := T / ((n:ℝ) + 1) with hh
  set w := φ t₀ (t₀ + T) z with hwdef
  have hΦw : φ (t₀ + T) t₀ w = z := by
    have := hcomp (t₀ + T) t₀ (t₀ + T) z
    rw [hφ.self] at this
    exact this.symm
  have hwb : w ∈ Metric.closedBall (0 : (E × E)) R₂ := by
    simpa using hw z hz'
  have h1 := hn w hwb
  have h2 := trotterIterInv_dist_le hKr hGd t₀ h (n + 1) (trotterIter G t₀ h (n + 1) w) z
  rw [trotterIterInv_trotterIter] at h2
  rw [dist_eq_norm] at h1 ⊢
  have h3 : ‖w - trotterIterInv G t₀ h (n + 1) z‖ ≤ Q * ‖trotterIter G t₀ h (n + 1) w - z‖ := by
    refine h2.trans ?_
    gcongr
    exact trotter_stab_pow_le hKr T n
  have h4 : ‖trotterIter G t₀ h (n + 1) w - z‖ < η / Q := by
    rw [← hΦw, norm_sub_rev]
    simpa [hΦw] using h1
  calc _ ≤ _ := h3
    _ < Q * (η / Q) := by gcongr
    _ = η := by field_simp

end Main

end CoulombCutoff
