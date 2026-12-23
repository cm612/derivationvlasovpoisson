module

public import VPFPChaos.Setting.Limit
public import VPFPChaos.Setting.Noise
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The one-particle path: existence, uniqueness and Lipschitz dependence

The one-particle equation (`IsOneParticleSol`) is solved on `[0,T]` under the paper's integrable
Lipschitz bound (`eq:lip`): `E` is continuous, `‖E t x - E t y‖ ≤ ℓ t ‖x - y‖` with `ℓ` integrable,
and `ℓ ≥ 0`. No Gronwall lemma is used: `[0,T]` is cut into finitely many pieces on which
`∫(1 + ℓ) ≤ 1/2`, and on each piece the solution map is a contraction in the sup norm.

Main declarations: `OneEq` (integral form from a base point), `OneField` (the hypotheses on `E`),
`oneEq_difference` (difference estimate on a piece), `piece_exists` (contraction on a piece),
`exists_partition` (uniform partition), `oneEq_glue`, `oneEq_global_exists`,
`oneEq_global_unique`, `oneEq_global_lipschitz`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

/-- The data of the one-particle field: continuity, the integrable Lipschitz bound `ℓ`
(`eq:lip`, paper L282-285) and its nonnegativity. -/
structure OneField (T : ℝ) (E : ℝ → Pos → Pos) (ℓ : ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × Pos => E p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ)
  ℓint : IntervalIntegrable ℓ volume 0 T
  ℓnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ℓ t
  lip : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ ℓ t * ‖x - y‖

/-- The integral form of the one-particle equation on `[a,b]`, relative to the start `a`:
`X(t) = X(a) + ∫_a^t V`, `V(t) = V(a) + ∫_a^t E_s(X(s)) ds + c (n(t) - n(a))`, with `c = √(2σ)`
and `n` the noise path. -/
def OneEq (E : ℝ → Pos → Pos) (c : ℝ) (n : ℝ → Pos) (a b : ℝ) (γ : ℝ → Phase) : Prop :=
  ContinuousOn γ (Icc a b) ∧ ∀ t ∈ Icc a b,
    (γ t).1 = (γ a).1 + ∫ s in a..t, (γ s).2 ∧
    (γ t).2 = (γ a).2 + (∫ s in a..t, E s (γ s).1) + c • (n t - n a)

section Estimates

variable {T : ℝ} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} {c : ℝ} {n n' : ℝ → Pos}

/-- `1 + ℓ` is interval integrable on `[x,y] ⊆ [0,T]`. -/
theorem onePlus_intervalIntegrable (hF : OneField T E ℓ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyT : y ≤ T) : IntervalIntegrable (fun s => 1 + ℓ s) volume x y :=
  intervalIntegrable_const.add (hF.ℓint.mono_set (by
    rw [uIcc_of_le hxy, uIcc_of_le (hx.trans (hxy.trans hyT))]
    exact Icc_subset_Icc hx hyT))

/-- The integrand `s ↦ E s (γ s).1` is continuous on `[a,b] ⊆ [0,T]` for continuous `γ`. -/
theorem continuousOn_field_comp (hF : OneField T E ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbT : b ≤ T) {γ : ℝ → Phase} (hγ : ContinuousOn γ (Icc a b)) :
    ContinuousOn (fun s => E s (γ s).1) (Icc a b) := by
  have hmap : MapsTo (fun s => (s, (γ s).1)) (Icc a b) (Icc (0 : ℝ) T ×ˢ univ) := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩
  have hc : ContinuousOn (fun s => (s, (γ s).1)) (Icc a b) :=
    continuousOn_id.prodMk (continuous_fst.comp_continuousOn hγ)
  exact hF.cont.comp hc hmap

/-- A piece integral of a function bounded by `(1+ℓ) M` is at most `M/2`, when `∫_a^b (1+ℓ) ≤ 1/2`. -/
theorem norm_integral_le_half (hF : OneField T E ℓ) {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htb : t ≤ b) (hbT : b ≤ T) (hsmall : ∫ s in a..b, (1 + ℓ s) ≤ 1 / 2) {M : ℝ} (hM0 : 0 ≤ M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ∀ s ∈ Ioc a t, ‖f s‖ ≤ (1 + ℓ s) * M) : ‖∫ s in a..t, f s‖ ≤ M / 2 := by
  have hJi : IntervalIntegrable (fun s => (1 + ℓ s) * M) volume a t :=
    (onePlus_intervalIntegrable hF ha hat (htb.trans hbT)).mul_const M
  have hfi : IntervalIntegrable (fun s => (1 + ℓ s)) volume a b :=
    onePlus_intervalIntegrable hF ha (hat.trans htb) hbT
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun s => 1 + ℓ s) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (fun s hs => ?_))
    have := hF.ℓnn s ⟨(ha.trans hs.1.le), hs.2.trans hbT⟩
    show (0 : ℝ) ≤ 1 + ℓ s
    linarith
  have hmono : ∫ s in a..t, (1 + ℓ s) ≤ ∫ s in a..b, (1 + ℓ s) :=
    intervalIntegral.integral_mono_interval le_rfl hat htb hnn hfi
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hat (ae_of_all _ (fun s hs => hf s hs)) hJi
  calc ‖∫ s in a..t, f s‖ ≤ ∫ s in a..t, (1 + ℓ s) * M := h1
    _ = (∫ s in a..t, (1 + ℓ s)) * M := intervalIntegral.integral_mul_const M _
    _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right (hmono.trans hsmall) hM0
    _ = M / 2 := by ring

/-- The difference estimate on one piece. If `γ, γ'` solve the integral equation on `[a,b]` with
noises `n, n'` differing by at most `ε`, and `∫_a^b (1+ℓ) ≤ 1/2`, then
`‖γ t - γ' t‖ ≤ 2 ‖γ a - γ' a‖ + 4 |c| ε` on `[a,b]`. -/
theorem oneEq_difference (hF : OneField T E ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hsmall : ∫ s in a..b, (1 + ℓ s) ≤ 1 / 2)
    {γ γ' : ℝ → Phase} (hγ : OneEq E c n a b γ) (hγ' : OneEq E c n' a b γ')
    {ε : ℝ} (hε : ∀ t ∈ Icc a b, ‖n t - n' t‖ ≤ ε) :
    ∀ t ∈ Icc a b, ‖γ t - γ' t‖ ≤ 2 * ‖γ a - γ' a‖ + 4 * |c| * ε := by
  set Δ : ℝ → Phase := fun s => γ s - γ' s with hΔ
  have hΔc : ContinuousOn (fun s => ‖Δ s‖) (Icc a b) := (hγ.1.sub hγ'.1).norm
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc).exists_isMaxOn (nonempty_Icc.2 hab) hΔc
  set M := ‖Δ t₀‖ with hM
  have hM' : ∀ s ∈ Icc a b, ‖Δ s‖ ≤ M := fun s hs => hmax hs
  have hM0 : 0 ≤ M := norm_nonneg _
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε a ⟨le_rfl, hab⟩)
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hkey : ∀ t ∈ Icc a b, ‖Δ t‖ ≤ ‖Δ a‖ + 2 * |c| * ε + M / 2 := by
    intro t ht
    have hat : a ≤ t := ht.1
    have htb : t ≤ b := ht.2
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le hat]; exact Icc_subset_Icc le_rfl htb
    -- pointwise bounds on `(a, t]`
    have hpt : ∀ s ∈ Ioc a t, ‖(Δ s).2‖ ≤ (1 + ℓ s) * M ∧
        ‖E s (γ s).1 - E s (γ' s).1‖ ≤ (1 + ℓ s) * M := by
      intro s hs
      have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans htb⟩
      have hs0 : s ∈ Ioc 0 T := ⟨lt_of_le_of_lt ha hs.1, hs.2.trans (htb.trans hbT)⟩
      have hℓs : 0 ≤ ℓ s := hF.ℓnn s ⟨hs0.1.le, hs0.2⟩
      have hΔs := hM' s hsI
      constructor
      · have h2 : ‖(Δ s).2‖ ≤ ‖Δ s‖ := norm_snd_le _
        nlinarith
      · calc ‖E s (γ s).1 - E s (γ' s).1‖ ≤ ℓ s * ‖(γ s).1 - (γ' s).1‖ := hF.lip s hs0 _ _
          _ ≤ ℓ s * M := mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hΔs) hℓs
          _ ≤ (1 + ℓ s) * M := by nlinarith
    -- integrability on `[a,t]`
    have hγ2 : IntervalIntegrable (fun s => (γ s).2) volume a t :=
      (continuous_snd.comp_continuousOn hγ.1 |>.mono hsub).intervalIntegrable
    have hγ'2 : IntervalIntegrable (fun s => (γ' s).2) volume a t :=
      (continuous_snd.comp_continuousOn hγ'.1 |>.mono hsub).intervalIntegrable
    have hEγ : IntervalIntegrable (fun s => E s (γ s).1) volume a t :=
      ((continuousOn_field_comp hF ha hab hbT hγ.1).mono hsub).intervalIntegrable
    have hEγ' : IntervalIntegrable (fun s => E s (γ' s).1) volume a t :=
      ((continuousOn_field_comp hF ha hab hbT hγ'.1).mono hsub).intervalIntegrable
    -- position
    have hpos : (Δ t).1 = (Δ a).1 + ∫ s in a..t, (Δ s).2 := by
      have hint : ∫ s in a..t, (Δ s).2 = (∫ s in a..t, (γ s).2) - ∫ s in a..t, (γ' s).2 := by
        simp only [hΔ, Prod.snd_sub]
        exact intervalIntegral.integral_sub hγ2 hγ'2
      rw [hint]
      have e1 := (hγ.2 t ⟨hat, htb⟩).1
      have e2 := (hγ'.2 t ⟨hat, htb⟩).1
      show (γ t).1 - (γ' t).1 = ((γ a).1 - (γ' a).1) +
        ((∫ s in a..t, (γ s).2) - ∫ s in a..t, (γ' s).2)
      rw [e1, e2]
      abel
    have hpos_b : ‖(Δ t).1‖ ≤ ‖Δ a‖ + M / 2 := by
      have hI : ‖∫ s in a..t, (Δ s).2‖ ≤ M / 2 :=
        norm_integral_le_half hF ha hat htb hbT hsmall hM0 (fun s hs => (hpt s hs).1)
      rw [hpos]
      refine (norm_add_le _ _).trans ?_
      have : ‖(Δ a).1‖ ≤ ‖Δ a‖ := norm_fst_le _
      linarith
    -- velocity
    have hvel : (Δ t).2 = (Δ a).2 + (∫ s in a..t, (E s (γ s).1 - E s (γ' s).1))
        + c • (((n t - n' t) - (n a - n' a))) := by
      have hint : ∫ s in a..t, (E s (γ s).1 - E s (γ' s).1) =
          (∫ s in a..t, E s (γ s).1) - ∫ s in a..t, E s (γ' s).1 :=
        intervalIntegral.integral_sub hEγ hEγ'
      have e1 := (hγ.2 t ⟨hat, htb⟩).2
      have e2 := (hγ'.2 t ⟨hat, htb⟩).2
      have hn : c • (n t - n a) - c • (n' t - n' a) = c • ((n t - n' t) - (n a - n' a)) := by
        rw [← smul_sub]; congr 1; abel
      rw [hint]
      show (γ t).2 - (γ' t).2 = ((γ a).2 - (γ' a).2) +
        ((∫ s in a..t, E s (γ s).1) - ∫ s in a..t, E s (γ' s).1) +
          c • ((n t - n' t) - (n a - n' a))
      rw [e1, e2, ← hn]
      abel
    have hvel_b : ‖(Δ t).2‖ ≤ ‖Δ a‖ + M / 2 + 2 * |c| * ε := by
      have hI : ‖∫ s in a..t, (E s (γ s).1 - E s (γ' s).1)‖ ≤ M / 2 :=
        norm_integral_le_half hF ha hat htb hbT hsmall hM0 (fun s hs => (hpt s hs).2)
      have hN : ‖c • ((n t - n' t) - (n a - n' a))‖ ≤ 2 * |c| * ε := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖(n t - n' t) - (n a - n' a)‖ ≤ 2 * ε :=
          (norm_sub_le _ _).trans (by linarith [hε t ⟨hat, htb⟩, hε a ⟨le_rfl, hab⟩])
        calc |c| * ‖(n t - n' t) - (n a - n' a)‖ ≤ |c| * (2 * ε) :=
              mul_le_mul_of_nonneg_left h1 hc0
          _ = 2 * |c| * ε := by ring
      rw [hvel]
      have t1 := norm_add_le ((Δ a).2 + ∫ s in a..t, (E s (γ s).1 - E s (γ' s).1))
        (c • ((n t - n' t) - (n a - n' a)))
      have t2 := norm_add_le (Δ a).2 (∫ s in a..t, (E s (γ s).1 - E s (γ' s).1))
      have : ‖(Δ a).2‖ ≤ ‖Δ a‖ := norm_snd_le _
      linarith
    -- combine
    have hpos_b' : ‖(Δ t).1‖ ≤ ‖Δ a‖ + 2 * |c| * ε + M / 2 := by
      have := mul_nonneg hc0 hε0
      linarith
    have hvel_b' : ‖(Δ t).2‖ ≤ ‖Δ a‖ + 2 * |c| * ε + M / 2 := by
      linarith
    rw [Prod.norm_def]
    exact max_le hpos_b' hvel_b'
  have hM2 : M ≤ 2 * ‖Δ a‖ + 4 * |c| * ε := by
    have := hkey t₀ ht₀
    linarith
  intro t ht
  calc ‖Δ t‖ ≤ M := hM' t ht
    _ ≤ 2 * ‖Δ a‖ + 4 * |c| * ε := hM2

/-- The one-piece solution map: the integral equation from the start `p` at time `a`. -/
noncomputable def pieceMap (E : ℝ → Pos → Pos) (c : ℝ) (n : ℝ → Pos) (a : ℝ) (p : Phase)
    (ξ : ℝ → Phase) (t : ℝ) : Phase :=
  (p.1 + ∫ s in a..t, (ξ s).2, p.2 + (∫ s in a..t, E s (ξ s).1) + c • (n t - n a))

/-- The clamp of a time into `[a,b]`. -/
noncomputable def clampI (a b : ℝ) (hab : a ≤ b) (s : ℝ) : Icc a b :=
  ⟨max a (min s b), le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem continuous_clampI (a b : ℝ) (hab : a ≤ b) : Continuous (clampI a b hab) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

theorem clampI_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    ((clampI a b hab t : Icc a b) : ℝ) = t := by
  show max a (min t b) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- The piece map is `1/2`-contracting in the sup norm on `C([a,b], Phase)`: functions at distance at
most `D` have images at distance at most `D/2` (when `∫_a^b (1+ℓ) ≤ 1/2`). -/
theorem pieceMap_dist (hF : OneField T E ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hsmall : ∫ s in a..b, (1 + ℓ s) ≤ 1 / 2) {p : Phase}
    {ξ η : ℝ → Phase} (hξ : ContinuousOn ξ (Icc a b)) (hη : ContinuousOn η (Icc a b))
    {D : ℝ} (hD0 : 0 ≤ D) (hξη : ∀ s ∈ Icc a b, dist (ξ s) (η s) ≤ D)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (pieceMap E c n a p ξ t) (pieceMap E c n a p η t) ≤ D / 2 := by
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hξ2 : IntervalIntegrable (fun s => (ξ s).2) volume a t :=
    ((continuous_snd.comp_continuousOn hξ).mono hsub).intervalIntegrable
  have hη2 : IntervalIntegrable (fun s => (η s).2) volume a t :=
    ((continuous_snd.comp_continuousOn hη).mono hsub).intervalIntegrable
  have hEξ : IntervalIntegrable (fun s => E s (ξ s).1) volume a t :=
    ((continuousOn_field_comp hF ha hab hbT hξ).mono hsub).intervalIntegrable
  have hEη : IntervalIntegrable (fun s => E s (η s).1) volume a t :=
    ((continuousOn_field_comp hF ha hab hbT hη).mono hsub).intervalIntegrable
  have hpt : ∀ s ∈ Ioc a t, ‖(ξ s).2 - (η s).2‖ ≤ (1 + ℓ s) * D ∧
      ‖E s (ξ s).1 - E s (η s).1‖ ≤ (1 + ℓ s) * D := by
    intro s hs
    have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hs0 : s ∈ Ioc 0 T := ⟨lt_of_le_of_lt ha hs.1, hs.2.trans (ht.2.trans hbT)⟩
    have hℓs : 0 ≤ ℓ s := hF.ℓnn s ⟨hs0.1.le, hs0.2⟩
    have hd' : max (dist (ξ s).1 (η s).1) (dist (ξ s).2 (η s).2) ≤ D := by
      rw [← Prod.dist_eq]; exact hξη s hsI
    have h1 : ‖(ξ s).1 - (η s).1‖ ≤ D := by
      rw [← dist_eq_norm]; exact (le_max_left _ _).trans hd'
    have h2 : ‖(ξ s).2 - (η s).2‖ ≤ D := by
      rw [← dist_eq_norm]; exact (le_max_right _ _).trans hd'
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hℓs hD0]
    · calc ‖E s (ξ s).1 - E s (η s).1‖ ≤ ℓ s * ‖(ξ s).1 - (η s).1‖ := hF.lip s hs0 _ _
        _ ≤ ℓ s * D := mul_le_mul_of_nonneg_left h1 hℓs
        _ ≤ (1 + ℓ s) * D := by nlinarith [hD0]
  unfold pieceMap
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub hξ2 hη2]
    exact norm_integral_le_half hF ha ht.1 ht.2 hbT hsmall hD0 (fun s hs => (hpt s hs).1)
  · rw [dist_add_right, dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub hEξ hEη]
    exact norm_integral_le_half hF ha ht.1 ht.2 hbT hsmall hD0 (fun s hs => (hpt s hs).2)

theorem primitive_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a b) := by
  have hu : ContinuousOn f (uIcc a b) := by rw [uIcc_of_le hab]; exact hf
  have hint : IntegrableOn f (uIcc a b) volume := hu.integrableOn_compact isCompact_uIcc
  have h := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hab] at h
  exact h

theorem pieceMap_continuousOn (hF : OneField T E ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbT : b ≤ T) {n : ℝ → Pos} (hn : ContinuousOn n (Icc a b)) (p : Phase) {ξ : ℝ → Phase}
    (hξ : ContinuousOn ξ (Icc a b)) : ContinuousOn (pieceMap E c n a p ξ) (Icc a b) := by
  have h2 : ContinuousOn (fun s => (ξ s).2) (Icc a b) := continuous_snd.comp_continuousOn hξ
  have h1 : ContinuousOn (fun s => E s (ξ s).1) (Icc a b) :=
    continuousOn_field_comp hF ha hab hbT hξ
  unfold pieceMap
  exact ContinuousOn.prodMk (continuousOn_const.add (primitive_continuousOn hab h2))
    ((continuousOn_const.add (primitive_continuousOn hab h1)).add
      (((continuousOn_const : ContinuousOn (fun _ : ℝ => c) (Icc a b))).smul
        (hn.sub (continuousOn_const : ContinuousOn (fun _ : ℝ => n a) (Icc a b)))))

/-- Existence on one piece: from any start `p` at time `a`, the integral equation has a solution on
`[a,b]` whenever `∫_a^b (1+ℓ) ≤ 1/2` (Banach's fixed point for the `1/2`-contraction `Φ`). -/
theorem piece_exists (hF : OneField T E ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hsmall : ∫ s in a..b, (1 + ℓ s) ≤ 1 / 2) {n : ℝ → Pos} (hn : ContinuousOn n (Icc a b))
    (p : Phase) : ∃ ξ : ℝ → Phase, OneEq E c n a b ξ ∧ ξ a = p := by
  -- the extension of a function on `[a,b]` to `ℝ` by clamping
  let ext : C(Icc a b, Phase) → ℝ → Phase := fun x s => x (clampI a b hab s)
  have hext_cont : ∀ x : C(Icc a b, Phase), Continuous (ext x) := fun x =>
    x.continuous.comp (continuous_clampI a b hab)
  let Φ : C(Icc a b, Phase) → C(Icc a b, Phase) := fun x =>
    ⟨(Icc a b).domRestrict (pieceMap E c n a p (ext x)),
      continuousOn_iff_continuous_domRestrict.1
        (pieceMap_continuousOn hF ha hab hbT hn p (hext_cont x).continuousOn)⟩
  have hΦ_apply : ∀ x : C(Icc a b, Phase), ∀ t : Icc a b,
      Φ x t = pieceMap E c n a p (ext x) t := fun x t => rfl
  have hΦ : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) Φ := by
    refine ⟨?_, ?_⟩
    · show (1 / 2 : ℝ) < 1
      norm_num
    · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      have hD0 : 0 ≤ dist x y := dist_nonneg
      change dist (Φ x) (Φ y) ≤ (1 / 2 : ℝ) * dist x y
      refine (ContinuousMap.dist_le (by positivity)).2 (fun t => ?_)
      rw [hΦ_apply, hΦ_apply]
      have hsub : (t : ℝ) ∈ Icc a b := t.2
      have := pieceMap_dist (c := c) (n := n) (p := p) hF ha hab hbT hsmall (ξ := ext x) (η := ext y)
        (hext_cont x).continuousOn (hext_cont y).continuousOn hD0
        (fun s hs => ContinuousMap.dist_apply_le_dist (clampI a b hab s)) hsub
      calc _ ≤ dist x y / 2 := this
        _ = (1 / 2 : ℝ) * dist x y := by ring
  obtain ⟨ξc, hfix, -⟩ := hΦ.exists_fixedPoint (ContinuousMap.const (Icc a b) p)
    (edist_ne_top _ _)
  have hkey : ∀ t ∈ Icc a b, ext ξc t = pieceMap E c n a p (ext ξc) t := by
    intro t ht
    have h1 := (DFunLike.congr_fun hfix (clampI a b hab t)).symm
    rw [hΦ_apply, clampI_of_mem hab ht] at h1
    exact h1
  have hpa : ext ξc a = p := by
    rw [hkey a ⟨le_rfl, hab⟩]
    simp [pieceMap]
  refine ⟨ext ξc, ⟨(hext_cont ξc).continuousOn, fun t ht => ⟨?_, ?_⟩⟩, hpa⟩
  · rw [hkey t ht, hpa]
    rfl
  · rw [hkey t ht, hpa]
    rfl

/-- A uniform partition of `[0,T]` into pieces on which `∫(1+ℓ) ≤ 1/2`. -/
theorem exists_partition (hF : OneField T E ℓ) (hT : 0 ≤ T) :
    ∃ m : ℕ, 0 < m ∧ ∀ j < m, ∫ s in ((j : ℝ) * T / m)..(((j : ℝ) + 1) * T / m),
      (1 + ℓ s) ≤ 1 / 2 := by
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (1 + ℓ s) with hK
  have hI : IntegrableOn (fun s => 1 + ℓ s) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1
      (onePlus_intervalIntegrable hF le_rfl hT le_rfl)
  have hKc : ContinuousOn K (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hT] at h
    exact h
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hKc) (1 / 2) (by norm_num)
  set m : ℕ := ⌈T / δ⌉₊ + 1 with hm_def
  have hm : 0 < m := Nat.succ_pos _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTδ : T / δ < (m : ℝ) := by
    have := Nat.le_ceil (T / δ)
    rw [hm_def]; push_cast; linarith
  have hlen : T / m < δ := by
    rw [div_lt_iff₀ hmR]
    have := (div_lt_iff₀ hδ).1 hTδ
    linarith
  refine ⟨m, hm, fun j hj => ?_⟩
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have ha : (0 : ℝ) ≤ (j : ℝ) * T / m := by positivity
  have hb : ((j : ℝ) + 1) * T / m ≤ T := by
    rw [div_le_iff₀ hmR]
    nlinarith
  have hab : (j : ℝ) * T / m ≤ ((j : ℝ) + 1) * T / m := by
    apply div_le_div_of_nonneg_right _ hmR.le
    nlinarith
  have hdist : dist (((j : ℝ) + 1) * T / m) ((j : ℝ) * T / m) < δ := by
    rw [Real.dist_eq, show ((j : ℝ) + 1) * T / m - (j : ℝ) * T / m = T / m by ring,
      abs_of_nonneg (by positivity)]
    exact hlen
  have hK' := hδK (((j : ℝ) + 1) * T / m) ⟨by positivity, hb⟩ ((j : ℝ) * T / m)
    ⟨ha, hab.trans hb⟩ hdist
  rw [Real.dist_eq] at hK'
  have hI0b : IntervalIntegrable (fun s => 1 + ℓ s) volume 0 (((j : ℝ) + 1) * T / m) :=
    onePlus_intervalIntegrable hF le_rfl (by positivity) hb
  have hI0a : IntervalIntegrable (fun s => 1 + ℓ s) volume 0 ((j : ℝ) * T / m) :=
    onePlus_intervalIntegrable hF le_rfl ha (hab.trans hb)
  have hdiff : ∫ s in ((j : ℝ) * T / m)..(((j : ℝ) + 1) * T / m), (1 + ℓ s) =
      K (((j : ℝ) + 1) * T / m) - K ((j : ℝ) * T / m) :=
    (intervalIntegral.integral_interval_sub_left hI0b hI0a).symm
  rw [hdiff]
  have := le_abs_self (K (((j : ℝ) + 1) * T / m) - K ((j : ℝ) * T / m))
  linarith

/-- Restriction of a global solution to a subinterval, relative to its start. -/
theorem oneEq_restrict (hF : OneField T E ℓ) {n : ℝ → Pos} {γ : ℝ → Phase}
    (hγ : OneEq E c n 0 T γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    OneEq E c n a b γ := by
  have hsub : ∀ x, 0 ≤ x → x ≤ T → IntervalIntegrable (fun s => (γ s).2) volume 0 x := by
    intro x hx0 hxT
    have hc : ContinuousOn (fun s => (γ s).2) (Icc 0 x) :=
      continuous_snd.comp_continuousOn (hγ.1.mono (Icc_subset_Icc le_rfl hxT))
    exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx0]; exact hc)
  have hE : ∀ x, 0 ≤ x → x ≤ T → IntervalIntegrable (fun s => E s (γ s).1) volume 0 x := by
    intro x hx0 hxT
    have hc := continuousOn_field_comp hF le_rfl hx0 hxT (hγ.1.mono (Icc_subset_Icc le_rfl hxT))
    exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx0]; exact hc)
  have haT : a ≤ T := hab.trans hbT
  refine ⟨hγ.1.mono (Icc_subset_Icc ha hbT), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ha.trans ht.1
  have htT : t ≤ T := ht.2.trans hbT
  obtain ⟨e1t, e2t⟩ := hγ.2 t ⟨ht0, htT⟩
  obtain ⟨e1a, e2a⟩ := hγ.2 a ⟨ha, haT⟩
  have s1 : ∫ s in a..t, (γ s).2 = (∫ s in (0 : ℝ)..t, (γ s).2) - ∫ s in (0 : ℝ)..a, (γ s).2 :=
    (intervalIntegral.integral_interval_sub_left (hsub t ht0 htT) (hsub a ha haT)).symm
  have s2 : ∫ s in a..t, E s (γ s).1 = (∫ s in (0 : ℝ)..t, E s (γ s).1) -
      ∫ s in (0 : ℝ)..a, E s (γ s).1 :=
    (intervalIntegral.integral_interval_sub_left (hE t ht0 htT) (hE a ha haT)).symm
  have hn : c • (n t - n a) = c • (n t - n 0) - c • (n a - n 0) := by
    rw [← smul_sub]; congr 1; abel
  constructor
  · rw [s1, e1t, e1a]
    abel
  · rw [s2, hn, e2t, e2a]
    abel

/-- Gluing: a solution on `[0,a]` and a solution on `[a,b]` starting at its endpoint give a solution
on `[0,b]`. -/
theorem oneEq_glue (hF : OneField T E ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {n : ℝ → Pos} {γ ξ : ℝ → Phase} (hγ : OneEq E c n 0 a γ) (hξ : OneEq E c n a b ξ)
    (hγξ : γ a = ξ a) : OneEq E c n 0 b (fun t => if t ≤ a then γ t else ξ t) := by
  set g : ℝ → Phase := fun t => if t ≤ a then γ t else ξ t with hg
  have hg1 : ∀ s ∈ Icc (0 : ℝ) a, g s = γ s := fun s hs => if_pos hs.2
  have hg2 : ∀ s ∈ Icc a b, g s = ξ s := by
    intro s hs
    by_cases h : s ≤ a
    · have hsa : s = a := le_antisymm h hs.1
      show (if s ≤ a then γ s else ξ s) = ξ s
      rw [if_pos h, hsa, hγξ]
    · exact if_neg h
  have hgA : ContinuousOn g (Icc 0 a) := hγ.1.congr (fun s hs => hg1 s hs)
  have hgB : ContinuousOn g (Icc a b) := hξ.1.congr (fun s hs => hg2 s hs)
  have hgc : ContinuousOn g (Icc 0 b) := by
    have h := ContinuousOn.union_of_isClosed hgA hgB isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc ha hab] at h
  have hgc2 : ContinuousOn (fun s => (g s).2) (Icc 0 b) := continuous_snd.comp_continuousOn hgc
  have hgE : ContinuousOn (fun s => E s (g s).1) (Icc 0 b) :=
    continuousOn_field_comp hF le_rfl (ha.trans hab) hbT hgc
  have hg0 : g 0 = γ 0 := hg1 0 ⟨le_rfl, ha⟩
  refine ⟨hgc, fun t ht => ?_⟩
  rcases le_total t a with hta | hta
  · -- the piece `[0,a]`: the glued function is `γ`
    have hgt : g t = γ t := hg1 t ⟨ht.1, hta⟩
    obtain ⟨e1, e2⟩ := hγ.2 t ⟨ht.1, hta⟩
    have i1 : ∫ s in (0 : ℝ)..t, (g s).2 = ∫ s in (0 : ℝ)..t, (γ s).2 :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact congrArg Prod.snd (hg1 s ⟨hs.1, hs.2.trans hta⟩))
    have i2 : ∫ s in (0 : ℝ)..t, E s (g s).1 = ∫ s in (0 : ℝ)..t, E s (γ s).1 :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact congrArg (fun q => E s q.1) (hg1 s ⟨hs.1, hs.2.trans hta⟩))
    rw [hgt, hg0, i1, i2]
    exact ⟨e1, e2⟩
  · -- the piece `[a,b]`: the glued function is `ξ`
    have hgt : g t = ξ t := hg2 t ⟨hta, ht.2⟩
    obtain ⟨f1, f2⟩ := hξ.2 t ⟨hta, ht.2⟩
    obtain ⟨e1, e2⟩ := hγ.2 a ⟨ha, le_rfl⟩
    have hI0a : IntervalIntegrable (fun s => (g s).2) volume 0 a :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ha]; exact hgc2.mono (Icc_subset_Icc le_rfl hab))
    have hIat : IntervalIntegrable (fun s => (g s).2) volume a t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hta]; exact hgc2.mono (Icc_subset_Icc ha ht.2))
    have hE0a : IntervalIntegrable (fun s => E s (g s).1) volume 0 a :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ha]; exact hgE.mono (Icc_subset_Icc le_rfl hab))
    have hEat : IntervalIntegrable (fun s => E s (g s).1) volume a t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hta]; exact hgE.mono (Icc_subset_Icc ha ht.2))
    have hI1 : ∫ s in (0 : ℝ)..t, (g s).2 =
        (∫ s in (0 : ℝ)..a, (γ s).2) + ∫ s in a..t, (ξ s).2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hI0a hIat]
      congr 1
      · exact intervalIntegral.integral_congr (fun s hs => by
          rw [uIcc_of_le ha] at hs
          exact congrArg Prod.snd (hg1 s hs))
      · exact intervalIntegral.integral_congr (fun s hs => by
          rw [uIcc_of_le hta] at hs
          exact congrArg Prod.snd (hg2 s ⟨hs.1, hs.2.trans ht.2⟩))
    have hE1 : ∫ s in (0 : ℝ)..t, E s (g s).1 =
        (∫ s in (0 : ℝ)..a, E s (γ s).1) + ∫ s in a..t, E s (ξ s).1 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hE0a hEat]
      congr 1
      · exact intervalIntegral.integral_congr (fun s hs => by
          rw [uIcc_of_le ha] at hs
          exact congrArg (fun q => E s q.1) (hg1 s hs))
      · exact intervalIntegral.integral_congr (fun s hs => by
          rw [uIcc_of_le hta] at hs
          exact congrArg (fun q => E s q.1) (hg2 s ⟨hs.1, hs.2.trans ht.2⟩))
    rw [hgt, hg0, hI1, hE1]
    refine ⟨?_, ?_⟩
    · rw [f1, ← hγξ, e1]
      abel
    · have hn : c • (n t - n 0) = c • (n a - n 0) + c • (n t - n a) := by
        rw [← smul_add]; congr 1; abel
      rw [f2, ← hγξ, e2, hn]
      abel

/-- The `j`-th partition point `j T / m`. -/
noncomputable def partPt (T : ℝ) (m : ℕ) (j : ℕ) : ℝ := (j : ℝ) * T / m

theorem partPt_zero (T : ℝ) (m : ℕ) : partPt T m 0 = 0 := by simp [partPt]

theorem partPt_last {T : ℝ} {m : ℕ} (hm : 0 < m) : partPt T m m = T := by
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [partPt]
  exact mul_div_cancel_left₀ T this

theorem partPt_mono {T : ℝ} {m : ℕ} (hT : 0 ≤ T) (hm : 0 < m) {j k : ℕ} (hjk : j ≤ k) :
    partPt T m j ≤ partPt T m k := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold partPt
  apply div_le_div_of_nonneg_right _ this.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hT

theorem partPt_nonneg {T : ℝ} {m : ℕ} (hT : 0 ≤ T) (j : ℕ) : 0 ≤ partPt T m j := by
  unfold partPt; positivity

theorem partPt_le {T : ℝ} {m : ℕ} (hT : 0 ≤ T) (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    partPt T m j ≤ T := by
  calc partPt T m j ≤ partPt T m m := partPt_mono hT hm hj
    _ = T := partPt_last hm

/-- Existence on `[0,T]` from any initial state, with the noise `n` continuous on `[0,T]`. -/
theorem oneEq_global_exists (hF : OneField T E ℓ) (hT : 0 ≤ T) {n : ℝ → Pos}
    (hn : ContinuousOn n (Icc 0 T)) (z0 : Phase) :
    ∃ γ : ℝ → Phase, OneEq E c n 0 T γ ∧ γ 0 = z0 := by
  obtain ⟨m, hm, hpart⟩ := exists_partition hF hT
  have claim : ∀ j, j ≤ m → ∃ γ : ℝ → Phase, OneEq E c n 0 (partPt T m j) γ ∧ γ 0 = z0 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => z0, ⟨continuousOn_const, fun t ht => ?_⟩, rfl⟩
      rw [partPt_zero] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0]
      simp
    | succ j ih =>
      intro hj
      obtain ⟨γ, hγ, hγ0⟩ := ih (by omega)
      have ha : 0 ≤ partPt T m j := partPt_nonneg hT j
      have hab : partPt T m j ≤ partPt T m (j + 1) := partPt_mono hT hm (Nat.le_succ j)
      have hbT : partPt T m (j + 1) ≤ T := partPt_le hT hm hj
      have hsm : ∫ s in partPt T m j..partPt T m (j + 1), (1 + ℓ s) ≤ 1 / 2 := by
        have := hpart j (by omega)
        simp only [partPt, Nat.cast_succ]
        exact this
      obtain ⟨ξ, hξ, hξ0⟩ := piece_exists hF ha hab hbT hsm
        (hn.mono (Icc_subset_Icc ha hbT)) (γ (partPt T m j))
      have hγξ : γ (partPt T m j) = ξ (partPt T m j) := hξ0.symm
      refine ⟨fun t => if t ≤ partPt T m j then γ t else ξ t,
        oneEq_glue hF ha hab hbT hγ hξ hγξ, ?_⟩
      show (if (0 : ℝ) ≤ partPt T m j then γ 0 else ξ 0) = z0
      rw [if_pos ha, hγ0]
  obtain ⟨γ, hγ, hγ0⟩ := claim m le_rfl
  rw [partPt_last (T := T) hm] at hγ
  exact ⟨γ, hγ, hγ0⟩

/-- Stability of the one-particle solution map: the solutions on `[0,T]` depend on the start and
the noise with a constant `C` depending only on `E, ℓ, T, c` (and the partition), not on the data. -/
theorem oneEq_global_lipschitz (hF : OneField T E ℓ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n n' : ℝ → Pos} {γ γ' : ℝ → Phase} {ε : ℝ},
      OneEq E c n 0 T γ → OneEq E c n' 0 T γ' → (∀ t ∈ Icc (0 : ℝ) T, ‖n t - n' t‖ ≤ ε) →
      ∀ t ∈ Icc (0 : ℝ) T, ‖γ t - γ' t‖ ≤ C * (‖γ 0 - γ' 0‖ + |c| * ε) := by
  obtain ⟨m, hm, hpart⟩ := exists_partition hF hT
  refine ⟨4 * 3 ^ m, by positivity, fun {n n' γ γ' ε} hγ hγ' hε t ht => ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 ⟨le_rfl, hT⟩)
  set q := ‖γ 0 - γ' 0‖ + |c| * ε with hq
  have hq0 : 0 ≤ q := by
    have := abs_nonneg c
    positivity
  have hclaim : ∀ j, j ≤ m → ∀ t ∈ Icc (0 : ℝ) (partPt T m j),
      ‖γ t - γ' t‖ ≤ 4 * 3 ^ j * q := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      rw [partPt_zero] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, pow_zero]
      have := abs_nonneg c
      have : 0 ≤ |c| * ε := mul_nonneg (abs_nonneg c) hε0
      linarith [norm_nonneg (γ 0 - γ' 0)]
    | succ j ih =>
      intro hj t ht
      have hjm : j ≤ m := by omega
      have ha : 0 ≤ partPt T m j := partPt_nonneg hT j
      have hab : partPt T m j ≤ partPt T m (j + 1) := partPt_mono hT hm (Nat.le_succ j)
      have hbT : partPt T m (j + 1) ≤ T := partPt_le hT hm hj
      have hsm : ∫ s in partPt T m j..partPt T m (j + 1), (1 + ℓ s) ≤ 1 / 2 := by
        have := hpart j (by omega)
        simp only [partPt, Nat.cast_succ]
        exact this
      have hγp := oneEq_restrict hF hγ ha hab hbT
      have hγ'p := oneEq_restrict hF hγ' ha hab hbT
      have hεp : ∀ s ∈ Icc (partPt T m j) (partPt T m (j + 1)), ‖n s - n' s‖ ≤ ε :=
        fun s hs => hε s ⟨ha.trans hs.1, hs.2.trans hbT⟩
      have hdiff := oneEq_difference hF ha hab hbT hsm hγp hγ'p hεp
      have hpa : ‖γ (partPt T m j) - γ' (partPt T m j)‖ ≤ 4 * 3 ^ j * q :=
        ih hjm _ ⟨ha, le_rfl⟩
      rcases le_total t (partPt T m j) with hta | hta
      · have h3' : (1 : ℝ) ≤ 3 ^ (j + 1) := one_le_pow₀ (by norm_num)
        have hq' : 0 ≤ 4 * 3 ^ j * q := by positivity
        have := ih hjm t ⟨ht.1, hta⟩
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3) j]
      · have hd := hdiff t ⟨hta, ht.2⟩
        have h3 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
        have hcε : |c| * ε ≤ q := by
          have := norm_nonneg (γ 0 - γ' 0)
          linarith
        have hcε0 : 0 ≤ |c| * ε := mul_nonneg (abs_nonneg c) hε0
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.2 h3) hq0]
  have hfin := hclaim m le_rfl t (by rw [partPt_last (T := T) hm]; exact ht)
  rw [hq] at hfin ⊢
  linarith

/-- Uniqueness of the solution on `[0,T]`. -/
theorem oneEq_global_unique (hF : OneField T E ℓ) (hT : 0 ≤ T) {n : ℝ → Pos}
    {γ γ' : ℝ → Phase} (hγ : OneEq E c n 0 T γ) (hγ' : OneEq E c n 0 T γ')
    (h0 : γ 0 = γ' 0) : ∀ t ∈ Icc (0 : ℝ) T, γ t = γ' t := by
  obtain ⟨C, _, hL⟩ := oneEq_global_lipschitz (c := c) hF hT
  intro t ht
  have h := hL hγ hγ' (ε := 0) (fun s _ => by simp) t ht
  have h2 : ‖γ t - γ' t‖ ≤ 0 := by simpa [h0] using h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

end Estimates

section OnePathMap

variable {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} {I : Interaction}

theorem noiseAt_zero_of {w : C(ℝ≥0, Pos)} (hw0 : w 0 = 0) : noiseAt w 0 = 0 := by
  unfold noiseAt
  rw [Real.toNNReal_zero, hw0]

theorem noiseAt_continuousOn (w : C(ℝ≥0, Pos)) (T : ℝ) :
    ContinuousOn (fun t => noiseAt w t) (Icc 0 T) :=
  (w.continuous.comp continuous_real_toNNReal).continuousOn

/-- The one-particle equation with noise `w(0) = 0` is the integral form on `[0,T]`. -/
theorem isOneParticleSol_iff {T : ℝ≥0} (hF : OneField (T : ℝ) E ℓ) {w : C(ℝ≥0, Pos)}
    (hw0 : w 0 = 0) (z0 : Phase) (γ : ℝ → Phase) :
    IsOneParticleSol I E T z0 w γ ↔
      (OneEq E (Real.sqrt (2 * I.σ)) (fun t => noiseAt w t) 0 (T : ℝ) γ ∧ γ 0 = z0) := by
  constructor
  · intro h
    refine ⟨⟨h.continuousOn, fun t ht => ⟨?_, ?_⟩⟩, h.start⟩
    · have := h.position t ht
      simp only [h.start]
      exact this
    · have := h.velocity t ht
      simp only [h.start, noiseAt_zero_of hw0, sub_zero]
      exact this
  · rintro ⟨⟨hc, hEq⟩, hs⟩
    refine ⟨hc, hs, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (by exact_mod_cast (T.2 : (0:ℝ) ≤ T) : (0:ℝ) ≤ T)]
        exact continuousOn_field_comp hF le_rfl (by exact_mod_cast (T.2 : (0:ℝ) ≤ T)) le_rfl hc)
    · obtain ⟨e1, _⟩ := hEq t ht
      rw [hs] at e1
      exact e1
    · obtain ⟨_, e2⟩ := hEq t ht
      rw [hs] at e2
      simp only [noiseAt_zero_of hw0, sub_zero] at e2 ⊢
      exact e2

/-- The sup distance of the noise on `[0,T]` controls the noise difference at every time. -/
theorem noise_sup_bound {T : ℝ≥0} {w w' : C(ℝ≥0, Pos)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖noiseAt w t - noiseAt w' t‖ ≤
      dist (w.restrict (Icc (0 : ℝ≥0) T)) (w'.restrict (Icc (0 : ℝ≥0) T)) := by
  have hmem : t.toNNReal ∈ Icc (0 : ℝ≥0) T :=
    ⟨by positivity, Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  have h := ContinuousMap.dist_apply_le_dist (f := w.restrict (Icc (0 : ℝ≥0) T))
    (g := w'.restrict (Icc (0 : ℝ≥0) T)) (⟨t.toNNReal, hmem⟩ : Icc (0 : ℝ≥0) T)
  unfold noiseAt
  rw [← dist_eq_norm]
  exact h

/-- The one-particle map value is the solution of the integral equation, for `w 0 = 0`. -/
theorem onePath_apply_eq {T : ℝ≥0} (hF : OneField (T : ℝ) E ℓ) {w : C(ℝ≥0, Pos)}
    (hw0 : w 0 = 0) {z0 : Phase} {γ : ℝ → Phase}
    (hγ : OneEq E (Real.sqrt (2 * I.σ)) (fun t => noiseAt w t) 0 (T : ℝ) γ) (hγ0 : γ 0 = z0)
    (t : Icc (0 : ℝ) (T : ℝ)) : onePath I T E z0 w t = γ t := by
  have h : ∃ g : ℝ → Phase, IsOneParticleSol I E T z0 w g :=
    ⟨γ, (isOneParticleSol_iff hF hw0 z0 γ).2 ⟨hγ, hγ0⟩⟩
  have hs := (isOneParticleSol_iff hF hw0 z0 (Classical.choose h)).1 (Classical.choose_spec h)
  rw [onePath, dif_pos h]
  exact oneEq_global_unique hF (NNReal.coe_nonneg T) hs.1 hγ (hs.2.trans hγ0.symm) t t.2

/-- Existence and uniqueness on `[0,T]` of the one-particle solution, for noise vanishing at `0`. -/
theorem onePath_exists_unique {T : ℝ≥0} (hF : OneField (T : ℝ) E ℓ) {w : C(ℝ≥0, Pos)}
    (hw0 : w 0 = 0) (z0 : Phase) :
    ∃ γ : ℝ → Phase, IsOneParticleSol I E T z0 w γ ∧
      ∀ γ' : ℝ → Phase, IsOneParticleSol I E T z0 w γ' → ∀ t ∈ Icc (0 : ℝ) T, γ' t = γ t := by
  obtain ⟨γ, hγ, hγ0⟩ := oneEq_global_exists (c := Real.sqrt (2 * I.σ)) hF (NNReal.coe_nonneg T)
    (noiseAt_continuousOn w (T : ℝ)) z0
  refine ⟨γ, (isOneParticleSol_iff hF hw0 z0 γ).2 ⟨hγ, hγ0⟩, fun γ' hγ'' t ht => ?_⟩
  have hs := (isOneParticleSol_iff hF hw0 z0 γ').1 hγ''
  exact oneEq_global_unique hF (NNReal.coe_nonneg T) hs.1 hγ (hs.2.trans hγ0.symm) t ht

/-- The one-particle map is Lipschitz on `[0,T]` in the initial state and the sup norm of the
noise, for noises vanishing at time `0`. -/
theorem onePath_lipschitz (T : ℝ≥0) (hF : OneField (T : ℝ) E ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z0 z0' : Phase} {w w' : C(ℝ≥0, Pos)}, w 0 = 0 → w' 0 = 0 →
      dist (onePath I T E z0 w) (onePath I T E z0' w') ≤
        C * (dist z0 z0' + |Real.sqrt (2 * I.σ)| *
          dist (w.restrict (Icc (0 : ℝ≥0) T)) (w'.restrict (Icc (0 : ℝ≥0) T))) := by
  obtain ⟨C, hC0, hL⟩ := oneEq_global_lipschitz (c := Real.sqrt (2 * I.σ)) hF (NNReal.coe_nonneg T)
  refine ⟨C, hC0, fun {z0 z0'} {w w'} hw0 hw0' => ?_⟩
  obtain ⟨γ, hγ, hγ0⟩ := oneEq_global_exists (c := Real.sqrt (2 * I.σ)) hF (NNReal.coe_nonneg T)
    (noiseAt_continuousOn w (T : ℝ)) z0
  obtain ⟨γ', hγ', hγ0'⟩ := oneEq_global_exists (c := Real.sqrt (2 * I.σ)) hF (NNReal.coe_nonneg T)
    (noiseAt_continuousOn w' (T : ℝ)) z0'
  have hε : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ‖noiseAt w t - noiseAt w' t‖ ≤
      dist (w.restrict (Icc (0 : ℝ≥0) T)) (w'.restrict (Icc (0 : ℝ≥0) T)) :=
    fun t ht => noise_sup_bound ht
  have hb := hL hγ hγ' hε
  rw [hγ0, hγ0'] at hb
  refine (ContinuousMap.dist_le (by positivity)).2 (fun t => ?_)
  rw [onePath_apply_eq hF hw0 hγ hγ0 t, onePath_apply_eq hF hw0' hγ' hγ0' t, dist_eq_norm,
    dist_eq_norm]
  exact hb t t.2

/-- The one-particle map is continuous on the set of pairs with noise vanishing at time `0`. -/
theorem onePath_continuousOn (T : ℝ≥0) (hF : OneField (T : ℝ) E ℓ) :
    ContinuousOn (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2)
      (univ ×ˢ {w : C(ℝ≥0, Pos) | w 0 = 0}) := by
  obtain ⟨C, hC0, hL⟩ := onePath_lipschitz (I := I) T hF
  intro p hp
  set S : Set (Phase × C(ℝ≥0, Pos)) := univ ×ˢ {w : C(ℝ≥0, Pos) | w 0 = 0} with hS
  set g : Phase × C(ℝ≥0, Pos) → ℝ := fun x => C * (dist x.1 p.1 + |Real.sqrt (2 * I.σ)| *
    dist (x.2.restrict (Icc (0 : ℝ≥0) T)) (p.2.restrict (Icc (0 : ℝ≥0) T))) with hg
  have hgc : Continuous g := by
    refine continuous_const.mul (Continuous.add (continuous_fst.dist continuous_const) ?_)
    refine continuous_const.mul ?_
    exact (((ContinuousMap.continuous_restrict (Icc (0 : ℝ≥0) T)).comp continuous_snd).dist
      continuous_const)
  have hgp : g p = 0 := by simp [hg]
  have hbd : ∀ x ∈ S, dist (onePath I T E x.1 x.2) (onePath I T E p.1 p.2) ≤ g x := by
    intro x hx
    exact hL (z0 := x.1) (z0' := p.1) (w := x.2) (w' := p.2) (mem_setOf.1 (mem_prod.1 hx).2)
      (mem_setOf.1 (mem_prod.1 hp).2)
  have hlim : Tendsto g (𝓝[S] p) (𝓝 0) := by
    have h := (hgc.tendsto p).mono_left (nhdsWithin_le_nhds (s := S))
    rw [hgp] at h
    exact h
  have hnn : ∀ x : Phase × C(ℝ≥0, Pos), 0 ≤ g x := fun x => by
    have := hC0
    simp only [hg]
    positivity
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun x => dist_nonneg)
    (eventually_nhdsWithin_of_forall hbd) hlim

/-- Almost every Wiener path vanishes at time `0`. -/
theorem wiener_ae_zero {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    ∀ᵐ w ∂W, w 0 = 0 := by
  have h : ∀ i : Fin 3, ∀ᵐ w ∂W, w 0 i = 0 := fun i =>
    ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero
      (hW.isBrownianReal_coord i).toIsPreBrownianReal
  filter_upwards [ae_all_iff.2 h] with w hw
  ext i
  exact hw i

/-- The one-particle path map is a.e. measurable for the product of an initial law and the Wiener
measure, given the field hypotheses in `OneField`. -/
theorem onePath_aemeasurable_of (T : ℝ≥0) (hF : OneField (T : ℝ) E ℓ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos))
    [IsProbabilityMeasure W] (hW0 : ∀ᵐ w ∂W, w 0 = 0) :
    AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2) (μ.prod W) := by
  set S : Set (Phase × C(ℝ≥0, Pos)) := univ ×ˢ {w : C(ℝ≥0, Pos) | w 0 = 0} with hS
  have hSm : MeasurableSet S :=
    MeasurableSet.univ.prod (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  have hsub : {p : Phase × C(ℝ≥0, Pos) | p ∉ S} ⊆
      univ ×ˢ {w : C(ℝ≥0, Pos) | ¬ w 0 = 0} := by
    intro p hp
    exact mem_prod.2 ⟨mem_univ _, fun h => hp (mem_prod.2 ⟨mem_univ _, h⟩)⟩
  have hnull : (μ.prod W) (univ ×ˢ {w : C(ℝ≥0, Pos) | ¬ w 0 = 0}) = 0 := by
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact ae_iff.1 hW0
  have hae : ∀ᵐ p ∂(μ.prod W), p ∈ S := ae_iff.2 (measure_mono_null hsub hnull)
  have hres : (μ.prod W).restrict S = μ.prod W := Measure.restrict_eq_self_of_ae_mem hae
  have h : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2)
      ((μ.prod W).restrict S) :=
    (onePath_continuousOn T hF).aemeasurable hSm
  rwa [hres] at h

end OnePathMap

end VPFPChaos
