module

public import CoulombCutoff.Long.S6Visits.Parameters
public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.VPBoundsLong

/-!
# Kinematics of the cylinder tests (rev3 §6.1, auxiliary)

Auxiliary file for `cylinder_pair_kinematics` (rev3 L2046-2087; node B.6.3, R3.6.3). The argument
is first carried out for an abstract pair of curves `Y` (relative position) and `U` (relative
velocity) on `[a, b]`, with `Y' = U` and the two velocity bounds the paper derives from `eq:max`:
* `KinPair.var`: `|U(t) - U(t')| ≤ A (η + |t - t'|)` ("the velocity varies by `O_D(η)` on this
  interval", from `eq:max` and the bounded reference field);
* `KinPair.long`: `|U(t) - U(τ)| ≤ A η + |Y(τ)|/2 + |U(τ)|/8` on all of `I = [a, b]` (the paper's
  bound `C_D η + C h₀ (ε + C_D η + h₀ sup_I |V_i - V_j|)` "by comparison with `Z̄_i`", after
  choosing `h₀` small in terms of `‖∇E‖_∞`).

The three claims (a), (b), (c) of `cylinder_pair_kinematics` are then pure geometry:
`cylKin_lower_visit` (a lower test gives a visit), `cylKin_no_repeat` (no repetition),
`cylKin_encounter` (an encounter forces an upper, endpoint or slow test). `cylKin_instance`
verifies `KinPair` for a pair of particles of the cutoff system on the event `eq:max`, from the
characteristic ODE (`cylKin_refpair`: the reference pair `Z̄_i - Z̄_j` over a time `2 h₀`).

The tests are written with `kinS y u = -y·u/|u|²` and `kinB C₂ H η ε u = C₂ (Hη + εη/|u|)/|u|`,
equal by definition to `cylS`, `cylB` of `Cylinders.lean` (which imports this file).

Differs from the paper: (a) uses the predicted time `s_*` directly (no intermediate value
theorem is needed); in (b) the time gap of two predicted visits is bounded through the projection
on `u/|u|` at the first start; no largeness of `N` is used beyond the scale relations
`ε ≤ η²`, `H ≤ η ≤ 1`, `H η = d_* ε`, `d_* ≤ 1` (valid for all `N ≥ 1`).

Main declarations: `kinS`, `kinB`, `kinLower`, `kinUpper`, `KinPair`, `cylKin_scales`,
`cylKin_lower_visit`, `cylKin_no_repeat`, `cylKin_encounter`, `cylKin_refpair`, `cylKin_instance`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `s_* = -y·u/|u|²` (as `cylS`; auxiliary, B.6.3). -/
noncomputable def kinS (y u : Pos) : ℝ := -inner ℝ y u / ‖u‖ ^ 2

/-- `b(u) = C₂ (H η + ε η/|u|)/|u|` (as `cylB`; auxiliary, B.6.3). -/
noncomputable def kinB (C₂ H η ε : ℝ) (u : Pos) : ℝ := C₂ * (H * η + ε * η / ‖u‖) / ‖u‖

/-- The lower (shortened) cylinder test in the relative variables `y, u` (auxiliary, B.6.3). -/
def kinLower (C₁ C₂ H η ε l : ℝ) (y u : Pos) : Prop :=
  C₁ * η ≤ ‖u‖ ∧ ‖y + kinS y u • u‖ ≤ ε - C₂ * H * η ∧ kinB C₂ H η ε u ≤ kinS y u ∧
    kinS y u ≤ l - kinB C₂ H η ε u

/-- The upper (enlarged) cylinder test in the relative variables `y, u` (auxiliary, B.6.3). -/
def kinUpper (C₁ C₂ H η ε l : ℝ) (y u : Pos) : Prop :=
  C₁ * η ≤ ‖u‖ ∧ ‖y + kinS y u • u‖ ≤ ε + C₂ * H * η ∧ -kinB C₂ H η ε u ≤ kinS y u ∧
    kinS y u ≤ l + kinB C₂ H η ε u

/-- The hypotheses on the relative motion `(Y, U)` of a pair on `I = [a, b]` (auxiliary, B.6.3):
`Y' = U`, the velocity varies by `A (η + |t - t'|)`, and over the whole of `I` by
`A η + |Y(τ)|/2 + |U(τ)|/8` (the paper's comparison with the reference pair). -/
structure KinPair (Y U : ℝ → Pos) (a b η A : ℝ) : Prop where
  /-- `Y' = U`. -/
  deriv : ∀ t, HasDerivAt Y (U t) t
  /-- Short-time variation of the velocity. -/
  var : ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, ‖U t - U t'‖ ≤ A * (η + |t - t'|)
  /-- Variation of the velocity over `I`. -/
  long : ∀ t ∈ Set.Icc a b, ∀ τ ∈ Set.Icc a b, ‖U t - U τ‖ ≤ A * η + ‖Y τ‖ / 2 + ‖U τ‖ / 8

/-- The scale relations used by the kinematics (auxiliary, B.6.2-B.6.3). -/
structure KinScales (ε η H d : ℝ) : Prop where
  /-- `ε > 0`. -/
  eps_pos : 0 < ε
  /-- `η > 0`. -/
  eta_pos : 0 < η
  /-- `H > 0`. -/
  step_pos : 0 < H
  /-- `ε ≤ η²`. -/
  eps_le : ε ≤ η ^ 2
  /-- `η ≤ 1`. -/
  eta_le : η ≤ 1
  /-- `H ≤ η`. -/
  step_le : H ≤ η
  /-- `d ≤ 1`. -/
  d_le : d ≤ 1
  /-- `H η = d ε`. -/
  step_eta : H * η = d * ε

/-- The scales of §6.1 (rev3 L2040-2045; B.6.2): `ε, η, d_*, H > 0`, `ε ≤ η²`, `η ≤ 1`, `H ≤ η`,
`η ≤ d_* ≤ 1`, `H η = d_* ε`, for `N ≥ 1`. -/
theorem cylKin_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    0 < cutoffScale β N ∧ 0 < etaScale β N ∧ 0 < dStar β κ N ∧ 0 < visitStep β κ N ∧
    cutoffScale β N ≤ etaScale β N ^ 2 ∧ etaScale β N ≤ 1 ∧ visitStep β κ N ≤ etaScale β N ∧
    etaScale β N ≤ dStar β κ N ∧ dStar β κ N ≤ 1 ∧
    visitStep β κ N * etaScale β N = dStar β κ N * cutoffScale β N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hε0 : 0 < cutoffScale β N := by rw [visitPar_eps]; exact Real.rpow_pos_of_pos hN0 _
  have hη0 : 0 < etaScale β N := by rw [visitPar_eta β hN]; exact Real.rpow_pos_of_pos hN0 _
  have hd0 : 0 < dStar β κ N := by rw [visitPar_dStar β κ hN]; exact Real.rpow_pos_of_pos hN0 _
  obtain ⟨c, hc, hpar⟩ := visit_parameters hβ hκ
  obtain ⟨h1, h2, -, h4⟩ := hpar N hN
  have hL1 : 1 ≤ lScale N := Real.one_le_rpow hN1 (by norm_num)
  have hLc : lScale N ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hηd : etaScale β N ≤ dStar β κ N := h1.trans (mul_le_of_le_one_left hd0.le hLc)
  refine ⟨hε0, hη0, hd0, by unfold visitStep; positivity, ?_,
    visitPar_eta_le_one (by linarith [hβ.2]) hN, h4, hηd, h2.trans hLc, ?_⟩
  · rw [visitPar_eps, visitPar_eta β hN, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [hβ.1])
  · unfold visitStep
    field_simp

/-! ### Elementary geometry of `s_*` -/

/-- `y + s_* u ⊥ u` (auxiliary). -/
theorem kinS_orth {y u : Pos} (hu : u ≠ 0) : inner ℝ (y + kinS y u • u) u = 0 := by
  have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
  unfold kinS
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- `s - s_* = (y + s u)·u/|u|²` (auxiliary). -/
theorem kinS_sub {y u : Pos} (hu : u ≠ 0) (s : ℝ) :
    s - kinS y u = inner ℝ (y + s • u) u / ‖u‖ ^ 2 := by
  have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
  unfold kinS
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- `|y + s_* u| ≤ |y + s u|` for every `s` (the orthogonal projection shortens; auxiliary). -/
theorem kinS_norm_le {y u : Pos} (hu : u ≠ 0) (s : ℝ) :
    ‖y + kinS y u • u‖ ≤ ‖y + s • u‖ := by
  have horth := kinS_orth (y := y) hu
  have e : y + s • u = (y + kinS y u • u) + (s - kinS y u) • u := by
    rw [sub_smul]; abel
  have hp : ‖y + s • u‖ ^ 2 = ‖y + kinS y u • u‖ ^ 2 + ‖(s - kinS y u) • u‖ ^ 2 := by
    rw [e, norm_add_sq_real, inner_smul_right, horth]; ring
  have h0 : ‖y + kinS y u • u‖ ^ 2 ≤ ‖y + s • u‖ ^ 2 := by
    rw [hp]; nlinarith [sq_nonneg ‖(s - kinS y u) • u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h0

/-- `b(u) ≥ 0` (auxiliary). -/
theorem kinB_nonneg {C₂ H η ε : ℝ} (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (u : Pos) : 0 ≤ kinB C₂ H η ε u := by
  unfold kinB
  have := norm_nonneg u
  positivity

/-! ### Short-time kinematics -/

/-- The mean value inequality for the relative position (auxiliary): if `Y' = U` and
`|U(r) - U(t)| ≤ D` on `[t, t']`, then `|Y(t') - Y(t) - (t' - t) U(t)| ≤ D (t' - t)`. -/
theorem cylKin_pos {Y U : ℝ → Pos} (hY : ∀ t, HasDerivAt Y (U t) t) {t t' D : ℝ} (htt : t ≤ t')
    (hD : ∀ r ∈ Set.Icc t t', ‖U r - U t‖ ≤ D) :
    ‖Y t' - Y t - (t' - t) • U t‖ ≤ D * (t' - t) := by
  set F : ℝ → Pos := fun r => Y r - (r - t) • U t with hF
  have hder : ∀ r ∈ Set.Icc t t', HasDerivWithinAt F (U r - U t) (Set.Icc t t') r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => (r - t) • U t) ((1 : ℝ) • U t) r :=
      ((hasDerivAt_id r).sub_const t).smul_const (U t)
    rw [one_smul] at h1
    exact ((hY r).sub h1).hasDerivWithinAt
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hD (convex_Icc t t')
    (Set.left_mem_Icc.2 htt) (Set.right_mem_Icc.2 htt)
  have hFt : F t = Y t := by simp [hF]
  have hFt' : F t' = Y t' - (t' - t) • U t := rfl
  rw [hFt, hFt', Real.norm_eq_abs, abs_of_nonneg (by linarith)] at key
  rw [show Y t' - Y t - (t' - t) • U t = Y t' - (t' - t) • U t - Y t by abel]
  exact key

/-- Short times (auxiliary): for `t₀ ∈ [a, b]`, `0 ≤ s ≤ H`, `t₀ + s ≤ b`,
`|U(t₀ + s) - U(t₀)| ≤ 2Aη` and `|Y(t₀ + s) - Y(t₀) - s U(t₀)| ≤ 2 A H η`. -/
theorem cylKin_short {Y U : ℝ → Pos} {a b η A ε H d : ℝ} (hP : KinPair Y U a b η A)
    (hS : KinScales ε η H d) (hA : 0 ≤ A) {t₀ s : ℝ} (ht₀ : a ≤ t₀) (hs0 : 0 ≤ s) (hsH : s ≤ H)
    (hsb : t₀ + s ≤ b) :
    ‖U (t₀ + s) - U t₀‖ ≤ 2 * A * η ∧ ‖Y (t₀ + s) - (Y t₀ + s • U t₀)‖ ≤ 2 * A * H * η := by
  have hHη := hS.step_le
  have hvar : ∀ r ∈ Set.Icc t₀ (t₀ + s), ‖U r - U t₀‖ ≤ 2 * A * η := by
    intro r hr
    have h1 := hP.var r ⟨by linarith [hr.1], by linarith [hr.2]⟩ t₀ ⟨ht₀, by linarith⟩
    have h2 : |r - t₀| ≤ η := by
      rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
    calc ‖U r - U t₀‖ ≤ A * (η + |r - t₀|) := h1
      _ ≤ A * (η + η) := by gcongr
      _ = 2 * A * η := by ring
  refine ⟨hvar _ ⟨by linarith, le_rfl⟩, ?_⟩
  have key := cylKin_pos hP.deriv (by linarith : t₀ ≤ t₀ + s) hvar
  rw [show t₀ + s - t₀ = s by ring] at key
  rw [show Y (t₀ + s) - (Y t₀ + s • U t₀) = Y (t₀ + s) - Y t₀ - s • U t₀ by abel]
  calc _ ≤ 2 * A * η * s := key
    _ ≤ 2 * A * η * H := by gcongr; nlinarith [hS.eta_pos]
    _ = 2 * A * H * η := by ring

/-! ### (a) A lower test gives a visit -/

/-- **(a) Each lower test gives an actual visit at its predicted time** (rev3 L2073; B.6.3): if the
lower test holds at a start `t₀` (subinterval `[t₀, t₀ + l] ⊆ [a, b]`, `l ≤ H`) and `C₂ ≥ 2A`, then
at `τ = t₀ + s_*` the relative position is `y + s_* u + e`, `|e| ≤ 2AHη`, and `|Y(τ)| ≤ ε`. -/
theorem cylKin_lower_visit {Y U : ℝ → Pos} {a b η A ε H d C₁ C₂ : ℝ} (hP : KinPair Y U a b η A)
    (hS : KinScales ε η H d) (hA : 0 ≤ A) (hC₂ : 2 * A ≤ C₂) {t₀ l : ℝ} (ht₀ : a ≤ t₀)
    (hlH : l ≤ H) (htl : t₀ + l ≤ b) (hlow : kinLower C₁ C₂ H η ε l (Y t₀) (U t₀)) :
    t₀ + kinS (Y t₀) (U t₀) ∈ Set.Icc t₀ (t₀ + l) ∧
    ‖Y (t₀ + kinS (Y t₀) (U t₀)) - (Y t₀ + kinS (Y t₀) (U t₀) • U t₀)‖ ≤ 2 * A * H * η ∧
    ‖Y (t₀ + kinS (Y t₀) (U t₀))‖ ≤ ε := by
  obtain ⟨-, hperp, hs1, hs2⟩ := hlow
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hB := kinB_nonneg hC₂0 hS.step_pos.le hS.eta_pos.le hS.eps_pos.le (U t₀)
  set s := kinS (Y t₀) (U t₀) with hs
  have hs0 : 0 ≤ s := by linarith
  have hsl : s ≤ l := by linarith
  obtain ⟨-, hpos⟩ := cylKin_short hP hS hA ht₀ hs0 (by linarith) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, hpos, ?_⟩
  have hHη : 0 ≤ H * η := mul_nonneg hS.step_pos.le hS.eta_pos.le
  have hm : 2 * A * (H * η) ≤ C₂ * (H * η) := mul_le_mul_of_nonneg_right hC₂ hHη
  calc ‖Y (t₀ + s)‖ ≤ ‖Y t₀ + s • U t₀‖ + ‖Y (t₀ + s) - (Y t₀ + s • U t₀)‖ := norm_le_insert' _ _
    _ ≤ (ε - C₂ * H * η) + 2 * A * H * η := add_le_add hperp hpos
    _ ≤ ε := by linarith

/-! ### (b) No repetition -/

/-- **(b) No repetition** (rev3 L2074-2087; B.6.3): the lower test cannot hold at two starts
`t₀ < t₁` (`t₀ + l ≤ t₁`, both subintervals in `I`), when `C₁ ≥ 12A + 7` and `C₂ ≥ 12A + 1`.

Proof: the predicted visits `τ = t₀ + s_*`, `τ' = t₁ + s_*'` have `|Y| ≤ ε` and `τ' - τ ≥ b(u)`
(shortening). On `[τ, τ']` the velocity stays within `|u|/2` of `u` (`KinPair.long`, `C₁` large),
so `Y·u` grows at rate `≥ |u|²/2`: first `τ' - τ ≤ 4ε/|u| ≤ η`, hence `|u - u'| ≤ 3Aη`; then by
orthogonality at both predicted visits `|Y(τ)·u|, |Y(τ')·u| ≲ A(Hη|u| + εη)`, so
`τ' - τ ≤ 12A (Hη + εη/|u|)/|u| < b(u)`, a contradiction. -/
theorem cylKin_no_repeat {Y U : ℝ → Pos} {a b η A ε H d C₁ C₂ : ℝ} (hP : KinPair Y U a b η A)
    (hS : KinScales ε η H d) (hA : 0 ≤ A) (hC₁ : 12 * A + 7 ≤ C₁) (hC₂ : 12 * A + 1 ≤ C₂)
    {t₀ l t₁ l' : ℝ} (ht₀ : a ≤ t₀) (hlH : l ≤ H) (h01 : t₀ + l ≤ t₁) (hl'H : l' ≤ H)
    (ht₁ : t₁ + l' ≤ b) (hlow0 : kinLower C₁ C₂ H η ε l (Y t₀) (U t₀))
    (hlow1 : kinLower C₁ C₂ H η ε l' (Y t₁) (U t₁)) : False := by
  have hε := hS.eps_pos
  have hη := hS.eta_pos
  have hH := hS.step_pos
  have hεη : ε ≤ η := hS.eps_le.trans (by nlinarith [hS.eta_le])
  have hHη := hS.step_le
  have hC₂' : 2 * A ≤ C₂ := by linarith
  -- the two predicted visits
  have hC₂0 : (0 : ℝ) ≤ C₂ := by linarith
  have hb1 := kinB_nonneg hC₂0 hH.le hη.le hε.le (U t₁)
  have hb0 := kinB_nonneg hC₂0 hH.le hη.le hε.le (U t₀)
  have hl'0 : 0 ≤ l' := by linarith [hlow1.2.2.1, hlow1.2.2.2]
  have hl0 : 0 ≤ l := by linarith [hlow0.2.2.1, hlow0.2.2.2]
  have htlb : t₀ + l ≤ b := by linarith
  have hv0 := cylKin_lower_visit hP hS hA hC₂' ht₀ hlH htlb hlow0
  have ht₁a : a ≤ t₁ := by linarith
  have hv1 := cylKin_lower_visit hP hS hA hC₂' ht₁a hl'H ht₁ hlow1
  set y := Y t₀ with hy
  set u := U t₀ with hu
  set y' := Y t₁ with hy'
  set u' := U t₁ with hu'
  set s := kinS y u with hs
  set s' := kinS y' u' with hs'
  set B := kinB C₂ H η ε u with hBdef
  set B' := kinB C₂ H η ε u' with hB'def
  obtain ⟨hu1, -, hsB, hsl⟩ := hlow0
  obtain ⟨hu1', -, hsB', hsl'⟩ := hlow1
  have hB0 : 0 ≤ B := kinB_nonneg (by linarith) hH.le hη.le hε.le u
  have hB'0 : 0 ≤ B' := kinB_nonneg (by linarith) hH.le hη.le hε.le u'
  have hC₁η : 0 < C₁ * η := mul_pos (by linarith) hη
  have hun : 0 < ‖u‖ := lt_of_lt_of_le hC₁η hu1
  have hu0 : u ≠ 0 := norm_pos_iff.1 hun
  have hun' : 0 < ‖u'‖ := lt_of_lt_of_le hC₁η hu1'
  have hu0' : u' ≠ 0 := norm_pos_iff.1 hun'
  set τ := t₀ + s with hτ
  set τ' := t₁ + s' with hτ'
  obtain ⟨⟨hτ0, hτl⟩, he, hYτ⟩ := hv0
  obtain ⟨⟨hτ1, hτl'⟩, he', hYτ'⟩ := hv1
  -- the time gap is at least `b(u)`
  have hgap : B ≤ τ' - τ := by linarith
  have hBpos : 0 < B := by
    rw [hBdef]; unfold kinB
    have : 0 < H * η + ε * η / ‖u‖ := by positivity
    have : 0 < C₂ := by linarith
    positivity
  have hττ' : τ < τ' := by linarith
  have hτI : τ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hτ'I : τ' ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  -- the velocity near `u` on `[τ, τ']`
  have hUτ : ‖U τ - u‖ ≤ 2 * A * η :=
    (cylKin_short hP hS hA ht₀ (by linarith) (by linarith) (by linarith)).1
  have hnear : ∀ r ∈ Set.Icc τ τ', ‖U r - u‖ ≤ ‖u‖ / 2 := by
    intro r hr
    have hrI : r ∈ Set.Icc a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 := hP.long r hrI τ hτI
    have h2 : ‖U τ‖ ≤ ‖u‖ + 2 * A * η := by
      have := norm_le_insert' (U τ) u
      rw [norm_sub_rev] at hUτ
      linarith [norm_sub_rev (U τ) u]
    have h3 : (12 * A + 7) * η ≤ C₁ * η := mul_le_mul_of_nonneg_right hC₁ hη.le
    have h4 : ‖U r - U τ‖ ≤ A * η + ε / 2 + (‖u‖ + 2 * A * η) / 8 := by
      have := norm_nonneg (U τ)
      linarith [norm_nonneg (Y τ)]
    calc ‖U r - u‖ ≤ ‖U r - U τ‖ + ‖U τ - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (A * η + ε / 2 + (‖u‖ + 2 * A * η) / 8) + 2 * A * η := add_le_add h4 hUτ
      _ ≤ ‖u‖ / 2 := by linarith
  have hproj : ∀ r ∈ Set.Icc τ τ', ‖u‖ ^ 2 / 2 ≤ inner ℝ (U r) u := by
    intro r hr
    have h1 := hnear r hr
    have h2 : |inner ℝ (U r - u) u| ≤ ‖U r - u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h3 : inner ℝ (U r) u = ‖u‖ ^ 2 + inner ℝ (U r - u) u := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    rw [h3]
    have := neg_abs_le (inner ℝ (U r - u) u)
    have h4 : ‖U r - u‖ * ‖u‖ ≤ ‖u‖ / 2 * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h5 : ‖u‖ / 2 * ‖u‖ = ‖u‖ ^ 2 / 2 := by ring
    linarith
  -- mean value theorem for `F = Y·u`
  have hF : ∀ r, HasDerivAt (fun r => inner ℝ (Y r) u) (inner ℝ (U r) u) r := by
    intro r
    have := (hP.deriv r).inner ℝ (hasDerivAt_const r u)
    simpa using this
  obtain ⟨c, hc, hcF⟩ := exists_hasDerivAt_eq_slope (fun r => inner ℝ (Y r) u)
    (fun r => inner ℝ (U r) u) hττ'
    (fun r _ => (hF r).continuousAt.continuousWithinAt) (fun r _ => hF r)
  have hFinc : (τ' - τ) * (‖u‖ ^ 2 / 2) ≤ inner ℝ (Y τ') u - inner ℝ (Y τ) u := by
    have h1 := hproj c ⟨hc.1.le, hc.2.le⟩
    have h2 : inner ℝ (Y τ') u - inner ℝ (Y τ) u = (τ' - τ) * inner ℝ (U c) u := by
      rw [hcF]; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  -- crude bounds: `τ' - τ ≤ η`
  have hYu : ∀ r, |inner ℝ (Y r) u| ≤ ‖Y r‖ * ‖u‖ := fun r => abs_real_inner_le_norm _ _
  have hshort : τ' - τ ≤ η := by
    have h1 := hYu τ; have h2 := hYu τ'
    have h3 : inner ℝ (Y τ') u - inner ℝ (Y τ) u ≤ 2 * ε * ‖u‖ := by
      have := le_abs_self (inner ℝ (Y τ') u)
      have := neg_abs_le (inner ℝ (Y τ) u)
      have a1 : ‖Y τ'‖ * ‖u‖ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right hYτ' (norm_nonneg _)
      have a2 : ‖Y τ‖ * ‖u‖ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right hYτ (norm_nonneg _)
      linarith
    have h4 : (τ' - τ) * ‖u‖ ≤ 4 * ε := by
      have : (τ' - τ) * (‖u‖ ^ 2 / 2) ≤ 2 * ε * ‖u‖ := hFinc.trans h3
      have h5 : (τ' - τ) * ‖u‖ * ‖u‖ ≤ 4 * ε * ‖u‖ := by
        have e : (τ' - τ) * ‖u‖ * ‖u‖ = 2 * ((τ' - τ) * (‖u‖ ^ 2 / 2)) := by ring
        linarith
      exact le_of_mul_le_mul_right h5 hun
    have h6 : (τ' - τ) * (C₁ * η) ≤ 4 * η ^ 2 := by
      calc (τ' - τ) * (C₁ * η) ≤ (τ' - τ) * ‖u‖ := by gcongr
        _ ≤ 4 * ε := h4
        _ ≤ 4 * η ^ 2 := by linarith [hS.eps_le]
    have h7 : (τ' - τ) * (4 * η) ≤ 4 * η ^ 2 := by
      calc (τ' - τ) * (4 * η) ≤ (τ' - τ) * (C₁ * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hη.le)
              (by linarith)
        _ ≤ _ := h6
    have h8 : (τ' - τ) * η ≤ η * η := by
      have e1 : (τ' - τ) * (4 * η) = 4 * ((τ' - τ) * η) := by ring
      have e2 : 4 * η ^ 2 = 4 * (η * η) := by ring
      linarith
    exact le_of_mul_le_mul_right h8 hη
  -- `|u - u'| ≤ 3Aη`
  have hdu : ‖u' - u‖ ≤ 3 * A * η := by
    have h1 := hP.var t₁ ⟨ht₁a, by linarith⟩ t₀ ⟨ht₀, by linarith⟩
    have h2 : |t₁ - t₀| ≤ 2 * η := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc ‖u' - u‖ ≤ A * (η + |t₁ - t₀|) := h1
      _ ≤ A * (η + 2 * η) := by gcongr
      _ = 3 * A * η := by ring
  have hu'le : ‖u'‖ ≤ 2 * ‖u‖ := by
    have := norm_le_insert' u' u
    have h1 : 3 * A * η ≤ C₁ * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith
  -- orthogonality at both visits
  have hFτ : |inner ℝ (Y τ) u| ≤ 2 * A * H * η * ‖u‖ := by
    have h0 := kinS_orth (y := y) hu0
    have e : inner ℝ (Y τ) u = inner ℝ (Y τ - (y + s • u)) u := by
      rw [inner_sub_left, h0, sub_zero]
    rw [e]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr)
  have hFτ' : |inner ℝ (Y τ') u| ≤ 4 * A * H * η * ‖u‖ + 3 * A * ε * η := by
    have h0 := kinS_orth (y := y') hu0'
    have e : inner ℝ (Y τ') u = inner ℝ (Y τ' - (y' + s' • u')) u' - inner ℝ (Y τ') (u' - u) := by
      rw [inner_sub_left, h0, sub_zero, inner_sub_right]; ring
    rw [e]
    have h1 : |inner ℝ (Y τ' - (y' + s' • u')) u'| ≤ 2 * A * H * η * ‖u'‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h2 : |inner ℝ (Y τ') (u' - u)| ≤ ε * (3 * A * η) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have hAHη : 0 ≤ 2 * A * H * η := by positivity
    calc _ ≤ |inner ℝ (Y τ' - (y' + s' • u')) u'| + |inner ℝ (Y τ') (u' - u)| := abs_sub _ _
      _ ≤ 2 * A * H * η * ‖u'‖ + ε * (3 * A * η) := add_le_add h1 h2
      _ ≤ 2 * A * H * η * (2 * ‖u‖) + ε * (3 * A * η) := by gcongr
      _ = _ := by ring
  -- conclusion
  have hfin : (τ' - τ) * ‖u‖ ^ 2 ≤ 12 * A * (H * η * ‖u‖ + ε * η) := by
    have := le_abs_self (inner ℝ (Y τ') u)
    have := neg_abs_le (inner ℝ (Y τ) u)
    have h0 : 0 ≤ A * ε * η := by positivity
    have e : (τ' - τ) * ‖u‖ ^ 2 = 2 * ((τ' - τ) * (‖u‖ ^ 2 / 2)) := by ring
    linarith
  have hBu : B * ‖u‖ ^ 2 = C₂ * (H * η * ‖u‖ + ε * η) := by
    rw [hBdef]; unfold kinB; field_simp
  have hpos : 0 < H * η * ‖u‖ + ε * η := by positivity
  have hlt : (τ' - τ) * ‖u‖ ^ 2 < B * ‖u‖ ^ 2 := by
    rw [hBu]
    have : 12 * A * (H * η * ‖u‖ + ε * η) < C₂ * (H * η * ‖u‖ + ε * η) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith
  have : τ' - τ < B := lt_of_mul_lt_mul_right hlt (by positivity)
  linarith

/-! ### (c) An encounter forces a test -/

/-- At an interior minimum of `|Y|` on `[a, b]`, `Y ⊥ Y' = U` (auxiliary; rev3 L2063). -/
theorem cylKin_min_orth {Y U : ℝ → Pos} (hY : ∀ t, HasDerivAt Y (U t) t) {a b τ : ℝ}
    (hτ : τ ∈ Set.Ioo a b) (hmin : IsMinOn (fun t => ‖Y t‖) (Set.Icc a b) τ) :
    inner ℝ (Y τ) (U τ) = 0 := by
  have hmin2 : IsMinOn (fun t => ‖Y t‖ ^ 2) (Set.Icc a b) τ := by
    rw [isMinOn_iff] at hmin ⊢
    intro t ht
    have := hmin t ht
    have h0 := norm_nonneg (Y τ)
    exact pow_le_pow_left₀ h0 this 2
  have hloc := hmin2.isLocalMin (Icc_mem_nhds hτ.1 hτ.2)
  have := hloc.hasDerivAt_eq_zero ((hY τ).norm_sq)
  linarith

/-- The subinterval containing a time `τ ∈ [a, b)` (auxiliary): `k = ⌊(τ - a)/H⌋` satisfies
`k < ⌈(b - a)/H⌉`, `a + kH ≤ τ` and `τ - (a + kH) ≤ min(H, b - (a + kH))`. -/
theorem cylKin_index {a b H τ : ℝ} (hH : 0 < H) (hτa : a ≤ τ) (hτb : τ < b) :
    ∃ k < ⌈(b - a) / H⌉₊, a + k * H ≤ τ ∧ τ - (a + k * H) ≤ min H (b - (a + k * H)) := by
  have h0 : 0 ≤ (τ - a) / H := div_nonneg (by linarith) hH.le
  refine ⟨⌊(τ - a) / H⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.lt_ceil]
    calc (⌊(τ - a) / H⌋₊ : ℝ) ≤ (τ - a) / H := Nat.floor_le h0
      _ < (b - a) / H := div_lt_div_of_pos_right (by linarith) hH
  · have := Nat.floor_le h0
    rw [le_div_iff₀ hH] at this
    linarith
  · have := Nat.lt_floor_add_one ((τ - a) / H)
    rw [div_lt_iff₀ hH] at this
    exact le_min (by linarith) (by linarith)

/-- `b(u) |u|² = C₂ (H η |u| + ε η)` (auxiliary). -/
theorem kinB_mul_sq {C₂ H η ε : ℝ} {u : Pos} (hu : u ≠ 0) :
    kinB C₂ H η ε u * ‖u‖ ^ 2 = C₂ * (H * η * ‖u‖ + ε * η) := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  unfold kinB
  field_simp

/-- The test at the start of the subinterval of a minimum (rev3 L2060-2067; B.6.3): if
`τ ∈ [t₀, t₀ + l]`, `|Y(τ)| ≤ ε` and `Y(τ) ⊥ U(τ)`, then at `t₀` either the upper test holds
(`|u| ≥ C₁η`: `|s - s_*| ≤ b(u)` by orthogonality up to the errors `2AHη`, `2Aη`) or the slow
test `|y| ≤ C₃ ε`, `|u| < C₁ η` holds. -/
theorem cylKin_min_test {Y U : ℝ → Pos} {a b η A ε H d C₁ C₂ C₃ : ℝ} (hP : KinPair Y U a b η A)
    (hS : KinScales ε η H d) (hA : 0 ≤ A) (hC₁ : 0 < C₁) (hC₂ : 2 * A ≤ C₂)
    (hC₃ : 1 + C₁ + 2 * A ≤ C₃) {t₀ l τ : ℝ} (ht₀ : a ≤ t₀) (hlH : l ≤ H) (htl : t₀ + l ≤ b)
    (hτ0 : t₀ ≤ τ) (hτl : τ - t₀ ≤ l) (hYτ : ‖Y τ‖ ≤ ε) (horth : inner ℝ (Y τ) (U τ) = 0) :
    kinUpper C₁ C₂ H η ε l (Y t₀) (U t₀) ∨ (‖Y t₀‖ ≤ C₃ * ε ∧ ‖U t₀‖ < C₁ * η) := by
  have hε := hS.eps_pos
  have hη := hS.eta_pos
  have hH := hS.step_pos
  have hHη0 : 0 ≤ H * η := by positivity
  set s := τ - t₀ with hs
  have hτs : τ = t₀ + s := by rw [hs]; ring
  rw [hτs] at hYτ horth
  obtain ⟨hU, hpos⟩ := cylKin_short hP hS hA ht₀ (by linarith) (by linarith) (by linarith)
    (s := s)
  set y := Y t₀ with hy
  set u := U t₀ with hu
  set e := Y (t₀ + s) - (y + s • u) with he
  have hye : y + s • u = Y (t₀ + s) - e := by rw [he]; abel
  by_cases hslow : ‖u‖ < C₁ * η
  · right
    refine ⟨?_, hslow⟩
    have e1 : y = Y (t₀ + s) - s • u - e := by rw [he]; abel
    have h1 : ‖s • u‖ ≤ H * (C₁ * η) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) hslow.le (norm_nonneg _) hH.le
    have h2 : ‖y‖ ≤ ‖Y (t₀ + s)‖ + ‖s • u‖ + ‖e‖ := by
      rw [e1]
      exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (Y (t₀ + s)) (s • u)])
    have h3 : (C₁ + 2 * A) * (H * η) ≤ (C₁ + 2 * A) * ε := by
      rw [hS.step_eta]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hε.le hS.d_le) (by linarith)
    have h4 : (1 + C₁ + 2 * A) * ε ≤ C₃ * ε := mul_le_mul_of_nonneg_right hC₃ hε.le
    nlinarith
  · left
    have hu1 : C₁ * η ≤ ‖u‖ := le_of_not_gt hslow
    have hun : 0 < ‖u‖ := lt_of_lt_of_le (mul_pos hC₁ hη) hu1
    have hu0 : u ≠ 0 := norm_pos_iff.1 hun
    -- `|s - s_*| ≤ b(u)`
    have hin : inner ℝ (y + s • u) u =
        -inner ℝ (Y (t₀ + s)) (U (t₀ + s) - u) - inner ℝ e u := by
      rw [hye, inner_sub_left, inner_sub_right, horth]; ring
    have hinb : |inner ℝ (y + s • u) u| ≤ ε * (2 * A * η) + 2 * A * H * η * ‖u‖ := by
      rw [hin]
      have h1 : |inner ℝ (Y (t₀ + s)) (U (t₀ + s) - u)| ≤ ε * (2 * A * η) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hYτ hU (norm_nonneg _) hε.le)
      have h2 : |inner ℝ e u| ≤ 2 * A * H * η * ‖u‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hpos (norm_nonneg _))
      calc _ = |-(inner ℝ (Y (t₀ + s)) (U (t₀ + s) - u) + inner ℝ e u)| := by ring_nf
        _ = |inner ℝ (Y (t₀ + s)) (U (t₀ + s) - u) + inner ℝ e u| := abs_neg _
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hkey : |s - kinS y u| ≤ kinB C₂ H η ε u := by
      have hsq : 0 < ‖u‖ ^ 2 := by positivity
      rw [kinS_sub hu0, abs_div, abs_of_pos hsq, div_le_iff₀ hsq, kinB_mul_sq hu0]
      have h1 : 2 * A * (ε * η) ≤ C₂ * (ε * η) := mul_le_mul_of_nonneg_right hC₂ (by positivity)
      have h2 : 2 * A * (H * η * ‖u‖) ≤ C₂ * (H * η * ‖u‖) :=
        mul_le_mul_of_nonneg_right hC₂ (by positivity)
      nlinarith
    have hB0 : 0 ≤ kinB C₂ H η ε u := (abs_nonneg _).trans hkey
    rw [abs_le] at hkey
    refine ⟨hu1, ?_, by linarith, by linarith⟩
    have h1 : ‖y + s • u‖ ≤ ε + 2 * A * H * η := by
      rw [hye]
      exact (norm_sub_le _ _).trans (add_le_add hYτ hpos)
    have h2 : 2 * A * (H * η) ≤ C₂ * (H * η) := mul_le_mul_of_nonneg_right hC₂ hHη0
    calc ‖y + kinS y u • u‖ ≤ ‖y + s • u‖ := kinS_norm_le hu0 s
      _ ≤ ε + 2 * A * H * η := h1
      _ ≤ ε + C₂ * H * η := by linarith

/-- **(c) An encounter forces a test** (rev3 L2060-2067; B.6.3): if `|Y(t)| ≤ ε` for some
`t ∈ [a, b]`, take a time `τ` of minimum separation in `[a, b]`; at an endpoint the endpoint test
holds, at an interior minimum the upper or the slow test holds at the start of the subinterval
containing `τ` (`cylKin_min_orth`, `cylKin_index`, `cylKin_min_test`). -/
theorem cylKin_encounter {Y U : ℝ → Pos} {a b η A ε H d C₁ C₂ C₃ : ℝ} (hP : KinPair Y U a b η A)
    (hS : KinScales ε η H d) (hA : 0 ≤ A) (hC₁ : 0 < C₁) (hC₂ : 2 * A ≤ C₂)
    (hC₃ : 1 + C₁ + 2 * A ≤ C₃) (henc : ∃ t ∈ Set.Icc a b, ‖Y t‖ ≤ ε) :
    (∃ k < ⌈(b - a) / H⌉₊, kinUpper C₁ C₂ H η ε (min H (b - (a + k * H)))
        (Y (a + k * H)) (U (a + k * H))) ∨
      ‖Y a‖ ≤ ε ∨ ‖Y b‖ ≤ ε ∨
      (∃ k < ⌈(b - a) / H⌉₊, ‖Y (a + k * H)‖ ≤ C₃ * ε ∧ ‖U (a + k * H)‖ < C₁ * η) := by
  obtain ⟨t₁, ht₁, hYt₁⟩ := henc
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (hP.deriv t).continuousAt
  obtain ⟨τ, hτ, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, ht₁⟩ hYc.norm.continuousOn
  have hYτ : ‖Y τ‖ ≤ ε := (isMinOn_iff.1 hmin t₁ ht₁).trans hYt₁
  rcases eq_or_lt_of_le hτ.1 with h | h
  · right; left; rw [h]; exact hYτ
  rcases eq_or_lt_of_le hτ.2 with h' | h'
  · right; right; left; rw [← h']; exact hYτ
  have horth := cylKin_min_orth hP.deriv ⟨h, h'⟩ hmin
  have hH := hS.step_pos
  obtain ⟨k, hk, hk1, hk2⟩ := cylKin_index hH hτ.1 h'
  have hka : a ≤ a + k * H := by
    have : (0 : ℝ) ≤ k * H := by positivity
    linarith
  rcases cylKin_min_test hP hS hA hC₁ hC₂ hC₃ (t₀ := a + k * H) (l := min H (b - (a + k * H)))
      (τ := τ) hka (min_le_left _ _) (by linarith [min_le_right H (b - (a + k * H))]) hk1 hk2
      hYτ horth with hu | hsl
  · left; exact ⟨k, hk, hu⟩
  · right; right; right; exact ⟨k, hk, hsl⟩

/-! ### The comparison with the reference pair -/

/-- **The reference pair over `I`** (rev3 L2074-2078; B.6.3): if `Δ' = u`, `u' = w` with
`|w| ≤ G |Δ|` on `[a, b]`, `b - a ≤ 2h` and `4 G h² ≤ 1/2`, then for `t, τ ∈ [a, b]`
`|u(t) - u(τ)| ≤ 4 h G (|Δ(τ)| + 2 h |u(τ)|)`.

Proof: let `M = max_{[a,b]} |u - u(τ)|`; then `|Δ| ≤ |Δ(τ)| + 2h (|u(τ)| + M)` on `[a, b]`, so
`M ≤ 2hG (|Δ(τ)| + 2h|u(τ)|) + 4Gh² M ≤ … + M/2` by the mean value inequality. -/
theorem cylKin_refpair {Δ u w : ℝ → Pos} {a b G h : ℝ} (hΔ : ∀ r, HasDerivAt Δ (u r) r)
    (hu : ∀ r, HasDerivAt u (w r) r) (hw : ∀ r ∈ Set.Icc a b, ‖w r‖ ≤ G * ‖Δ r‖) (hG : 0 ≤ G)
    (hh : 0 ≤ h) (hab : b - a ≤ 2 * h) (hGh : 4 * G * h ^ 2 ≤ 1 / 2) {τ : ℝ}
    (hτ : τ ∈ Set.Icc a b) :
    ∀ t ∈ Set.Icc a b, ‖u t - u τ‖ ≤ 4 * h * G * (‖Δ τ‖ + 2 * h * ‖u τ‖) := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ, hτ⟩
    ((huc.sub continuous_const).norm.continuousOn (s := Set.Icc a b))
  have hM' : ∀ r ∈ Set.Icc a b, ‖u r - u τ‖ ≤ ‖u r₀ - u τ‖ := fun r hr => isMaxOn_iff.1 hmax r hr
  set M := ‖u r₀ - u τ‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hdist : ∀ r ∈ Set.Icc a b, ‖r - τ‖ ≤ 2 * h := by
    intro r hr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr.1, hr.2, hτ.1, hτ.2]
  have hub : ∀ r ∈ Set.Icc a b, ‖u r‖ ≤ ‖u τ‖ + M := fun r hr => by
    have := norm_le_insert' (u r) (u τ)
    linarith [hM' r hr]
  have hum : 0 ≤ ‖u τ‖ + M := add_nonneg (norm_nonneg _) hM0
  have hΔb : ∀ r ∈ Set.Icc a b, ‖Δ r‖ ≤ ‖Δ τ‖ + 2 * h * (‖u τ‖ + M) := by
    intro r hr
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Δ) (f' := u)
      (fun x _ => (hΔ x).hasDerivWithinAt) hub (convex_Icc a b) hτ hr
    have h3 : (‖u τ‖ + M) * ‖r - τ‖ ≤ (‖u τ‖ + M) * (2 * h) :=
      mul_le_mul_of_nonneg_left (hdist r hr) hum
    have := norm_le_insert' (Δ r) (Δ τ)
    linarith
  have hwb : ∀ r ∈ Set.Icc a b, ‖w r‖ ≤ G * (‖Δ τ‖ + 2 * h * (‖u τ‖ + M)) := fun r hr =>
    (hw r hr).trans (mul_le_mul_of_nonneg_left (hΔb r hr) hG)
  have hB0 : 0 ≤ G * (‖Δ τ‖ + 2 * h * (‖u τ‖ + M)) := by positivity
  have hM2 : M ≤ G * (‖Δ τ‖ + 2 * h * (‖u τ‖ + M)) * (2 * h) := by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := w)
      (fun x _ => (hu x).hasDerivWithinAt) hwb (convex_Icc a b) hτ hr₀
    exact h1.trans (mul_le_mul_of_nonneg_left (hdist r₀ hr₀) hB0)
  have key : M ≤ 4 * h * G * (‖Δ τ‖ + 2 * h * ‖u τ‖) := by
    have e : G * (‖Δ τ‖ + 2 * h * (‖u τ‖ + M)) * (2 * h) =
        2 * h * G * (‖Δ τ‖ + 2 * h * ‖u τ‖) + (4 * G * h ^ 2) * M := by ring
    have h1 : (4 * G * h ^ 2) * M ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hGh hM0
    linarith
  intro t ht
  exact (hM' t ht).trans key

/-- The reference velocity is `C_E`-Lipschitz on `[0, T]` when `|E| ≤ C_E` on `[-1, T+1]`
(auxiliary; "boundedness of the reference field"). -/
theorem cylKin_ref_vel {ω T : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {CE : ℝ}
    (hCE : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ CE) (z : Phase) {t t' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (ht' : t' ∈ Set.Icc (0 : ℝ) T) :
    ‖(φ t 0 z).2 - (φ t' 0 z).2‖ ≤ CE * |t - t'| := by
  have hd : ∀ r ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt (fun r => (φ r 0 z).2)
      (selfField ω f r (φ r 0 z).1) (Set.Icc (0 : ℝ) T) r := fun r _ =>
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt _
      (hφ.deriv 0 z r)).hasDerivWithinAt
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖selfField ω f r (φ r 0 z).1‖ ≤ CE := fun r hr =>
    hCE r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 T) ht' ht
  rwa [Real.norm_eq_abs] at this

/-- **`KinPair` for a pair of particles on `eq:max`** (rev3 L2050-2053, L2074-2078; B.6.3): on the
event `|Z_i(t) - Z̄_i(t)| ≤ C_s η` (`t ∈ [0, T]`), with `|E| ≤ C_E`, `|∇E| ≤ G` and
`4 h₀ G ≤ 1/2`, `8 G h₀² ≤ 1/8`, the relative motion of particles `i, j` on `[a, b] ⊆ [0, T]`,
`b - a ≤ 2h₀`, satisfies `KinPair` with `A = 6 C_s + 2|C_E| + 1`.

Proof: `|U - ū| ≤ 2 C_s η`, `|Y - Δ| ≤ 2 C_s η` for the reference pair `(Δ, ū)`; `ū` is
`2|C_E|`-Lipschitz (`cylKin_ref_vel`), and over `I` `cylKin_refpair` applies with
`|E(x̄_i) - E(x̄_j)| ≤ G |Δ|`. -/
theorem cylKin_instance {ω T β c : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hsol : LongSolution ω T β c fin f φ) {CE : ℝ}
    (hCE : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ CE)
    {G h₀ : ℝ} (hG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G)
    (hG0 : 0 ≤ G) (hh₀ : 0 ≤ h₀) (hGh1 : 4 * h₀ * G ≤ 1 / 2) (hGh2 : 8 * G * h₀ ^ 2 ≤ 1 / 8)
    {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ)
    {Z₀ : Config N} {η Cs : ℝ} (hη : 0 ≤ η) (hCs : 0 ≤ Cs)
    (hmax : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * η)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hlen : b - a ≤ 2 * h₀) (i j : Fin N) :
    KinPair (fun t => (Φ t Z₀ i).1 - (Φ t Z₀ j).1) (fun t => (Φ t Z₀ i).2 - (Φ t Z₀ j).2) a b η
      (6 * Cs + 2 * |CE| + 1) := by
  have hφ := hsol.characteristic
  have dfst : ∀ {g : ℝ → Phase} {g' : Phase} {t : ℝ}, HasDerivAt g g' t →
      HasDerivAt (fun s => (g s).1) g'.1 t := fun h =>
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt _ h
  have dsnd : ∀ {g : ℝ → Phase} {g' : Phase} {t : ℝ}, HasDerivAt g g' t →
      HasDerivAt (fun s => (g s).2) g'.2 t := fun h =>
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt _ h
  have hX : ∀ k : Fin N, ∀ t, HasDerivAt (fun s => (Φ s Z₀ k).1) (Φ t Z₀ k).2 t := fun k t =>
    dfst (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) k)
  have hIab : ∀ t ∈ Set.Icc a b, t ∈ Set.Icc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the reference pair
  set xb : Fin N → ℝ → Pos := fun k r => (φ r 0 (Z₀ k)).1 with hxb
  set vb : Fin N → ℝ → Pos := fun k r => (φ r 0 (Z₀ k)).2 with hvb
  have hdist : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(Φ t Z₀ k).1 - xb k t‖ ≤ Cs * η ∧ ‖(Φ t Z₀ k).2 - vb k t‖ ≤ Cs * η := by
    intro k t ht
    have h := hmax k t ht
    unfold phaseDist at h
    have h1 := norm_nonneg ((Φ t Z₀ k).1 - (φ t 0 (Z₀ k)).1)
    have h2 := norm_nonneg ((Φ t Z₀ k).2 - (φ t 0 (Z₀ k)).2)
    exact ⟨by simp only [hxb]; linarith, by simp only [hvb]; linarith⟩
  have hUu : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t)‖ ≤
      2 * Cs * η := by
    intro t ht
    have e : ((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t) =
        ((Φ t Z₀ i).2 - vb i t) - ((Φ t Z₀ j).2 - vb j t) := by abel
    rw [e]
    have := (hdist i t ht).2; have := (hdist j t ht).2
    linarith [norm_sub_le ((Φ t Z₀ i).2 - vb i t) ((Φ t Z₀ j).2 - vb j t)]
  have hYD : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖(xb i t - xb j t)‖ ≤
      ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ + 2 * Cs * η := by
    intro t ht
    have e : xb i t - xb j t = ((Φ t Z₀ i).1 - (Φ t Z₀ j).1) - ((Φ t Z₀ i).1 - xb i t) +
        ((Φ t Z₀ j).1 - xb j t) := by abel
    rw [e]
    have := (hdist i t ht).1; have := (hdist j t ht).1
    linarith [norm_add_le (((Φ t Z₀ i).1 - (Φ t Z₀ j).1) - ((Φ t Z₀ i).1 - xb i t))
      ((Φ t Z₀ j).1 - xb j t), norm_sub_le ((Φ t Z₀ i).1 - (Φ t Z₀ j).1)
      ((Φ t Z₀ i).1 - xb i t)]
  have hA : 0 ≤ 2 * |CE| + 1 := by positivity
  refine ⟨fun t => (hX i t).sub (hX j t), ?_, ?_⟩
  · -- short-time variation
    intro t ht t' ht'
    have h1 := hUu t (hIab t ht)
    have h2 := hUu t' (hIab t' ht')
    have h3 : ‖vb i t - vb i t'‖ ≤ CE * |t - t'| :=
      cylKin_ref_vel hφ hCE (Z₀ i) (hIab t ht) (hIab t' ht')
    have h4 : ‖vb j t - vb j t'‖ ≤ CE * |t - t'| :=
      cylKin_ref_vel hφ hCE (Z₀ j) (hIab t ht) (hIab t' ht')
    have hCEa : CE * |t - t'| ≤ |CE| * |t - t'| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    have e : ((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - ((Φ t' Z₀ i).2 - (Φ t' Z₀ j).2) =
        (((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t)) +
          ((vb i t - vb i t') - (vb j t - vb j t')) -
          (((Φ t' Z₀ i).2 - (Φ t' Z₀ j).2) - (vb i t' - vb j t')) := by abel
    show ‖((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - ((Φ t' Z₀ i).2 - (Φ t' Z₀ j).2)‖ ≤ _
    rw [e]
    have n1 := norm_sub_le ((((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t)) +
          ((vb i t - vb i t') - (vb j t - vb j t')))
          (((Φ t' Z₀ i).2 - (Φ t' Z₀ j).2) - (vb i t' - vb j t'))
    have n2 := norm_add_le (((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t))
          ((vb i t - vb i t') - (vb j t - vb j t'))
    have n3 := norm_sub_le (vb i t - vb i t') (vb j t - vb j t')
    have h5 : 0 ≤ Cs * η := by positivity
    have h6 : 0 ≤ (2 * |CE| + 1) * η := by positivity
    have h7 : 0 ≤ (6 * Cs + 1) * |t - t'| := by positivity
    nlinarith
  · -- variation over `I`
    intro t ht τ hτ
    have hw : ∀ r ∈ Set.Icc a b, ‖selfField ω f r (xb i r) - selfField ω f r (xb j r)‖ ≤
        G * ‖xb i r - xb j r‖ := by
      intro r hr
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (f := selfField ω f r) (fun x _ => (hsol.solution.field_differentiable r).differentiableAt)
        (fun x _ => hG r (hIab r hr) x) convex_univ (Set.mem_univ (xb j r)) (Set.mem_univ (xb i r))
      exact this
    have hΔ : ∀ r, HasDerivAt (fun r => xb i r - xb j r) (vb i r - vb j r) r := fun r =>
      (dfst (hφ.deriv 0 (Z₀ i) r)).sub (dfst (hφ.deriv 0 (Z₀ j) r))
    have hu : ∀ r, HasDerivAt (fun r => vb i r - vb j r)
        (selfField ω f r (xb i r) - selfField ω f r (xb j r)) r := fun r =>
      (dsnd (hφ.deriv 0 (Z₀ i) r)).sub (dsnd (hφ.deriv 0 (Z₀ j) r))
    have hGh : 4 * G * h₀ ^ 2 ≤ 1 / 2 := by nlinarith
    have href := cylKin_refpair hΔ hu hw hG0 hh₀ hlen hGh hτ t ht
    have h1 := hUu t (hIab t ht)
    have h2 := hUu τ (hIab τ hτ)
    have h3 := hYD τ (hIab τ hτ)
    have h4 : ‖vb i τ - vb j τ‖ ≤ ‖(Φ τ Z₀ i).2 - (Φ τ Z₀ j).2‖ + 2 * Cs * η := by
      have := norm_le_insert' (vb i τ - vb j τ) ((Φ τ Z₀ i).2 - (Φ τ Z₀ j).2)
      have := norm_sub_rev (vb i τ - vb j τ) ((Φ τ Z₀ i).2 - (Φ τ Z₀ j).2)
      linarith
    have e : ((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - ((Φ τ Z₀ i).2 - (Φ τ Z₀ j).2) =
        (((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t)) +
          ((vb i t - vb j t) - (vb i τ - vb j τ)) -
          (((Φ τ Z₀ i).2 - (Φ τ Z₀ j).2) - (vb i τ - vb j τ)) := by abel
    show ‖((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - ((Φ τ Z₀ i).2 - (Φ τ Z₀ j).2)‖ ≤
      (6 * Cs + 2 * |CE| + 1) * η + ‖(Φ τ Z₀ i).1 - (Φ τ Z₀ j).1‖ / 2 +
        ‖(Φ τ Z₀ i).2 - (Φ τ Z₀ j).2‖ / 8
    rw [e]
    have n1 := norm_sub_le ((((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t)) +
          ((vb i t - vb j t) - (vb i τ - vb j τ)))
          (((Φ τ Z₀ i).2 - (Φ τ Z₀ j).2) - (vb i τ - vb j τ))
    have n2 := norm_add_le (((Φ t Z₀ i).2 - (Φ t Z₀ j).2) - (vb i t - vb j t))
          ((vb i t - vb j t) - (vb i τ - vb j τ))
    have hm1 : 4 * h₀ * G * ‖xb i τ - xb j τ‖ ≤
        1 / 2 * (‖(Φ τ Z₀ i).1 - (Φ τ Z₀ j).1‖ + 2 * Cs * η) :=
      mul_le_mul hGh1 h3 (norm_nonneg _) (by norm_num)
    have hm2 : 8 * G * h₀ ^ 2 * ‖vb i τ - vb j τ‖ ≤
        1 / 8 * (‖(Φ τ Z₀ i).2 - (Φ τ Z₀ j).2‖ + 2 * Cs * η) :=
      mul_le_mul hGh2 h4 (norm_nonneg _) (by norm_num)
    have e2 : 4 * h₀ * G * (‖xb i τ - xb j τ‖ + 2 * h₀ * ‖vb i τ - vb j τ‖) =
        4 * h₀ * G * ‖xb i τ - xb j τ‖ + 8 * G * h₀ ^ 2 * ‖vb i τ - vb j τ‖ := by ring
    have h5 : 0 ≤ (2 * |CE| + 1) * η := by positivity
    have h6 : 0 ≤ Cs * η := by positivity
    linarith

end CoulombCutoff
