import RepulsiveChaos.Final.Main

/-!
# ExampleSplit (blueprint): proof plan for FE6 `example_data_class`  (statements with `sorry`)

Target (`FinalProofs.lean`, FE6): for a classical VP solution `f` (`ω = 1`) with `f 0 = exampleDensity`,
`∃ T pad C c, RepulsiveData T pad C c f`.  Final assembly `example_data_class_of_plan` is PROVED in this file from the plan lemmas.
Choice: `T = 1`, `pad = 1/2` (window `(-1/2, 3/2) ⊂ (-1, 2) ⊂ [-1, 2] = [-1, T_A + 1]`, `T_A = 1`, Part A's interval).
`f` is Part A's global solution itself (FE5); NO short-time restriction, NO Picard iteration: regularity is proved a posteriori.

## The proof in one page
0. Setup (stream D).  `φ` = characteristics (`exists_vlasovCharacteristic`), `f_t = f₀ ∘ φ_{0,t}` (`vpSolution_comp_characteristic`),
   `f₀ = e^{-s}/Z`, `s = √(1+|z|²)`: all `D^j f₀`, `j ≤ 4`, are `≤ C e^{-c|z|}`, all `D^j log f₀`, `1 ≤ j ≤ 4`, bounded.
   Part A (`vp_regularity_chain`) gives `MS f φ 2`: `φ ∈ C²`, `E_t ∈ C²`, derivatives bounded, `t ∈ [-1,2]`.  Tails: `‖z‖ ≤ A(‖φ_{0,t} z‖+1)`.
1. LADDER in `x` (stream V).  There is no free gain of derivatives in the circle `f → ρ → E → φ → f`; the only gain is Hölder
   (`D^m E = K * D^m ρ` is log-Lipschitz, hence `1/2`-Hölder, from `D^m ρ ∈ L¹ ∩ L^∞` alone).  Rung `m → m+1` (`m = 2, 3`):
   (a) `φ ∈ C^m` bounded ⇒ `f_t ∈ C^m` with `|D^j f_t| ≤ C e^{-c|z|}` (V1, chain rule `norm_iteratedFDeriv_comp_le`, tails) ⇒ `ρ_t ∈ C^m`, `D^jρ_t ∈ L¹ ∩ L^∞` (V2);
   (b) `D^m E_t` is `1/2`-Hölder uniformly in `t` (V3), hence (`continuousOn_fderiv_of_holder`) `E ∈ JetH (1/2) m`, jointly in `(t,x)` (V5, V6);
   (c) THE GENERIC FLOW THEOREM F5: the flow of a `C^{m,β}` field is `C^{m,β}` in the initial point (by prolongation `Ĝ(y,A) = (G(y), χ(A) DG(y) A)`
       from Part A's `m = 1` theorems `flow_fderiv_holder` etc., induction on `m`); so `D^mφ` is `1/2`-Hölder (F6);
   (d) `D^m f_t` weighted `1/2`-Hölder (jet calculus G7, G8: products and composition with `f₀`) ⇒ `D^mρ_t` Hölder (V7, V8);
   (e) `kernelConv_C1_holder` applied to `D^mρ` gives `E ∈ C^{m+1}`, `D^{m+1}E` bounded and Hölder (V4, V9); then F6 at order `m+1`: `MS f φ (m+1)`.
   Result `LS f φ 4`: `E_t ∈ C⁴`, `φ_{s,t} ∈ C⁴`, all derivatives bounded, uniformly on `[-1,2]`.
2. JOINT `C⁴` in `(t,z)` (stream J).  Time derivatives of `E` are NOT gained by a Hölder argument but are free in the other direction:
   `∂_t^a D_x^b E = K * ∂_t^a D_x^b ρ`, so joint `C^k` of `f` gives joint `C^k` of `E` (J2), hence of `a = (v,E)`; and the equation
   `Df(t,z)(τ,ζ) = D_z f(t,z)(ζ - τ a(t,z))` turns `z`-regularity `C^{k+1}` + joint `C^k` into joint `C^{k+1}` (J4, with J3).
   Start: `f` is jointly `C¹` (Part A).  Three stages `k = 1,2,3` give joint `C⁴` (`ex_joint_smooth`, proved here).
3. Final bundle (stream A).  `RepulsiveData` fields: smoothness (J8); positivity (`vpSolution_pos`), probability (`hf.integrable`, `vp_mass_eq_one`),
   equation (`hf.equation`) from Part A; `‖D^j f_t‖ ≤ C e^{-c(|z.1|+|z.2|)}` (V1 with `m = 4`); `‖D^j E_t‖ ≤ C` from `LS 4`; the score
   `score f t = -(∇_v log f_t) = -(Dℓ∘φ)·D_vφ` (`ℓ = log f₀ = -s - log Z`) has `D^j`, `j ≤ 3`, bounded because `D⁴φ`, `D⁴ℓ` are (A1, A2).

## Order of work (three independent streams; every cross-stream use is through the `sorry` statements below)
* STREAM G (generic analysis, no Vlasov): `Final/Example/Jet.lean` (G1-G13, ~800 lines), `Final/Example/FlowJet.lean` (F1-F5 ~450, F6 ~70),
  `Final/Example/HolderJet.lean` (V5, ~100).  Hardest: F5/F4 (prolongation), G7/G8.
* STREAM V (Vlasov ladder + datum): `Final/Example/Datum.lean` (D1-D4, B0-B4, ~450), `Final/Example/Parametric.lean` (V0, ~80),
  `Final/Example/Kernel.lean` (V2, V3, V4, ~310), `Final/Example/Ladder.lean` (V1, V6-V11, ~350).  Order: D, V0, V3/V4 first; V1, V2; then V6-V9, V11.
* STREAM J (joint regularity + score + assembly): `Final/Example/Joint.lean` (J0, J1, J2a, J2b, J2, ~330), `Final/Example/Transport.lean`
  (J3, J4, J5-J7, ~330), `Final/Example/Score.lean` (A1, A2, ~120), `Final/Example/Assembly.lean` (the proved lemmas of this file, ~120).
Total estimate: 53 plan lemmas, about 3500-4500 lines of Lean (the "600-800 lines" of FinalProofs FE6 is an underestimate by a factor 5).
Real FE4 (`example_isShortDatum`) is restated here as `ex_isShortDatum` (B0) and is proved once, in `FinalProofs.lean`.
-/

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

namespace RepulsiveChaos.ExampleSplit

/-! ## 0.  Definitions shared by all streams -/

/-- Weighted Hölder jets of a family `g i : V → W` (index `ι` = time or a pair of times; `ι` carries
the joint continuity).  `JetH w β 0 g`: `g` is jointly continuous, `‖g i y‖ ≤ K w(y)` and
`‖g i y - g i y'‖ ≤ H ‖y-y'‖^β w(y)` for `‖y-y'‖ ≤ 1`.  `JetH w β (m+1) g`: `g` is jointly continuous,
differentiable in `y`, `‖D g i y‖ ≤ K w(y)` and `JetH w β m` holds for `(i,y) ↦ D g i y` (valued in
`V →L W`).  NOTE: `g` itself is NOT required to be bounded when `m ≥ 1` (flows and the Vlasov field
grow linearly).  Hence `JetH w β m g` means: `D^j g`, `1 ≤ j ≤ m`, are jointly continuous and bounded by
`K w`, and `D^m g` is `(H,β)`-Hölder with weight; `β = 0` means "only bounded and continuous".
Everything lives in `Type` (universe 0) so that the recursion `W ↦ V →L W` stays in one universe. -/
def JetH {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V → ℝ) (β : ℝ) :
    ℕ → (W : Type) → [NormedAddCommGroup W] → [NormedSpace ℝ W] → (ι → V → W) → Prop
  | 0, _, _, _, g =>
      Continuous (fun p : ι × V => g p.1 p.2) ∧ (∃ K : ℝ, ∀ i y, ‖g i y‖ ≤ K * w y) ∧
        ∃ H : ℝ, ∀ i y y', ‖y - y'‖ ≤ 1 → ‖g i y - g i y'‖ ≤ H * ‖y - y'‖ ^ β * w y
  | m + 1, W, _, _, g =>
      Continuous (fun p : ι × V => g p.1 p.2) ∧ (∀ i, Differentiable ℝ (g i)) ∧
        (∃ K : ℝ, ∀ i y, ‖fderiv ℝ (g i) y‖ ≤ K * w y) ∧
        JetH w β m (V →L[ℝ] W) (fun i y => fderiv ℝ (g i) y)

/-- The constant weight `1` (unweighted jets). -/
def unitW {V : Type} : V → ℝ := fun _ => 1

/-- The exponential weight `e^{-c‖y‖}`. -/
noncomputable def expW {V : Type} [NormedAddCommGroup V] (c : ℝ) : V → ℝ :=
  fun y => Real.exp (-c * ‖y‖)

/-- Weight that is nonnegative and slowly varying at scale `1` (`w y' ≤ A w y` for `‖y-y'‖ ≤ 1`). -/
def SlowW {V : Type} [NormedAddCommGroup V] (w : V → ℝ) : Prop :=
  (∀ y, 0 ≤ w y) ∧ ∃ A : ℝ, ∀ y y', ‖y - y'‖ ≤ 1 → w y' ≤ A * w y

/-- The `T = 1`, `pad = 1/2` choice of window sits inside Part A's `[-1, T_A + 1] = [-1, 2]`
(`T_A = 1`).  All ladder statements are for times in `I2 = [-1, 2]`; the joint statements are on the open
interval `(-1, 2)`. -/
def I2 : Set ℝ := Icc (-1) 2

/-- The time-index types used for the families `t ↦ E_t`, `(s,t) ↦ φ_{s,t}` (both compact). -/
abbrev TI : Type := ↥(Icc (-1 : ℝ) 2)

/-- Standing hypotheses: `f` a classical repulsive solution with the example datum and `φ` its
characteristics (Part A: `exists_vlasovCharacteristic`). -/
structure ExSetup (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) : Prop where
  sol : CoulombCutoff.IsClassicalVPSolution 1 f
  datum : f 0 = exampleDensity
  char : CoulombCutoff.IsVlasovCharacteristic 1 f φ
  short : ∃ M : ℝ, CoulombCutoff.IsShortDatum (1/2) M 3 exampleDensity

/-- `MS f φ m` ("Mathlib-form regularity state at level `m`"): uniformly for `s,t ∈ [-1,2]`,
`E_t ∈ C^m` with `‖D^j E_t‖ ≤ C` (`j ≤ m`) and `φ_{s,t} ∈ C^m` with `‖D^j φ_{s,t}‖ ≤ C` (`1 ≤ j ≤ m`).
Part A supplies `MS f φ 2` (`vp_regularity_chain`); the ladder produces `MS f φ 3`, `MS f φ 4`. -/
def MS (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ I2,
    (ContDiff ℝ m (E f t) ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C) ∧
    ∀ s ∈ I2, ContDiff ℝ m (φ s t) ∧ ∀ j, 1 ≤ j → j ≤ m → ∀ z, ‖iteratedFDeriv ℝ j (φ s t) z‖ ≤ C

/-- Joint `C^k` regularity of `u` on `(-1,2) × Phase` with weighted bounds on all joint derivatives of
order `≤ k`, locally uniformly in `t ∈ (-1,2)`. -/
def JointW {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ) (k : ℕ)
    (u : ℝ → Phase → W) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a b : ℝ, -1 < a → b < 2 → ∃ C : ℝ, ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖ ≤ C * Real.exp (-c * ‖z‖)

/-- Joint `C^k` regularity of a field `a : ℝ → Pos → Pos` on `(-1,2) × Pos`, with bounded joint
derivatives locally uniformly in `t`. -/
def JointB {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (a : ℝ → Pos → W) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Pos => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a' b : ℝ, -1 < a' → b < 2 → ∃ C : ℝ, ∀ j ≤ k, ∀ t ∈ Icc a' b, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => a p.1 p.2) (t, x)‖ ≤ C

/-! ## STREAM G (generic): jet calculus and `C^m` flows  (files `Final/Example/Jet.lean`,
`Final/Example/FlowJet.lean`).  No Vlasov--Poisson in this stream. -/

section StreamG

variable {ι V V' U W W' Z : Type} [TopologicalSpace ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- (G1) Post-composition with a bounded linear map.  Induction on `m`, generalising `W`;
`D (L ∘ g) = (L ∘ ·) ∘ D g`, i.e. the CLM `ContinuousLinearMap.compL ℝ V W W' L` applied to `D g`.  [~40 lines] -/
theorem jet_postcomp {w : V → ℝ} {β : ℝ} (m : ℕ) (L : W →L[ℝ] W') {g : ι → V → W}
    (hg : JetH w β m W g) : JetH w β m W' (fun i y => L (g i y)) := by
  sorry

/-- (G2) Sum.  [~30 lines] -/
theorem jet_add {w : V → ℝ} {β : ℝ} (m : ℕ) {g₁ g₂ : ι → V → W}
    (h₁ : JetH w β m W g₁) (h₂ : JetH w β m W g₂) : JetH w β m W (fun i y => g₁ i y + g₂ i y) := by
  sorry


/-- (G2') Re-indexing: if `h : ι' → ι` is continuous then `JetH` of `g ∘ h` (the family `i' ↦ g (h i')`).
(Used to pass from the clamped time `t ∈ ℝ` to `t ∈ [-1,2]` and from pairs `(s,t) ∈ ℝ²` to the compact
index type `TI × TI`.)  [~25 lines] -/
theorem jet_reindex {ι' : Type} [TopologicalSpace ι'] {w : V → ℝ} {β : ℝ} (m : ℕ) {g : ι → V → W}
    (hg : JetH w β m W g) {h : ι' → ι} (hh : Continuous h) : JetH w β m W (fun i' y => g (h i') y) := by
  sorry

/-- (G3) Pre-composition with a continuous affine map `y ↦ L y + c`, unweighted.  Induction on `m`:
`D (g ∘ T) = (D g ∘ T) ∘ L`, post-composition by the CLM `u ↦ u ∘L L` (G1).  Hölder base: if
`‖L‖ ‖y-y'‖ ≤ 1` use the Hölder bound of `g` (constant `H ‖L‖^β`), otherwise `‖g i (T y) - g i (T y')‖ ≤ 2K ≤ 2K (‖L‖‖y-y'‖)^β`
(here `β ≥ 0` is used).  [~70 lines] -/
theorem jet_precomp_affine {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (L : V' →L[ℝ] V) (c : V) {g : ι → V → W}
    (hg : JetH unitW β m W g) : JetH unitW β m W (fun i y => g i (L y + c)) := by
  sorry

/-- (G4) A linear map is a jet of every order `m ≥ 1` (constant derivative, `D² = 0`).  [~30 lines] -/
theorem jet_linear {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m) (L : V →L[ℝ] W) :
    JetH unitW β m W (fun (_ : ι) y => L y) := by
  sorry

/-- (G5) Smooth compactly supported functions are jets of all orders, any `β ∈ [0,1]`; constant family.
(Bounded derivatives by compactness (`HasCompactSupport.exists_bound_of_continuous`), Hölder from the
mean value inequality and `‖y-y'‖ ≤ ‖y-y'‖^β` for `‖y-y'‖ ≤ 1`.)  [~60 lines] -/
theorem jet_smooth_compact {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ) {ψ : V → W}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    JetH unitW β m W (fun (_ : ι) y => ψ y) := by
  sorry

/-- (G6) Dropping one derivative: if `g` itself is bounded by `K w` then `JetH w β (m+1) g` implies
`JetH w β m g` (`β ≤ 1`, slowly varying `w`).  Hölder at the base from the mean value inequality on the
segment `[y,y']` (all points within distance `1` of `y`, so `w ≤ A w(y)` there).  [~60 lines] -/
theorem jet_drop {w : V → ℝ} (hw : SlowW w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ)
    {g : ι → V → W} (hg0 : ∃ K : ℝ, ∀ i y, ‖g i y‖ ≤ K * w y) (hg : JetH w β (m + 1) W g) :
    JetH w β m W g := by
  sorry

/-- (G7) Products through a bounded bilinear map `B`, with weights multiplying.  Induction on `m`;
`D (B (u,v)) = B(D u, v) + B(u, D v)` is a sum of two images of products of `JetH m` objects under bounded
bilinear maps (`(L, w) ↦ (h ↦ B (L h) w)` etc., build them with `LinearMap.mkContinuous₂`);
the induction needs `u, v ∈ JetH m` themselves, which is `jet_drop` (hence the hypotheses `hu0, hv0`).
Hölder base: `‖B(u y)(v y) - B(u y')(v y')‖ ≤ ‖B‖(‖u y - u y'‖‖v y‖ + ‖u y'‖‖v y - v y'‖)` and
`w₁ y' ≤ A₁ w₁ y`.  [~100 lines] -/
theorem jet_prod {w₁ : V → ℝ} {w₂ : V → ℝ} (hw₁ : SlowW w₁) (hw₂ : SlowW w₂) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ) (B : U →L[ℝ] W →L[ℝ] Z) {u : ι → V → U} {v : ι → V → W}
    (hu0 : ∃ K : ℝ, ∀ i y, ‖u i y‖ ≤ K * w₁ y) (hv0 : ∃ K : ℝ, ∀ i y, ‖v i y‖ ≤ K * w₂ y)
    (hu : JetH w₁ β m U u) (hv : JetH w₂ β m W v) :
    JetH (fun y => w₁ y * w₂ y) β m Z (fun i y => B (u i y) (v i y)) := by
  sorry

/-- (G8) Composition `g ∘ φ_i` of a weighted jet `g : V → W` (one function, no index) with a family
`φ_i : V' → V` that is uniformly Lipschitz, has `JetH unitW β m` derivatives (if `m ≥ 1`), and tail
`w (φ_i y) ≤ A w'(y)`.  Induction on `m`: `D (g ∘ φ_i) y = (D g (φ_i y)) ∘ D φ_i y`, i.e. `jet_prod` of
`D g ∘ φ_i` (induction hypothesis for `D g`, same `φ`) and `D φ_i` with the bilinear map `(L, M) ↦ L ∘ M`; the weight
of `D g ∘ φ_i` is `w ∘ φ_i ≤ A w'`.  Base case (checked): if `‖φ y - φ y'‖ ≤ 1` use Hölder of `g` and
`‖φ y - φ y'‖ ≤ L ‖y-y'‖`; otherwise `L‖y-y'‖ > 1` and `‖g(φ y) - g(φ y')‖ ≤ K (w(φ y) + w(φ y')) ≤ K(1+A_w) w(φ y)
≤ K (1+A_w) A w'(y) (L‖y-y'‖)^β`.  [~120 lines] 
Correction 2026-12-24 (dot W1): `hφc` added; for `m = 0` nothing else gives continuity in `i`. In the case of a
large image gap use the tail at `y` and at `y'` and `SlowW w'` (not `SlowW w`). -/
theorem jet_comp {w : V → ℝ} {w' : V' → ℝ} (hw : SlowW w) (hw' : SlowW w') {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (m : ℕ) {g : V → W} (hg : JetH w β m W (fun (_ : Unit) => g))
    (hg0 : ∃ K : ℝ, ∀ y, ‖g y‖ ≤ K * w y) {φ : ι → V' → V}
    (hφ : 1 ≤ m → JetH unitW β m V φ)
    (hφc : Continuous (fun p : ι × V' => φ p.1 p.2)) (hL : ∃ L : ℝ, ∀ i y y', ‖φ i y - φ i y'‖ ≤ L * ‖y - y'‖)
    (htail : ∃ A : ℝ, ∀ i y, w (φ i y) ≤ A * w' y) :
    JetH w' β m W (fun i y => g (φ i y)) := by
  sorry

/-- (G9) Bridge, Mathlib form `⇒` jets, top derivative Lipschitz: if `g ∈ C^{m+1}` and
`‖D^j g y‖ ≤ K w(y)` for `j ≤ m+1`, then `g` is a `JetH w β m` jet for every `β ∈ [0,1]` (constant family).
`D^m g` Lipschitz with weight: mean value inequality for `D^m g` on `[y,y']` and `w ≤ A w(y)` there.
Use `iteratedFDeriv_succ_eq_comp_left` / `contDiff_succ_iff_fderiv` to peel derivatives (the isometry
`continuousMultilinearCurryLeftEquiv` preserves norms).  [~90 lines] -/
theorem jet_of_contDiff_succ {w : V → ℝ} (hw : SlowW w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ)
    {g : V → W} (hg : ContDiff ℝ (m + 1) g)
    (hb : ∃ K : ℝ, ∀ j ≤ m + 1, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ K * w y) :
    JetH w β m W (fun (_ : ι) y => g y) := by
  sorry

/-- (G10) Bridge with `β = 0`: `g ∈ C^m` with weighted bounds up to order `m` gives `JetH w 0 m`
(the Hölder condition with exponent `0` is just `‖D^m g y - D^m g y'‖ ≤ K(1+A) w(y)`).  [~50 lines] -/
theorem jet_of_contDiff_zero {w : V → ℝ} (hw : SlowW w) (m : ℕ) {g : V → W} (hg : ContDiff ℝ m g)
    (hb : ∃ K : ℝ, ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ K * w y) :
    JetH w 0 m W (fun (_ : ι) y => g y) := by
  sorry

/-- (G11) Bridge, jets `⇒` Mathlib form: every slice is `C^m`, the derivatives `D^j`, `1 ≤ j ≤ m`, are
bounded by `K w`, jointly continuous in `(i,y)` for `j ≤ m`, and `D^m` is weighted Hölder.  Induction on `m`
with `contDiff_succ_iff_fderiv` and `iteratedFDeriv_succ_eq_comp_left` (norm-preserving).  [~90 lines] -/
theorem jet_to_contDiff {w : V → ℝ} {β : ℝ} (m : ℕ) {g : ι → V → W} (hg : JetH w β m W g) :
    (∀ i, ContDiff ℝ m (g i)) ∧
      (∃ K : ℝ, ∀ i y, ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j (g i) y‖ ≤ K * w y) ∧
      (∀ j ≤ m, Continuous (fun p : ι × V => iteratedFDeriv ℝ j (g p.1) p.2)) ∧
      ∃ H : ℝ, ∀ i y y', ‖y - y'‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (g i) y - iteratedFDeriv ℝ m (g i) y'‖ ≤ H * ‖y - y'‖ ^ β * w y := by
  sorry

/-- (G12) Weakening the Hölder exponent: `JetH w β m → JetH w β' m` for `0 ≤ β' ≤ β` (`‖y-y'‖ ≤ 1` so
`‖y-y'‖^β ≤ ‖y-y'‖^β'`; only the innermost level changes).  [~30 lines] -/
theorem jet_mono_exponent {w : V → ℝ} {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (m : ℕ)
    {g : ι → V → W} (hg : JetH w β m W g) : JetH w β' m W g := by
  sorry

end StreamG

section FlowJet

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]

/-- Prolongation field on `X × (X →L X)`: `Ĝ_t(y, A) = (G_t y, χ(A) • (D G_t(y) ∘ A))`.  A solution with
`A(s) = id` has `A(t) = D φ_{t,s}(y)` as long as `χ = 1` along it. -/
noncomputable def augField (χ : (X →L[ℝ] X) → ℝ) (G : ℝ → X → X) :
    ℝ → X × (X →L[ℝ] X) → X × (X →L[ℝ] X) :=
  fun t p => (G t p.1, χ p.2 • (fderiv ℝ (G t) p.1).comp p.2)

/-- (F1) Base case `m = 1` of the `C^m` flow theorem, entirely from Part A.  Joint continuity of
`(r,s,y) ↦ D φ_{r,s}(y)`: `D φ_{r,s}(y) = D φ_{r,0}(φ_{0,s} y) ∘ D φ_{0,s}(y)` with
`continuous_fderiv_timedepFlow_final` (continuity in `(r,y)`) and `continuous_fderiv_timedepFlow_initial`
(in `(s,y)`), plus `IsTimeDepFlow.continuous_joint` and `timedepFlow_comp`.  Bound:
`flow_fderiv_continuous_bound` (`‖Dφ_{r,s}‖ ≤ e^{K|r-s|}`, uniform on bounded `S`).  Hölder:
`flow_fderiv_holder` (Part A, with `α = 1` from `timedepFlow_lipschitz_in_initial`, so the exponent is `α β = β`;
the Hölder hypothesis for `D F` for all `y,y'` follows from the `‖y-y'‖ ≤ 1` one and the bound `‖D F‖ ≤ K`
since `β ≥ 0`).  Hypotheses of Part A's flow tools: `Continuous (uncurry F)`, `Differentiable`,
`Continuous (fderiv ..)`, bound: all in `JetH unitW β 1 X F`.  [~90 lines] -/
theorem flow_jet_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {F : ℝ → X → X}
    (hF : JetH unitW β 1 X F) {φ : ℝ → ℝ → X → X} (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) :
    JetH unitW β 1 X (fun p : S => φ p.1.1 p.1.2) := by
  sorry

/-- (F2) A smooth cutoff on `X →L X`: `0 ≤ χ ≤ 1`, `χ = 1` on the closed ball of radius `R`, compact
support.  (Mathlib `ContDiffBump` on the finite-dimensional space `X →L X`, or
`exists_contDiff_tsupport_subset`.)  [~30 lines] -/
theorem exists_cutoff (R : ℝ) :
    ∃ χ : (X →L[ℝ] X) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ A : X →L[ℝ] X, ‖A‖ ≤ R → χ A = 1) ∧ ∀ A, 0 ≤ χ A ∧ χ A ≤ 1 := by
  sorry

/-- (F3) The prolongation field is a jet one order lower: `G ∈ JetH (m+1)` implies
`augField χ G ∈ JetH m` (`m ≥ 1`).  Components: `(y,A) ↦ G_t y` is `G ∘ fst` (G3 with `L = fst`, then
G1 with `inl`); the second component is `B (DG_t(y), ψ(A))` with `B = compL` (`(L,M) ↦ L ∘ M`),
`ψ(A) = χ(A) • A` (smooth compactly supported, G5, composed with `snd` by G3, then G1 with `inr`) and
`D G ∈ JetH unitW β m` by the last clause of `hG` (precomposed with `fst`); product by G7 (bounded
factors: `‖D G‖ ≤ K`, `ψ` bounded), sum by G2.  [~60 lines] -/
theorem augField_jet {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {χ : (X →L[ℝ] X) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {G : ℝ → X → X}
    (hG : JetH unitW β (m + 1) X G) :
    JetH unitW β m (X × (X →L[ℝ] X)) (augField χ G) := by
  sorry

/-- (F4) Identification of the prolonged flow: for `|r - s| ≤ L`, the solution of the `Ĝ`-flow starting at
`(y, id)` is `(φ_{r,s} y, D φ_{r,s} y)`.  Route: the curve `r ↦ (φ r s y, D φ r s y)` has derivative
`(G r (φ r s y), D G r (φ r s y) ∘ D φ r s y)` (Part A `flow_fderiv_hasDerivAt_of_continuous`) and
`‖D φ r s y‖ ≤ e^{K |r-s|} ≤ e^{K L}`, so `χ = 1` along it and it solves the `Ĝ` ODE with the same
initial value; `Ĝ_t` is globally Lipschitz (`G ∈ JetH 2` gives bounded `D Ĝ`, with the cutoff) so
the solution is unique (`timedepFlow_unique` for flows; for the single curve use Gronwall,
`ODE_solution_unique_of_mem_Icc`, on `[s - L, s + L]`).  [~80 lines] -/
theorem augFlow_eq {β : ℝ} {G : ℝ → X → X} (hG : JetH unitW β 2 X G) {K : ℝ}
    (hK : ∀ t y, ‖fderiv ℝ (G t) y‖ ≤ K) (L : ℝ) {χ : (X →L[ℝ] X) → ℝ}
    (hχ : ∀ A : X →L[ℝ] X, ‖A‖ ≤ Real.exp (K * L) → χ A = 1)
    {φ : ℝ → ℝ → X → X} {ψ : ℝ → ℝ → X × (X →L[ℝ] X) → X × (X →L[ℝ] X)}
    (hφ : CoulombCutoff.IsTimeDepFlow G φ)
    (hψ : CoulombCutoff.IsTimeDepFlow (augField χ G) ψ) :
    ∀ r s : ℝ, |r - s| ≤ L → ∀ y : X,
      ψ r s (y, ContinuousLinearMap.id ℝ X) = (φ r s y, fderiv ℝ (φ r s) y) := by
  sorry

/-- (F5) MAIN GENERIC THEOREM.  The flow of a `C^{m,β}` field (`D^j F` bounded for `1 ≤ j ≤ m`, jointly
continuous, `D^m F` `β`-Hölder; `F` itself may be unbounded) is a `JetH unitW β m` family, uniformly for time
pairs in a bounded set `S`.  Induction on `m ≥ 1` (base `flow_jet_one`).  Step `m → m+1`: `F ∈ JetH (m+1)`;
take `χ` from F2 with `R = e^{K L}` (`L` bounds `|r - s|` on `S`); `Ĝ = augField χ F ∈ JetH m` (F3);
`Ĝ` is globally Lipschitz so its flow `ψ` exists (`exists_flow_of_lipschitz_timedep`, needs
`Nontrivial (X × (X →L X))`, fine); induction hypothesis: `ψ ∈ JetH m` (on `X × (X →L X)`, index `S`).
Then `y ↦ ψ_p (y, id)` is `JetH m` by G3 (`y ↦ (y,0) + (0,id)`), and `D φ_p y = snd (ψ_p (y,id))` by F4,
so `D φ ∈ JetH m` by G1 (with `snd`) and `φ` is continuous (`IsTimeDepFlow.continuous_joint`),
differentiable with `‖D φ‖ ≤ e^{K L}` (Part A), i.e. `φ ∈ JetH (m+1)`.  Uses `jet_drop` to lower `F ∈ JetH (m+1)`
to `JetH 2` where F4 needs it.  [~100 lines] -/
theorem flow_jet {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m) {F : ℝ → X → X}
    (hF : JetH unitW β m X F) {φ : ℝ → ℝ → X → X} (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) :
    JetH unitW β m X (fun p : S => φ p.1.1 p.1.2) := by
  sorry

end FlowJet

/-- (F6) `φ` (Part A's characteristics) is a `JetH unitW β m` family on `[-1,2]²` as soon as `E_t` is a
`JetH unitW β m` family on `[-1,2]` (`m ≥ 1`).  Route: let `G_t = clampedSelfField 1 f (-1) 2 t` (time
clamped to `[-1,2]`); `t ↦ E_{clamp t}` is `JetH` on the index `ℝ` by G2' (`clamp` is continuous into `TI`);
`vlasovField G t y = (y.2, G_t y.1)` is `jet_linear` (G4) `+ inr ∘ G ∘ fst` (G3, G1, G2); by Part A
`hf.exists_clampedFlow` there is a flow `ψ` of it and `IsVlasovCharacteristic.eq_of_clampedFlow` gives
`φ s t = ψ s t` for `s,t ∈ [-1,2]` (`clampedSelfField_eq`); apply F5 with `S = [-1,2]²` and G2' for the
index `TI × TI → ℝ × ℝ`.  [~70 lines] -/
theorem vlasov_flow_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW β m Pos (fun t : TI => E f t)) :
    JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2) := by
  sorry

/-! ## STREAM D (datum and Part A wrappers; independent of everything else)
Files `Final/Example/Datum.lean`, `Final/Example/Base.lean`. -/

section StreamD

/-- The weight inside the exponential: `s(z) = √(1 + ‖z.1‖² + ‖z.2‖²)`. -/
noncomputable def exS (z : Phase) : ℝ := Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

/-- (D1) `s` is `C^∞`, `s ≥ 1`, `s(z) ≥ (‖z.1‖ + ‖z.2‖)/2` (since `(a+b)² ≤ 2(a²+b²)`), and ALL derivatives of order
`j ≥ 1` are bounded.  Route: `s(z) = ‖(1, z.1, z.2)‖` in the Euclidean space `ℝ × Pos × Pos` (`WithLp 2`); the
norm is smooth away from `0` (`contDiffAt_norm`) and homogeneous of degree one, so `D^j(norm)(λ w) = λ^{1-j} D^j(norm)(w)`
(`iteratedFDeriv_comp_smul`-type argument: differentiate `w ↦ ‖λ w‖ = λ ‖w‖` `j` times), bounded on `‖w‖ ≥ 1` by
compactness of the unit sphere; `z ↦ (1,z)` is affine with `D² = 0`, `‖(1,z)‖ ≥ 1`.  [~100 lines] -/
theorem exS_smooth_bounded :
    ContDiff ℝ ∞ exS ∧ (∀ z, 1 ≤ exS z) ∧ (∀ z, (‖z.1‖ + ‖z.2‖) / 2 ≤ exS z) ∧
      ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j exS z‖ ≤ C := by
  sorry

/-- (D2) Normalisation: `exampleDensity = e^{-s}/Z` with `0 < Z < ∞` (integrability of `e^{-s} ≤ e^{1 - ‖z‖/2}`, i.e. of
`exp(-(‖z.1‖+‖z.2‖)/2)` on `Pos × Pos`, product of two radial integrals), so `exampleDensity > 0`, `C^∞`, and
`log exampleDensity = -s - log Z`.  [~50 lines] -/
theorem exampleDensity_formula :
    ∃ Z : ℝ, 0 < Z ∧ (∀ z, exampleDensity z = Real.exp (-exS z) / Z) ∧ (∀ z, 0 < exampleDensity z) ∧
      (∀ z, Real.log (exampleDensity z) = -exS z - Real.log Z) := by
  sorry

/-- (D3) Derivatives of the datum: `C^∞` and `‖D^j f₀(z)‖ ≤ C e^{-c‖z‖}` for `j ≤ 4` (`‖z‖` = Phase sup norm,
`expW c z = e^{-c‖z‖}`).  Route: `f₀ = exp ∘ (-s) / Z`; `norm_iteratedFDeriv_comp_le` with `g = exp`, at the
single point `z`: `‖D^i exp (-s z)‖ = e^{-s z}` and `D^i(-s)` bounded by D1; `e^{-s z} ≤ e^{-‖z‖/2}` (as `s ≥ (‖z.1‖+‖z.2‖)/2 ≥ ‖z‖/2`).
Only `j ≤ 4` is needed (the ladder uses `j ≤ 4`).  [~70 lines] -/
theorem exampleDensity_derivs :
    ContDiff ℝ ∞ exampleDensity ∧
      ∃ C c : ℝ, 0 < c ∧ ∀ j ≤ 4, ∀ z : Phase, ‖iteratedFDeriv ℝ j exampleDensity z‖ ≤ C * expW c z := by
  sorry

/-- (D4) `ℓ := log exampleDensity` is `C^∞` with all derivatives of order `1 … 4` bounded (`ℓ = -s - log Z`, D1, D2). [~25 lines] -/
theorem example_log_derivs :
    ContDiff ℝ ∞ (fun z : Phase => Real.log (exampleDensity z)) ∧
      ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (fun z : Phase => Real.log (exampleDensity z)) z‖ ≤ C := by
  sorry

/-- (B0) = FE4 of `FinalProofs.lean` (restated so that this file is self-contained; the writer proves FE4 once, there). -/
theorem ex_isShortDatum : ∃ M : ℝ, CoulombCutoff.IsShortDatum (1 / 2) M 3 exampleDensity := by
  sorry

/-- (B1) The standing setup exists: `φ` from `exists_vlasovCharacteristic`, `short` from B0.  [~10 lines] -/
theorem ex_setup {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ φ : ℝ → ℝ → Phase → Phase, ExSetup f φ := by
  sorry

/-- (B2) `f_t = f₀ ∘ φ_{0,t}`: `vpSolution_comp_characteristic` with `s = 0`.  [~5 lines] -/
theorem ex_f_eq {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (t : ℝ) (z : Phase) :
    f t z = exampleDensity (φ 0 t z) := by
  sorry

/-- (B3) Part A's `vp_regularity_chain` (`T = 1`, `c = 1/2`, `B = 3`, `M` from `hS.short`) is `MS f φ 2`.
(`selfField 1 f t = E f t` by `rfl`; the bound is for `s,t ∈ [-1, 2]`.)  [~25 lines] -/
theorem ex_ms_two {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) : MS f φ 2 := by
  sorry

/-- (B4) Tails of the characteristics: from `MS f φ 1` and `φ_{t,0} ∘ φ_{0,t} = id`:
`‖z‖ ≤ ‖φ_{t,0}(0)‖ + C ‖φ_{0,t}(z)‖` (mean value inequality for `φ_{t,0}`), and `sup_{t∈[-1,2]} ‖φ_{t,0}(0)‖ < ∞`
by `IsVlasovCharacteristic.continuous` on the compact `[-1,2]`.  [~40 lines] -/
theorem ex_tail {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ I2, ∀ z : Phase, ‖z‖ ≤ A * (‖φ 0 t z‖ + 1) := by
  sorry

end StreamD

/-! ## STREAM V (Vlasov ladder `C^2 → C^3 → C^4` in `x`, uniformly in `t ∈ [-1,2]`)
Files `Final/Example/Parametric.lean`, `Final/Example/Kernel.lean`, `Final/Example/Ladder.lean`.
Depends on streams G, D (statements only). -/

section StreamV

/-- (V0) Parametric integral over `v ∈ Pos` by dominated differentiation of every order, wrapping
Mathlib's `hasFTaylorSeriesUpToOn_integral_of_le_bound` (Analysis/Calculus/ParametricIntegral.lean):
take the Taylor series `p x a i = iteratedFDeriv ℝ i (F · a) x` (`ContDiffOn.ftaylorSeries`-style, on the open set `U`,
`iteratedFDerivWithin_of_isOpen`), get `HasFTaylorSeriesUpToOn n (∫ F · v) (∫ p · v) U`, hence `ContDiffOn`
(`HasFTaylorSeriesUpToOn.contDiffOn`) and the formula for `iteratedFDeriv` (uniqueness of the series on an open set).
Used for `ρ(t,x) = ∫ f(t,x,v) dv` (`P = ℝ × Pos` or `Pos`) and for the convolution in stream J
(`P = ℝ × Pos`, integrand `ρ(t, x - y) K(y)`: only a.e. `y` is needed, `y ≠ 0`).  [~80 lines] -/
theorem contDiffOn_integral_of_dom {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {U : Set P}
    (hU : IsOpen U) {n : ℕ} {F : P → Pos → G}
    (hF : ∀ᵐ v : Pos ∂(volume : Measure Pos), ContDiffOn ℝ n (fun p => F p v) U)
    (hmeas : ∀ j ≤ n, ∀ p ∈ U, AEStronglyMeasurable
      (fun v : Pos => iteratedFDeriv ℝ j (fun q => F q v) p) volume)
    (hbd : ∀ j ≤ n, ∃ g : Pos → ℝ, Integrable g volume ∧
      ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ p ∈ U, ‖iteratedFDeriv ℝ j (fun q => F q v) p‖ ≤ g v) :
    ContDiffOn ℝ n (fun p => ∫ v : Pos, F p v) U ∧
      ∀ j ≤ n, ∀ p ∈ U, iteratedFDeriv ℝ j (fun p => ∫ v : Pos, F p v) p =
        ∫ v : Pos, iteratedFDeriv ℝ j (fun q => F q v) p := by
  sorry

/-- (V1) `f_t ∈ C^m` with weighted bounds on `D^j f_t`, `j ≤ m ≤ 4`, uniformly for `t ∈ [-1,2]`, given
`MS f φ m` (`m ≥ 1`).  Route: `f t = f₀ ∘ φ_{0,t}` (B2); `norm_iteratedFDeriv_comp_le` at the single point `z`
with `g = f₀`, `‖D^i f₀ (φ z)‖ ≤ C₀ e^{-c₀‖φ z‖}` (D3), `D = max 1 C` from `MS`, and the tail `‖z‖ ≤ A(‖φ z‖ + 1)` (B4):
`e^{-c₀‖φ z‖} ≤ e^{c₀} e^{-(c₀/A)‖z‖}`.  [~60 lines] -/
theorem ex_density_decay {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hM : MS f φ m) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ I2, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  sorry

/-- (V2) Velocity integrals: `F ∈ C^m` with `‖D^j F(z)‖ ≤ C e^{-c‖z‖}` (`j ≤ m`) gives `ρ = ∫ F(·,v) dv ∈ C^m`
with `‖D^j ρ‖_∞ ≤ |C| R₀`, `D^j ρ ∈ L¹`, `‖D^j ρ‖_{L¹} ≤ |C| R₀`, where `R₀ = R₀(m,c)` only.  Route: V0 on `U = univ`,
`P = Pos`, `F(x,v)`; `‖D^j_x F(x,v)‖ ≤ ‖D^j F(x,v)‖ ≤ |C| e^{-c‖v‖}` (composition with `inl`, norm `≤ 1`) as `g(v)`;
`R₀ = ∫∫ e^{-c max(‖x‖,‖v‖)} dx dv < ∞` (polar coordinates / `integral_exp_neg_...`, or `e^{-c max} ≤ e^{-c(‖x‖+‖v‖)/2}`).  [~100 lines] -/
theorem ex_velocity_integral (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ (C : ℝ) (F : Phase → ℝ), ContDiff ℝ m F →
      (∀ j ≤ m, ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ C * expW c z) →
      ContDiff ℝ m (fun x : Pos => ∫ v : Pos, F (x, v)) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x‖ ≤ |C| * R₀) ∧
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x)) ∧
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x‖ ≤ |C| * R₀) := by
  sorry

/-- (V3) Kernel convolution, derivatives and log-Lipschitz gain: if `ρ ∈ C^m` with `D^jρ` bounded by `R` and of
`L¹`-norm `≤ R` (`j ≤ m`), then `E = K * ρ ∈ C^m`, `D^j E = K * D^jρ` is bounded by `C₀ R`, and `D^m E` is
`1/2`-Hölder with constant `C₀ R` on `‖x - y‖ ≤ 1`.  Route: induction on `m` using `hasFDerivAt_kernelConv` for the scalar
functions `x ↦ D^jρ(x)(h₁,…,h_j)` and `iteratedFDeriv_succ_apply_left` (`D^{j+1}E(x)(h) = K*(D^{j+1}ρ(·)(h))`); at level `m`
`kernelConv_logLipschitz` applied to `x ↦ D^mρ(x)(h)`, uniformly in `‖h_i‖ ≤ 1`, and
`r (1 + |log r|) ≤ 3 r^{1/2}` on `(0,1]`; sup bounds from `norm_kernelConv_le` with `r = 1`.  Constants independent of `ρ`
(Part A's `C₁`).  [~110 lines] -/
theorem kernelConv_holder_top (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ρ : Pos → ℝ) (R : ℝ), ContDiff ℝ m ρ →
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      ContDiff ℝ m (CoulombCutoff.kernelConv 1 ρ) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ C₀ * R) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x - iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y‖
          ≤ C₀ * R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  sorry

/-- (V4) One more derivative: if moreover `D^mρ` is `(H, 1/2)`-Hölder on all of `Pos`, then `E = K*ρ ∈ C^{m+1}`,
`‖D^j E‖ ≤ C₀ (R + H)` for `j ≤ m+1` and `D^{m+1} E` is `1/2`-Hölder with constant `C₀ (R+H)` on `‖x-y‖ ≤ 1`.
Route: as V3 for `j ≤ m`; the last derivative: `kernelConv_C1_holder` (`α = 1/2`) applied to the scalar functions
`g_h = D^mρ(·)(h)`, `‖h_i‖ ≤ 1` (`|g_h| ≤ R`, `‖g_h‖_{L¹} ≤ R`, Hölder constant `H`), which gives `C¹` of `x ↦ D^mE(x)(h)`, bound on
`D(K*g_h)` and its `α`-Hölder modulus; `D^{m+1}E(x)(h,k) = D(K*g_h)(x) k`.  [~100 lines] -/
theorem kernelConv_next (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ρ : Pos → ℝ) (R H : ℝ), ContDiff ℝ m ρ →
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ x y : Pos, ‖iteratedFDeriv ℝ m ρ x - iteratedFDeriv ℝ m ρ y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
      ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ C₀ * (R + H)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x -
            iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) y‖ ≤ C₀ * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  sorry

/-- (V5) Joint continuity from uniform Hölder: a family `g_t`, jointly continuous, with `g_t ∈ C^m` (`m ≥ 1`),
`D^j g_t` bounded for `1 ≤ j ≤ m` and `D^m g_t` `β`-Hölder (`β > 0`) uniformly in `t ∈ [a,b]`, is a `JetH unitW β m` family on
the index `[a,b]`.  Induction on `m`: joint continuity of `(t,x) ↦ D g_t(x)` is Part A's
`continuousOn_fderiv_of_holder` (hypotheses: joint continuity of `g`, Hölder of `D g_t` with exponent `γ = β` if `m = 1` and `γ = 1`
(Lipschitz, from the bound on `D^2 g_t`) if `m ≥ 2`); then repeat for `D g` (valued in `Pos →L W`, `iteratedFDeriv_succ_eq_comp_left`
turns `D^j (D g)` into `D^{j+1} g` isometrically).  [~100 lines] -/
theorem jet_of_holder_uniform {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} {g : ℝ → Pos → W}
    (hc : Continuous fun p : ℝ × Pos => g p.1 p.2) (K : ℝ)
    (hd : ∀ t ∈ Icc a b, ContDiff ℝ m (g t))
    (hb : ∀ t ∈ Icc a b, ∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (g t) x‖ ≤ K)
    (hH : ∀ t ∈ Icc a b, ∀ x y : Pos, ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (g t) x - iteratedFDeriv ℝ m (g t) y‖ ≤ K * ‖x - y‖ ^ β) :
    JetH unitW β m W (fun t : Icc a b => g t) := by
  sorry

/-- (V6) `E_t` is a `1/2`-jet of order `m` once `φ ∈ C^m` (Mathlib form `MS f φ m`), `m ∈ {2,3,4}`.
Route: V1 (`f_t ∈ C^m`, weighted), V2 (`ρ_t = spatialDensity f t ∈ C^m`, bounds uniform in `t`), `selfField_eq_kernelConv`,
V3 (`D^m E_t` `1/2`-Hölder, uniform), `field_continuous` (Part A, joint continuity of `E`), then V5 with `K` the max of the constants.
[~40 lines of glue] -/
theorem ex_field_jet_top {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (hM : MS f φ m) :
    JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => E f t) := by
  sorry

/-- (V7) The density is a weighted `β`-jet of order `m` on `[-1,2]`, given the flow is: `m ≤ 4` for `β = 0`, `m ≤ 3` for `β > 0`.
Route: `f t = f₀ ∘ φ_{0,t}` (B2), `f₀ ∈ JetH (expW c₀) β m` (G9 if `β > 0`, using `D^j f₀`, `j ≤ m+1 ≤ 4`, D3; G10 if `β = 0`),
`φ_{0,·}` is `JetH unitW β m` and Lipschitz (G11/hypothesis, reindexed by G2'), tail B4 (`MS f φ 1`, here derived from `hφ` via G11 for `m ≥ 1`),
weights `expW c₀ ∘ φ ≤ e^{c₀} expW (c₀/A)`; G8 gives the claim, and the pointwise bound `‖f t z‖ ≤ K expW c z` is D3 + B4.  [~50 lines] -/
theorem ex_density_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ : 0 < β → m ≤ 3)
    (hφ : JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2)) :
    ∃ c : ℝ, 0 < c ∧ JetH (expW c) β m ℝ (fun t : TI => f t) ∧
      ∃ K : ℝ, ∀ (t : TI) (z : Phase), ‖f t z‖ ≤ K * expW c z := by
  sorry

/-- (V8) The velocity integral of a weighted `β`-jet is a Hölder function with the same exponent at the top order:
`F : TI → Phase → ℝ`, `JetH (expW c) β m F`, `‖F t z‖ ≤ K e^{-c‖z‖}` imply `‖D^mρ_t(x) - D^mρ_t(y)‖ ≤ H ‖x-y‖^β` for
`‖x - y‖ ≤ 1` uniformly in `t`, where `ρ_t(x) = ∫ F t (x,v) dv`.  Route: G11 for `F`; V0 for `D^m_x F`; for `‖x-y‖ ≤ 1`,
`‖D^m F(x,v) - D^m F(y,v)‖ ≤ H' ‖x-y‖^β e^{-c‖(x,v)‖} ≤ H' ‖x-y‖^β e^{-c‖v‖}` (the points `(x,v), (y,v)` differ by `(x-y,0)`) and
integrate in `v`.  [~60 lines] -/
theorem ex_velocity_integral_holder (m : ℕ) {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ0 : 0 ≤ β)
    (F : TI → Phase → ℝ) (hF : JetH (expW c) β m ℝ F) (hK : ∃ K : ℝ, ∀ t z, ‖F t z‖ ≤ K * expW c z) :
    ∃ H : ℝ, ∀ (t : TI) (x y : Pos), ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) x -
          iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) y‖ ≤ H * ‖x - y‖ ^ β := by
  sorry

/-- (V9) The next rung of the field, in jet form: from `MS f φ m` (`m ∈ {2,3}`), `E ∈ JetH (1/2) m` and `φ ∈ JetH (1/2) m`
(`vlasov_flow_jet`, F6), `E ∈ JetH (1/2) (m+1)`.  Route: V7 (`f ∈ JetH (expW c) (1/2) m`, `m ≤ 3`), V8 (`D^mρ_t` Hölder), V1+V2 (bounds
of `D^jρ_t`, `j ≤ m`: `ρ_t = spatialDensity f t`), V4 with `ρ = ρ_t`, `selfField_eq_kernelConv`, `field_continuous`, then V5 at order
`m + 1` (the sup bounds `D^j E`, `j ≤ m+1`, and the `1/2`-Hölder bound of `D^{m+1}E` are V4's conclusions).  [~50 lines of glue] -/
theorem ex_field_next {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (hM : MS f φ m)
    (hφ : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2)) :
    JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => E f t) := by
  sorry

/-- The ladder state at level `m`. -/
def LS (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  MS f φ m ∧ JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => E f t)

/-- (V10) Base of the ladder: `LS f φ 2` from B3 (`MS f φ 2`) and V6.  [~5 lines] -/
theorem ex_ladder_base {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) : LS f φ 2 :=
  ⟨ex_ms_two hS, ex_field_jet_top hS le_rfl (by norm_num) (ex_ms_two hS)⟩

/-- (V11) One rung: `LS f φ m → LS f φ (m+1)` for `m = 2, 3`.  Proof (glue, ~50 lines): `vlasov_flow_jet` (F6) turns `hE` into
`φ ∈ JetH (1/2) m`; `ex_field_next` gives `E ∈ JetH (1/2) (m+1)`; `vlasov_flow_jet` again gives `φ ∈ JetH (1/2) (m+1)`;
`jet_to_contDiff` (G11) of both gives the `C^{m+1}` and bounds `‖D^j φ_{s,t}‖, ‖D^j E_t‖ ≤ K` for `1 ≤ j ≤ m+1`
(weight `unitW = 1`); the missing `j = 0` bound `‖E_t‖ ≤ C` is the one of `hM`.  -/
theorem ex_ladder_step {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) {m : ℕ}
    (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (h : LS f φ m) : LS f φ (m + 1) := by
  sorry

/-- (V12) The top of the ladder (this one is proved here: two applications of V11). -/
theorem ex_ladder_four {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    LS f φ 4 := by
  have h2 : LS f φ 2 := ex_ladder_base hS
  have h3 : LS f φ 3 := ex_ladder_step hS le_rfl (by norm_num) h2
  exact ex_ladder_step hS (by norm_num) le_rfl h3

end StreamV

/-! ## STREAM J (joint regularity in `(t,z)` on `(-1,2) × Phase`, by trading time derivatives for space derivatives)
Files `Final/Example/Joint.lean`, `Final/Example/Transport.lean`.  Depends on streams V, D only through the statements `ZReg`, `JointW`.
MATHEMATICS.  `∂_t f = -(v·∇_x f + E·∇_v f)`.  Spatial derivatives of `E` are free (`D^αE = K*D^αρ`), and so are
mixed `(t,x)` derivatives of `E` (`∂_t^a D^b E = K * ∂_t^a D^b ρ`, no loss), so: joint `C^k` of `f` ⇒ joint `C^k` of `E`
(JE) ⇒ the transport vector field `a = (v, E)` is jointly `C^k` ⇒ joint `C^{k+1}` of `f` (JL), because
`D f(t,z)(τ,ζ) = D_z f(t,z)(ζ - τ a(t,z))`.  Staged `k = 1,2,3`; `f_t ∈ C^4` in `z` is already known (stream V). -/

section StreamJ

/-- Polynomially bounded joint regularity of a transport field `a`. -/
def JointP (k : ℕ) (a : ℝ → Phase → Phase) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Phase => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a' b : ℝ, -1 < a' → b < 2 → ∃ (C : ℝ) (N : ℕ), ∀ j ≤ k, ∀ t ∈ Icc a' b, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => a p.1 p.2) (t, z)‖ ≤ C * (1 + ‖z‖) ^ N

/-- `z`-regularity data of `u` of order `n` on `(-1,2)`: `u_t ∈ C^n`, all `D_z^j u` (`j ≤ n`) jointly continuous, weighted bounds. -/
def ZReg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) (c : ℝ) (u : ℝ → Phase → W) : Prop :=
  (∀ t ∈ Ioo (-1 : ℝ) 2, ContDiff ℝ n (u t)) ∧
    (∀ j ≤ n, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) ∧
    ∀ a b : ℝ, -1 < a → b < 2 → ∃ C : ℝ, ∀ j ≤ n, ∀ t ∈ Icc a b, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (u t) z‖ ≤ C * Real.exp (-c * ‖z‖)

/-- (J0) The equation as a time derivative: Part A's `equation` says `D(t,z)(1, (v, E)) = 0` for the jointly `C^1` function; the
chain rule along `s ↦ (s, z)` and `z' ↦ (t, z')` gives `HasDerivAt (s ↦ f s z) (-(D_z f_t(z))(v, E_t(x))) t`.  [~40 lines] -/
theorem ex_hasDerivAt_time {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (t : ℝ) (z : Phase) :
    HasDerivAt (fun s => f s z) (-(fderiv ℝ (f t) z) (z.2, E f t z.1)) t := by
  sorry

/-- (J1) Start of the joint ladder: `f` is jointly `C^1` (Part A `contDiff`) and `D(t,z)(τ,ζ) = τ ∂_t f + D_z f ζ` with
`|∂_t f| ≤ (‖z.2‖ + ‖E_t‖_∞) |D_z f|` (J0), so the joint derivative is bounded by `C (1 + ‖z‖) e^{-c‖z‖} ≤ C' e^{-c'‖z‖}`,
from V1 (`m = 1`) and the bound on `E`.  [~50 lines] -/
theorem ex_joint_one {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1) :
    ∃ c : ℝ, 0 < c ∧ JointW c 1 f := by
  sorry

/-- (J2a) Density, joint regularity: `JointW c k u` gives `ρ(t,x) = ∫ u t (x,v) dv` jointly `C^k` with exponentially decaying joint
derivatives (V0 with `P = ℝ × Pos`, `U = (a,b) × univ`; the dominating function is
`‖D^j u(t,(x,v))‖ ≤ C e^{-c max(‖x‖,‖v‖)} ≤ C e^{-c‖v‖/2} e^{-c‖x‖/2}`; for the decay in `x` use the splitted bound).  [~80 lines] -/
theorem ex_joint_density {c : ℝ} (hc : 0 < c) {k : ℕ} {u : ℝ → Phase → ℝ} (hu : JointW c k u) :
    ContDiffOn ℝ k (fun p : ℝ × Pos => ∫ v : Pos, u p.1 (p.2, v)) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
      ∀ a b : ℝ, -1 < a → b < 2 → ∃ (C c' : ℝ), 0 < c' ∧ ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => ∫ v : Pos, u p.1 (p.2, v)) (t, x)‖ ≤ C * Real.exp (-c' * ‖x‖) := by
  sorry

/-- (J2b) Convolution with the Coulomb kernel, joint regularity: if `r` is jointly `C^k` on `(-1,2) × Pos` with joint derivatives
`≤ C e^{-c'‖x‖}` then `(t,x) ↦ kernelConv 1 (r t) x` is jointly `C^k` with bounded joint derivatives.  Route: `kernelConv 1 ρ x = ∫ ρ(x - y) K(y) dy`
(`integral_sub_left_eq_self`), V0 on the open sets `U = (a,b) × B(x₀, 1)` with codomain `Pos` and
`g(y) = C |K(y)| e^{-c'(‖x₀ - y‖ - 1)}` (integrable: `|K| = |y|^{-2}` is locally integrable and the exponential decays);
`ContDiffOn` is local (`contDiffOn_of_locally_contDiffOn`); bounds: `∫ |K(y)| e^{-c'‖x-y‖} dy ≤ ∫_{|y|≤1}|K| + e^{...}`.  [~100 lines] -/
theorem ex_joint_convolution {k : ℕ} {r : ℝ → Pos → ℝ}
    (hr : ContDiffOn ℝ k (fun p : ℝ × Pos => r p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hb : ∀ a b : ℝ, -1 < a → b < 2 → ∃ (C c' : ℝ), 0 < c' ∧ ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => r p.1 p.2) (t, x)‖ ≤ C * Real.exp (-c' * ‖x‖)) :
    JointB k (fun t x => CoulombCutoff.kernelConv 1 (r t) x) := by
  sorry

/-- (J2) JE: joint regularity of `f` of order `k` gives that of the self field `E f` of the same order.
(J2a, J2b and `selfField_eq_kernelConv`, `spatialDensity f t x = ∫ v, f t (x,v)`.)  [~15 lines of glue] -/
theorem ex_joint_field {f : ℝ → Phase → ℝ} {c : ℝ} (hc : 0 < c) {k : ℕ} (hu : JointW c k f) :
    JointB k (fun t x => E f t x) := by
  sorry

/-- (J3) Commuting `∂_t` and `D_z`: if `u` is jointly `C^1` on `(-1,2) × Phase`, `∂_t u = g` with `g_t` differentiable and `D_z g`
jointly continuous, then `∂_t (D_z u) = D_z g`.  Route: for `h` small, `u(t+h,z) - u(t,z) = ∫_0^h g(t+σ,z) dσ`; both sides are
differentiable in `z` (the left with derivative `D_zu(t+h,z) - D_zu(t,z)`); differentiate the right under the integral
(`hasFDerivAt_integral_of_continuousOn_fderiv` / interval version, `D_z g` jointly continuous hence bounded on compacts);
uniqueness of the derivative; then FTC at `h = 0` with the continuity of `D_z g`.  [~90 lines] -/
theorem ex_comm_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u g : ℝ → Phase → W}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => u s z) (g t z) t)
    (hgd : ∀ t ∈ Ioo (-1 : ℝ) 2, Differentiable ℝ (g t))
    (hgc : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (g p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => fderiv ℝ (u s) z) (fderiv ℝ (g t) z) t := by
  sorry

/-- (J4) TRANSPORT GAIN: one more joint derivative from the transport equation `∂_t u = b - D_z u (a)`.
Hypotheses: `u ∈ JointW (k-1)`, `a ∈ JointP (k-1)`, `b ∈ JointW (k-1)`; `ZReg k c u` (`u_t ∈ C^k` with `D_z^j u`, `j ≤ k`, jointly continuous
and weighted-bounded; the induction below applies the statement to `w = D_z u` with `ZReg (k-1) c w`).  Conclusion: `u ∈ JointW c' k`, `0 < c' ≤ c` (the weight degrades because `|a| ≲ 1 + ‖z‖`).
Proof by induction on `k ≥ 1` (vector valued `W` is needed for the induction):
`k = 1`: `D u(t,z)(τ,ζ) = τ (b - D_zu(a)) + D_zu ζ` is jointly continuous, and a function with continuous partial
derivatives is `C^1` (`hasStrictFDerivAt_uncurry_coprod` / `contDiffOn_succ_iff_fderiv`).
`k → k+1`: `u ∈ JointW (k)` by the case `k`; the function `w = D_z u : ℝ → Phase → (Phase →L W)` satisfies
`∂_t w = b_w - D_z w (a)` with `b_w = D_z b - w ∘ D a` (J3, plus `fderiv` of the product `D_zu(a)`), `b_w ∈ JointW (k-1)`;
induction hypothesis gives `w ∈ JointW k`, hence `D u = w ∘ (ζ - τ a) + τ b` is `C^k`.  Weighted bounds of the joint derivatives:
`norm_iteratedFDeriv_comp_le` / `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` on `D u = B(w, M)` with
`M(t,z)(τ,ζ) = ζ - τ a(t,z)`, `B` the evaluation `(Phase →L W) × Phase → W`; losses are powers of `(1 + ‖z‖)`.
[~150 lines; the longest item of this stream; split as (i) qualitative joint `C^k`, (ii) weights] -/
theorem ex_transport_gain {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 < c) {u b : ℝ → Phase → W} {a : ℝ → Phase → Phase}
    (hu : JointW c (k - 1) u) (hb : JointW c (k - 1) b) (ha : JointP (k - 1) a) (hz : ZReg k c u)
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => u s z) (b t z - fderiv ℝ (u t) z (a t z)) t) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' k u := by
  sorry

/-- The transport field of the Vlasov equation: `a(t,z) = (v, E_t(x))`.  [`JointP` from `JointB` of `E`: the first component is
linear, and `‖iteratedFDeriv‖` of the pair is bounded by the sum.  ~30 lines] -/
theorem ex_jointP_vlasov {f : ℝ → Phase → ℝ} {k : ℕ} (hE : JointB k (fun t x => E f t x)) :
    JointP k (fun t z => (z.2, E f t z.1)) := by
  sorry

/-- (J5) `z`-regularity data of `f` from the ladder: `LS f φ 4` gives (`vlasov_flow_jet` with `β = 0` after `jet_mono_exponent`, then
`ex_density_jet` with `m = 4, β = 0`, then `jet_to_contDiff` (G11) on the index `TI`) that `f_t ∈ C^4`, all `D_z^j f` are jointly
continuous on `[-1,2] × Phase` (hence on `(-1,2) × Phase`) with `‖D^j f_t‖ ≤ K e^{-c‖z‖}`.  [~50 lines of glue] -/
theorem ex_zreg {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hL : LS f φ 4) :
    ∃ c : ℝ, 0 < c ∧ ZReg 4 c f := by
  sorry

/-- (J6) Monotonicity in the weight (`e^{-c‖z‖} ≤ e^{-c'‖z‖}` for `c' ≤ c`).  [~25 lines] -/
theorem jointW_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c c' : ℝ} (hc : c' ≤ c) {k : ℕ}
    {u : ℝ → Phase → W} (h : JointW c k u) : JointW c' k u := by
  sorry

/-- (J6') Same for `ZReg`, also lowering the order.  [~25 lines] -/
theorem zreg_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c c' : ℝ} (hc : c' ≤ c) {n N : ℕ}
    (hn : n ≤ N) {u : ℝ → Phase → W} (h : ZReg N c u) : ZReg n c' u := by
  sorry

/-- (J7) One stage `k → k+1` of the joint ladder for `f` itself: `JointW c k f` (`1 ≤ k ≤ 3`) and `ZReg c f` give
`JointW c' (k+1) f`.  Glue: J2 (`JointB k E`), `ex_jointP_vlasov`, J4 with `W = ℝ`, `b = 0` (`JointW` of `0` is trivial),
`a = (v, E)`, and the equation in the form J0 (`b - D_zf(a) = -D_z f (a)`).  [~25 lines] -/
theorem ex_joint_stage {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hz : ZReg 4 c f) (hk : JointW c k f) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' (k + 1) f := by
  sorry

/-- (J8) Joint `C^4` of `f` with weighted bounds: three applications of J7 starting from J1 (this one is proved here). -/
theorem ex_joint_smooth {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∃ c : ℝ, 0 < c ∧ JointW c 4 f := by
  obtain ⟨c0, hc0, hz0⟩ := ex_zreg hS (ex_ladder_four hS)
  have hM1 : MS f φ 1 := by
    obtain ⟨C, hC⟩ := (ex_ladder_four hS).1
    exact ⟨C, fun t ht => ⟨⟨(hC t ht).1.1.of_le (by norm_num), fun j hj => (hC t ht).1.2 j (by omega)⟩,
      fun s hs => ⟨((hC t ht).2 s hs).1.of_le (by norm_num),
        fun j hj1 hj2 => ((hC t ht).2 s hs).2 j hj1 (by omega)⟩⟩⟩
  obtain ⟨c1, hc1, hJ1⟩ := ex_joint_one hS hM1
  set c := min c0 c1 with hcdef
  have hcpos : 0 < c := lt_min hc0 hc1
  have hz : ZReg 4 c f := zreg_mono (min_le_left _ _) le_rfl hz0
  have hJ1' : JointW c 1 f := jointW_mono (min_le_right _ _) hJ1
  obtain ⟨c2, hc2, hle2, hJ2⟩ := ex_joint_stage hS.sol hcpos le_rfl (by norm_num) hz hJ1'
  obtain ⟨c3, hc3, hle3, hJ3⟩ :=
    ex_joint_stage hS.sol hc2 (by norm_num) (by norm_num) (zreg_mono hle2 le_rfl hz) hJ2
  obtain ⟨c4, hc4, hle4, hJ4⟩ :=
    ex_joint_stage hS.sol hc3 (by norm_num) (by norm_num) (zreg_mono hle3 le_rfl (zreg_mono hle2 le_rfl hz)) hJ3
  exact ⟨c4, hc4, hJ4⟩

end StreamJ

/-! ## STREAM A (assembly): score, and the final deduction of `example_data_class`
Files `Final/Example/Score.lean`, `Final/Example/Assembly.lean`. -/

section StreamA

/-- (A1) Formula for the score: `log f_t = ℓ ∘ φ_{0,t}` with `ℓ = log exampleDensity` (B2, `Real.log` of the composite; positivity
D2), so the `v`-gradient at `z` is the Riesz representative of `Dℓ(φ z) ∘ Dφ(z) ∘ inr` (chain rule, `HasFDerivAt.comp`;
`gradient f x = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f x)` by definition).  [~40 lines] -/
theorem ex_score_formula {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    (hM : MS f φ 1) {t : ℝ} (ht : t ∈ I2) (z : Phase) :
    score f t z = -((InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t z)).comp
        ((fderiv ℝ (φ 0 t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)))) := by
  sorry

/-- (A2) Bounds of the score: `Ξ_t(z) = (Dℓ ∘ φ_{0,t})(z) ∘ (Dφ_{0,t}(z) ∘ inr)` is a bilinear expression of `Dℓ ∘ φ` and `Dφ`;
`‖D^j (Dℓ ∘ φ)‖ ≤ C` for `j ≤ 3` by `norm_iteratedFDeriv_comp_le` (needs `‖D^{i} Dℓ‖ = ‖D^{i+1}ℓ‖ ≤ C`, `i ≤ 3`, D4, and
`‖D^i φ‖ ≤ C`, `i ≤ 3`), `‖D^j (Dφ)‖ = ‖D^{j+1}φ‖ ≤ C` for `j ≤ 3` (this is where `MS f φ 4` is used); product rule bound
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`; the Riesz map `toDual.symm` is a linear isometry equivalence
(`LinearIsometryEquiv.norm_iteratedFDeriv_comp_left`).  [~80 lines] -/
theorem ex_score_bounds {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    (hM : MS f φ 4) :
    ∃ C : ℝ, ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C := by
  sorry

/-- (A3) Density decay in the form used by `RepulsiveData` (this one is proved here, from V1 and `LS f φ 4`). -/
theorem ex_density_decay_sum {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  obtain ⟨C, c, hc, H⟩ := ex_density_decay hS (m := 4) (by norm_num) le_rfl (ex_ladder_four hS).1
  refine ⟨max C 1, c / 2, lt_max_of_lt_right one_pos, by positivity, fun t ht z j hj => ?_⟩
  have h1 := (H t ht).2 j (by omega) z
  have h2 : expW c z ≤ Real.exp (-(c / 2) * (‖z.1‖ + ‖z.2‖)) := by
    unfold expW
    apply Real.exp_le_exp.mpr
    have : ‖z.1‖ + ‖z.2‖ ≤ 2 * ‖z‖ := by
      rw [Prod.norm_def]
      have := le_max_left ‖z.1‖ ‖z.2‖
      have := le_max_right ‖z.1‖ ‖z.2‖
      linarith
    nlinarith
  calc ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := h1
    _ ≤ max C 1 * expW c z := by
        apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 1 * Real.exp (-(c / 2) * (‖z.1‖ + ‖z.2‖)) := by
        apply mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_right _ _))

/-- (A4) Field and score bounds in the form used by `RepulsiveData` (proved here from `LS f φ 4` and A2). -/
theorem ex_field_score_final {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (E f t) z.1‖ + ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C := by
  obtain ⟨CE, hCE⟩ := (ex_ladder_four hS).1
  obtain ⟨CS, hCS⟩ := ex_score_bounds hS (ex_ladder_four hS).1
  refine ⟨|CE| + |CS| + 1, by positivity, fun t ht z j hj => ?_⟩
  have h1 := (hCE t ht).1.2 j (by omega) z.1
  have h2 := hCS t ht z j hj
  have := le_abs_self CE
  have := le_abs_self CS
  linarith

/-- (A5) THE ASSEMBLY (proved here).  Window `T = 1`, `pad = 1/2`, i.e. `paddedWindow 1 (1/2) = (-1/2, 3/2) ⊂ (-1, 2) ⊂ [-1, 2]`.
Part A supplies: positivity (`vpSolution_pos`), integrability (`hf.integrable`), mass one (`vp_mass_eq_one`), the equation (`hf.equation`;
`E f t z.1` is `selfField 1 f t z.1` by `rfl`).  Streams V, J, A supply the rest. -/
theorem example_data_class_of_plan {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ T pad C c : ℝ, RepulsiveData T pad C c f := by
  obtain ⟨M, hM⟩ := ex_isShortDatum
  obtain ⟨φ, hS⟩ := ex_setup hf h0
  obtain ⟨c1, hc1, hJ⟩ := ex_joint_smooth hS
  obtain ⟨C2, c2, hC2, hc2, hdec⟩ := ex_density_decay_sum hS
  obtain ⟨C3, hC3, hfs⟩ := ex_field_score_final hS
  have hω : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hwin : ∀ t ∈ paddedWindow 1 (1 / 2), t ∈ I2 ∧ t ∈ Ioo (-1 : ℝ) 2 := by
    intro t ht
    simp only [paddedWindow, mem_Ioo] at ht
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  refine ⟨1, 1 / 2, max C2 C3, c2, ?_⟩
  exact
    { T_pos := one_pos
      pad_pos := by norm_num
      C_pos := lt_max_of_lt_left hC2
      c_pos := hc2
      smooth := by
        refine hJ.1.mono ?_
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        exact ⟨(hwin t ht).2, hz⟩
      positive := fun t _ z => CoulombCutoff.vpSolution_pos hω hM hf h0 t z
      probability := fun t _ => ⟨hf.integrable t, CoulombCutoff.vp_mass_eq_one hω hM hf h0 t⟩
      equation := fun t _ z => hf.equation t z.1 z.2
      density_derivatives := fun t ht z j hj => by
        refine (hdec t (hwin t ht).1 z j hj).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      field_score_derivatives := fun t ht z j hj =>
        (hfs t (hwin t ht).1 z j hj).trans (le_max_right _ _) }

/-- (A6) FE6, exactly as stated in `FinalProofs.lean`, restated with the library names (this is `example_data_class`). -/
theorem example_data_class_plan {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ T pad C c : ℝ, RepulsiveData T pad C c f :=
  example_data_class_of_plan hf h0

end StreamA

end RepulsiveChaos.ExampleSplit
