module

public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S2Log.FixedTime
public import CoulombCutoff.Short.S3Product.Defs
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.VP.Transport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Averaging along pairs of characteristics: context and primitives

Shared definitions of rev4 §4 (`sec:average`, L494-747), nodes A.S4.1 (definitions), used by all
`S4Average` files.  Realises `K^τ := χ(|·|/τ) K_ε`, `U := U^{K^τ}`, the primitives `P^l`, `B^l`
(`eq:primitive`, printed (4.1)), `g^l = ∇_v P^l`.

Lean form.  The data of §4 (`ω`, the profile `χ`, the family `ψ`, the solution `f` and its
characteristics `φ`) are bundled in `AvgCtx`; the hypotheses (classical solution, `eq:bounds` on
`[-1, T+1]` through `VPBounds`, `ψ` bounded `C¹`) are `AvgCtx.Admissible`; `AvgCtx.Fits` also fixes
`χ`, `ω`.  Every statement of `S4Average` has the quantifier shape
`∀ χ ω T c' C Ψ, ∃ constants, ∀ A, ∃ N₀, ∀ N ≥ N₀, ∀ c fitting, ...`: constants and `N₀` depend on
the profile, `ω, T`, the data bounds `c', C` (from `eq:bounds`) and `Ψ`, never on `f`, `ψ`, `φ`.
Here `≲` of the paper (constant and a fixed power of `log N`) is an explicit `∃ C κ` with bound
`C (log N)^κ`.  The scales `τ, m, ε, p, M, D₀, r₀` are those of `Conventions` and `S3Product`.
The path `z_s = φ_{t+s,t}(z)` is `AvgCtx.pathAt`.  `ψ` is the arbitrary family of Proposition 3
(not the score), so `U` carries both centrings; the paper's statements are for the score but use
only the properties listed here (Q3).

Differs from the paper: `χ` is `C²` (paper: smooth); the primitive for a general kernel `Q`
(`primPQ`) is also defined, for the shell decomposition of `eq:caps`; division by `l = 0` is junk
and every statement takes `0 < l`.

Main declarations: `IsCutoffProfile`, `AvgCtx`, `AvgCtx.Ktau`, `AvgCtx.primPQ`, `AvgCtx.primP`,
`AvgCtx.primB`, `gradV`, `AvgCtx.gP`, `forceDefect_eq_sum_Cik`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The cut-off profile `χ`: smooth non-increasing, `1` on `(-∞, 1]`, `0` on `[2, ∞)`
(rev4 L497; A.S4.1). -/
structure IsCutoffProfile (χ : ℝ → ℝ) : Prop where
  /-- Regularity (`C²`; the paper says smooth). -/
  contDiff : ContDiff ℝ 2 χ
  /-- Non-increasing. -/
  antitone : Antitone χ
  /-- `χ = 1` on `(-∞, 1]`. -/
  eq_one : ∀ s, s ≤ 1 → χ s = 1
  /-- `χ = 0` on `[2, ∞)`. -/
  eq_zero : ∀ s, 2 ≤ s → χ s = 0

/-- A profile exists (A.S4.1). -/
theorem exists_cutoffProfile : ∃ χ : ℝ → ℝ, IsCutoffProfile χ := by
  refine ⟨fun s => Real.smoothTransition (2 - s), ?_, ?_, ?_, ?_⟩
  · have h : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.smoothTransition (2 - s)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    exact h.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  · intro a b hab
    exact Real.smoothTransition.monotone (by linarith)
  · intro s hs
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The data of §4: sign `ω`, profile `χ`, family `ψ`, solution `f`, characteristics `φ`
(`φ s t z` = position at time `s` of the characteristic through `z` at time `t`). -/
structure AvgCtx where
  /-- Sign of the interaction. -/
  ω : ℝ
  /-- The profile `χ`. -/
  χ : ℝ → ℝ
  /-- The family `ψ_t` of Proposition 3. -/
  ψ : ℝ → Phase → Pos
  /-- The Vlasov solution. -/
  f : ℝ → Phase → ℝ
  /-- Its characteristics. -/
  φ : ℝ → ℝ → Phase → Phase

/-- Hypotheses of §4 on `[-1, T+1]`: classical solution, its characteristics, `eq:bounds`
(through `VPBounds ω f t c' C`), `ψ` bounded `C¹` with bound `Ψ`. -/
structure AvgCtx.Admissible (c : AvgCtx) (T c' C Ψ : ℝ) : Prop where
  /-- `f` is a classical solution. -/
  sol : IsClassicalVPSolution c.ω c.f
  /-- `φ` are its characteristics. -/
  char : IsVlasovCharacteristic c.ω c.f c.φ
  /-- `eq:bounds` on `[-1, T+1]`. -/
  bounds : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), VPBounds c.ω c.f t c' C
  /-- `ψ` is a bounded `C¹` family. -/
  psi : IsBoundedC1Family T Ψ c.ψ

/-- The context has profile `χ`, sign `ω` and is admissible with the data bounds. -/
def AvgCtx.Fits (c : AvgCtx) (χ : ℝ → ℝ) (ω T c' C Ψ : ℝ) : Prop :=
  c.χ = χ ∧ c.ω = ω ∧ c.Admissible T c' C Ψ

/-- `K^τ := χ(|x|/τ) K_ε` with `τ = N^{-2/15}`, `ε = N^{-51/100}` (rev4 L497; A.S4.1). -/
noncomputable def AvgCtx.Ktau (c : AvgCtx) (N : ℕ) (x : Pos) : Pos :=
  c.χ (‖x‖ / tauScale N) • maxCutoffKernel c.ω (shortCutoff N) x

/-- The doubly centred kernel `U^Q_t` of the context, `μ_t = f_t dz`, `ψ = ψ_t`. -/
noncomputable def AvgCtx.Ukernel (c : AvgCtx) (Q : Pos → Pos) (t : ℝ) : Phase → Phase → ℝ :=
  UQ (vlasovMeasure c.f t) (c.ψ t) Q

/-- The position `z_s = φ_{t+s,t}(z)` along the characteristic (rev4 L505). -/
noncomputable def AvgCtx.pathAt (c : AvgCtx) (t s : ℝ) (z : Phase) : Phase := c.φ (t + s) t z

/-- `P^l` for a general kernel `Q`: `N⁻¹ ∫_0^l (1 - s/l) U^Q_{t+s}(z_s, z'_s) ds`
(`eq:primitive`; A.S4.1). -/
noncomputable def AvgCtx.primPQ (c : AvgCtx) (Q : Pos → Pos) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l,
    (1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z')

/-- `B^l` for a general kernel `Q`: `(N l)⁻¹ ∫_0^l U^Q_{t+s}(z_s, z'_s) ds` (`eq:primitive`). -/
noncomputable def AvgCtx.primBQ (c : AvgCtx) (Q : Pos → Pos) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z')

/-- The uncentred part of `P^l`: `N⁻¹ ∫_0^l (1 - s/l) h^Q_{t+s}(z_s, z'_s) ds` (used in `eq:caps`,
"the uncentred terms vanish without a visit"). -/
noncomputable def AvgCtx.primPUncQ (c : AvgCtx) (Q : Pos → Pos) (N : ℕ) (l t : ℝ)
    (z z' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l,
    (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z')

/-- The uncentred part of `B^l`: `(N l)⁻¹ ∫_0^l h^Q_{t+s}(z_s, z'_s) ds`. -/
noncomputable def AvgCtx.primBUncQ (c : AvgCtx) (Q : Pos → Pos) (N : ℕ) (l t : ℝ)
    (z z' : Phase) : ℝ :=
  ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z')

/-- `P^l` of `eq:primitive` (kernel `K^τ`; A.S4.1). -/
noncomputable def AvgCtx.primP (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  c.primPQ (c.Ktau N) N l t z z'

/-- `B^l` of `eq:primitive` (kernel `K^τ`; A.S4.1). -/
noncomputable def AvgCtx.primB (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  c.primBQ (c.Ktau N) N l t z z'

/-- Gradient in the velocity of the first variable: `(∇_v F)(z, z')` (A.S4.1). -/
noncomputable def gradV (F : Phase → Phase → ℝ) (z z' : Phase) : Pos :=
  gradient (fun v : Pos => F (z.1, v) z') z.2

/-- `g^l_{zz'} := ∇_v P^l` (derivative in the first velocity; rev4 L507; A.S4.1). -/
noncomputable def AvgCtx.gP (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) : Pos :=
  gradV (c.primP N l t) z z'

/-- `ΔF_i = ∑_{k ≠ i} C_{ik}` for `N ≥ 2` (rev4 L467-471, R4.3.4): the link between
`forceDefect` (S2) and `Cik` (S3) used in `eq:translation` and `eq:last`. -/
theorem forceDefect_eq_sum_Cik (ω : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN : 2 ≤ N) (t : ℝ)
    (Z : Config N) (i : Fin N) :
    forceDefect ω f t Z i = ∑ k ∈ Finset.univ.erase i, Cik ω f t Z i k := by
  have hne : ∀ k ∈ Finset.univ.erase i, Cik ω f t Z i k =
      (N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)
        - ((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1 := fun k hk => by
    simp [Cik, Ne.symm (Finset.ne_of_mem_erase hk)]
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [Finset.sum_congr rfl hne, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_sub (by omega), Nat.cast_one,
    mul_inv_cancel₀ hN1, one_smul]
  rfl
/-- `h^Q` is jointly measurable for measurable `ψ`, `Q`. -/
theorem measurable_hQ (ψ : Phase → Pos) (Q : Pos → Pos) (hψ : Measurable ψ) (hQ' : Measurable Q) :
    Measurable (fun p : Phase × Phase => hQ ψ Q p.1 p.2) := by
  unfold hQ
  have h1 : Measurable (fun p : Phase × Phase => ψ p.1 - ψ p.2) :=
    (hψ.comp measurable_fst).sub (hψ.comp measurable_snd)
  have h2 : Measurable (fun p : Phase × Phase => Q (p.1.1 - p.2.1)) :=
    hQ'.comp ((measurable_fst.fst).sub (measurable_snd.fst))
  exact Measurable.inner h1 h2

/-- `h^Q` is bounded for bounded `ψ`, `Q`. -/
theorem abs_hQ_le (ψ : Phase → Pos) (Q : Pos → Pos) {Bψ BQ : ℝ} (hψb : ∀ z, ‖ψ z‖ ≤ Bψ)
    (hQb : ∀ x, ‖Q x‖ ≤ BQ) (z z' : Phase) : |hQ ψ Q z z'| ≤ (Bψ + Bψ) * BQ := by
  unfold hQ
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine mul_le_mul ?_ (hQb _) (norm_nonneg _) ?_
  · exact (norm_sub_le _ _).trans (add_le_add (hψb _) (hψb _))
  · have := (norm_nonneg _).trans (hψb z); linarith

/-- Additivity of `h^Q` in `Q`. -/
theorem hQ_add (ψ : Phase → Pos) (Q₁ Q₂ : Pos → Pos) (z z' : Phase) :
    hQ ψ (fun x => Q₁ x + Q₂ x) z z' = hQ ψ Q₁ z z' + hQ ψ Q₂ z z' := by
  unfold hQ; rw [inner_add_right]

/-- Linearity of `Q ↦ U^Q` (used to split `K_ε = K^τ + (K_ε - K^τ)` in the assembly), for bounded
measurable `ψ` and kernels `Q₁, Q₂`. -/
theorem UQ_add (μ : Measure Phase) [IsProbabilityMeasure μ] (ψ : Phase → Pos) (Q₁ Q₂ : Pos → Pos)
    (hψ : Measurable ψ) (hψb : ∃ B, ∀ z, ‖ψ z‖ ≤ B) (h₁ : Measurable Q₁) (h₁b : ∃ B, ∀ x, ‖Q₁ x‖ ≤ B)
    (h₂ : Measurable Q₂) (h₂b : ∃ B, ∀ x, ‖Q₂ x‖ ≤ B) (z z' : Phase) :
    UQ μ ψ (fun x => Q₁ x + Q₂ x) z z' = UQ μ ψ Q₁ z z' + UQ μ ψ Q₂ z z' := by
  obtain ⟨Bψ, hBψ⟩ := hψb
  obtain ⟨B₁, hB₁⟩ := h₁b
  obtain ⟨B₂, hB₂⟩ := h₂b
  -- integrability of the slices and of the projections
  have slice1 : ∀ (Q : Pos → Pos) (BQ : ℝ), Measurable Q → (∀ x, ‖Q x‖ ≤ BQ) → ∀ w : Phase,
      Integrable (fun w' => hQ ψ Q w w') μ := by
    intro Q BQ hQm hQb w
    refine Integrable.of_bound (C := (Bψ + Bψ) * BQ) ?_ (Filter.Eventually.of_forall fun w' => ?_)
    · exact ((measurable_hQ ψ Q hψ hQm).comp (measurable_prodMk_left (x := w))).aestronglyMeasurable
    · exact abs_hQ_le ψ Q hBψ hQb w w'
  have slice2 : ∀ (Q : Pos → Pos) (BQ : ℝ), Measurable Q → (∀ x, ‖Q x‖ ≤ BQ) → ∀ w' : Phase,
      Integrable (fun w => hQ ψ Q w w') μ := by
    intro Q BQ hQm hQb w'
    refine Integrable.of_bound (C := (Bψ + Bψ) * BQ) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((measurable_hQ ψ Q hψ hQm).comp (measurable_prodMk_right (y := w'))).aestronglyMeasurable
    · exact abs_hQ_le ψ Q hBψ hQb w w'
  have proj : ∀ (Q : Pos → Pos) (BQ : ℝ), Measurable Q → (∀ x, ‖Q x‖ ≤ BQ) →
      Integrable (fun w => projSecond μ (hQ ψ Q) w) μ := by
    intro Q BQ hQm hQb
    refine Integrable.of_bound (C := (Bψ + Bψ) * BQ) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (MeasureTheory.StronglyMeasurable.integral_prod_right' (measurable_hQ ψ Q hψ hQm).stronglyMeasurable).aestronglyMeasurable
    · unfold projSecond
      refine (norm_integral_le_of_norm_le_const (C := (Bψ + Bψ) * BQ) (Filter.Eventually.of_forall fun w' => ?_)).trans (by simp)
      exact abs_hQ_le ψ Q hBψ hQb w w'
  unfold UQ projFirst projSecond
  simp_rw [hQ_add]
  rw [integral_add (slice2 _ _ h₁ hB₁ z') (slice2 _ _ h₂ hB₂ z'),
    integral_add (slice1 _ _ h₁ hB₁ z) (slice1 _ _ h₂ hB₂ z)]
  have := integral_add (proj _ _ h₁ hB₁) (proj _ _ h₂ hB₂)
  unfold projSecond at this
  simp_rw [integral_add (slice1 _ _ h₁ hB₁ _) (slice1 _ _ h₂ hB₂ _)] at *
  rw [this]
  ring

/-- The sum over pairs `∑_{i<j} F(z_i, z_j)` (A.S4.6, `eq:pairs`). -/
noncomputable def pairwiseSum {N : ℕ} (F : Phase → Phase → ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, F (Z i) (Z j)

/-- The relative position `R_s = x_s - x'_s` of two characteristics (rev4 L523; A.S4.3). -/
noncomputable def AvgCtx.relPos (c : AvgCtx) (t s : ℝ) (z z' : Phase) : Pos :=
  (c.pathAt t s z).1 - (c.pathAt t s z').1

/-- The relative velocity `\dot R_s = v_s - v'_s` (rev4 L523; A.S4.3). -/
noncomputable def AvgCtx.relVel (c : AvgCtx) (t s : ℝ) (z z' : Phase) : Pos :=
  (c.pathAt t s z).2 - (c.pathAt t s z').2

/-- `⟨u⟩ = (1 + |u|²)^{1/2}` (rev4 L539). -/
noncomputable def angleBr (u : Pos) : ℝ := Real.sqrt (1 + ‖u‖ ^ 2)

/-- The sum `∑_{i≠j∈𝒢} ∑_{k≠i} g_{ij} · C_{ik}` for given arrays `g`, `C` (A.S4.16, A.S4.22). -/
noncomputable def lastSumOf {N : ℕ} (g : Fin N → Fin N → Pos) (C : Fin N → Fin N → Pos)
    (𝒢 : Finset (Fin N)) : ℝ :=
  ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ Finset.univ.erase i, inner ℝ (g i j) (C i k)

/-- The `j = k` part of `eq:last` (A.S4.17): `∑_{i ≠ j ∈ 𝒢} g_{ij} · C_{ij}`. -/
noncomputable def AvgCtx.lastSumDiag (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (𝒢 : Finset (Fin N)) : ℝ :=
  ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (Cik c.ω c.f t Z i j)

/-- The `j ≠ k` part of `eq:last` (A.S4.19-21): `∑_{i ≠ j ∈ 𝒢} ∑_{k ∉ {i,j}} g_{ij} · C_{ik}`. -/
noncomputable def AvgCtx.lastSumTriple (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (𝒢 : Finset (Fin N)) : ℝ :=
  ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (Cik c.ω c.f t Z i k)

/-- The sum of `eq:last` (rev4 (4.10); A.S4.22): `∑_{i,j∈𝒢, i≠j} ∑_{k≠i} g^τ_{ij} · C_{ik}`. -/
noncomputable def AvgCtx.lastSum (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (𝒢 : Finset (Fin N)) : ℝ :=
  lastSumOf (fun i j => c.gP N (tauScale N) t (Z i) (Z j)) (fun i k => Cik c.ω c.f t Z i k) 𝒢

/-- Colour classes of a 2-colouring `ξ`: `I = {ξ = false}`, `J = {ξ = true}` (rev4 L694-696). -/
def colourClass {N : ℕ} (ξ : Fin N → Bool) (b : Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => ξ i = b)

/-- `a_i := ∑_{k∈I} C_{ik}` (rev4 L700). -/
noncomputable def AvgCtx.aVec (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (I : Finset (Fin N))
    (i : Fin N) : Pos :=
  ∑ k ∈ I, Cik c.ω c.f t Z i k

/-- `X(z) := ∑_{i∈I∩𝒢} g^τ(z_i, z) · a_i`, so that `X_j = X(z_j)` (rev4 L699-701). -/
noncomputable def AvgCtx.Xfun (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (I 𝒢 : Finset (Fin N))
    (z : Phase) : ℝ :=
  ∑ i ∈ I ∩ 𝒢, inner ℝ (c.gP N (tauScale N) t (Z i) z) (c.aVec N t Z I i)

/-- The colour sum `∑_{j∈J∩𝒢} X_j` for the colouring `ξ` (rev4 L699). -/
noncomputable def AvgCtx.colourSum (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (ξ : Fin N → Bool)
    (𝒢 : Finset (Fin N)) : ℝ :=
  ∑ j ∈ colourClass ξ true ∩ 𝒢, c.Xfun N t Z (colourClass ξ false) 𝒢 (Z j)

end CoulombCutoff
