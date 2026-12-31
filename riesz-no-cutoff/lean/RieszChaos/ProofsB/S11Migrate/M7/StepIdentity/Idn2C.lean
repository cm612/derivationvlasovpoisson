module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn2B

/-! # Linearity, boundary values and the forcing of the step identities (IDN part B, file C)

Generic `mathcalTsGen` rules for jointly `C¹` integrands (sum, difference, scalar,
velocity/position components, chain rule), the offset-zero values of the paths, and the
identification of the derivative forcing of one background update with `m7BackgroundStepDeriv`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Additivity of `mathcalTsGen`. -/
theorem idnb_tsGen_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {G₁ G₂ : ℝ → ℝ → Config N → E}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (h₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2))
    (h₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G₂ p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => G₁ σ r Z' + G₂ σ r Z') =
      mathcalTsGen α T N s u Z G₁ + mathcalTsGen α T N s u Z G₂ := by
  rw [idnb_tsGen_eq hs (h₁.add h₂), idnb_tsGen_eq hs h₁, idnb_tsGen_eq hs h₂]
  have d₁ : DifferentiableAt ℝ (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2) (s, u, Z) :=
    (h₁.differentiable (by norm_num)) _
  have d₂ : DifferentiableAt ℝ (fun p : ℝ × ℝ × Config N => G₂ p.1 p.2.1 p.2.2) (s, u, Z) :=
    (h₂.differentiable (by norm_num)) _
  have hfd : fderiv ℝ (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2 + G₂ p.1 p.2.1 p.2.2)
      (s, u, Z) = fderiv ℝ (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2) (s, u, Z) +
        fderiv ℝ (fun p : ℝ × ℝ × Config N => G₂ p.1 p.2.1 p.2.2) (s, u, Z) :=
    fderiv_add d₁ d₂
  rw [hfd]
  rfl

/-- Subtraction for `mathcalTsGen`. -/
theorem idnb_tsGen_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {G₁ G₂ : ℝ → ℝ → Config N → E}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (h₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2))
    (h₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G₂ p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => G₁ σ r Z' - G₂ σ r Z') =
      mathcalTsGen α T N s u Z G₁ - mathcalTsGen α T N s u Z G₂ := by
  rw [idnb_tsGen_eq hs (h₁.sub h₂), idnb_tsGen_eq hs h₁, idnb_tsGen_eq hs h₂]
  have d₁ : DifferentiableAt ℝ (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2) (s, u, Z) :=
    (h₁.differentiable (by norm_num)) _
  have d₂ : DifferentiableAt ℝ (fun p : ℝ × ℝ × Config N => G₂ p.1 p.2.1 p.2.2) (s, u, Z) :=
    (h₂.differentiable (by norm_num)) _
  have hfd : fderiv ℝ (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2 - G₂ p.1 p.2.1 p.2.2)
      (s, u, Z) = fderiv ℝ (fun p : ℝ × ℝ × Config N => G₁ p.1 p.2.1 p.2.2) (s, u, Z) -
        fderiv ℝ (fun p : ℝ × ℝ × Config N => G₂ p.1 p.2.1 p.2.2) (s, u, Z) :=
    fderiv_sub d₁ d₂
  rw [hfd]
  rfl

/-- Scalar multiples for `mathcalTsGen`. -/
theorem idnb_tsGen_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {G : ℝ → ℝ → Config N → E} (c : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => c • G σ r Z') =
      c • mathcalTsGen α T N s u Z G :=
  idnb_tsGen_clm (c • ContinuousLinearMap.id ℝ E) hs hG

/-- The velocity component commutes with `mathcalTsGen`. -/
theorem idnb_tsGen_vel {α T s u : ℝ} {N : ℕ} {Z : Config N}
    {G : ℝ → ℝ → Config N → Phase}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => velocity (G σ r Z')) =
      velocity (mathcalTsGen α T N s u Z G) :=
  idnb_tsGen_clm (ContinuousLinearMap.snd ℝ Pos Pos) hs hG

/-- The position component commutes with `mathcalTsGen`. -/
theorem idnb_tsGen_pos {α T s u : ℝ} {N : ℕ} {Z : Config N}
    {G : ℝ → ℝ → Config N → Phase}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => position (G σ r Z')) =
      position (mathcalTsGen α T N s u Z G) :=
  idnb_tsGen_clm (ContinuousLinearMap.fst ℝ Pos Pos) hs hG

/-- The position of a mark under `mathcalTsGen`: its velocity. -/
theorem idnb_tsGen_pos_mark {α T s u : ℝ} {N : ℕ} {Z : Config N} (k : Fin N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    mathcalTsGen α T N s u Z (fun _ _ Z' => position (Z' k)) = velocity (Z k) := by
  have h := idnb_tsGen_clm (α := α) (T := T) (N := N) (s := s) (u := u) (Z := Z)
    (ContinuousLinearMap.fst ℝ Pos Pos) (G := fun _ _ Z' => Z' k) hs (by fun_prop)
  have h2 := idnb_tsGen_mark (α := α) (T := T) (s := s) (u := u) (Z := Z) k hs
  change mathcalTsGen α T N s u Z (fun _ _ Z' => (ContinuousLinearMap.fst ℝ Pos Pos) (Z' k)) = _
  rw [h, h2]
  rfl

/-- Continuity in the offset variable of `mathcalTsGen` of a jointly `C¹` integrand. -/
theorem idnb_tsGen_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T s : ℝ} {N : ℕ} {Z : Config N} {G : ℝ → ℝ → Config N → E}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    Continuous (fun r : ℝ => mathcalTsGen α T N s r Z G) := by
  have h : (fun r : ℝ => mathcalTsGen α T N s r Z G) = fun r : ℝ =>
      fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, r, Z)
        ((1 : ℝ), (-1 : ℝ), idnb_dir α N Z) :=
    funext (fun r => idnb_tsGen_eq hs hG)
  rw [h]
  exact idnb_cont_fderiv_line hG s Z _

/-- The background path at offset zero is the initial configuration. -/
theorem idnb_bg_zero {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {n N : ℕ} {i j : Fin N} (s : ℝ) (hid : ∀ z : Phase, Φ s s z = z) :
    ∀ (t : ℕ) (k : Fin N) (Z : Config N),
      backgroundPath α χ row Φ n s N i j t k 0 Z = Z k := by
  intro t
  induction t with
  | zero =>
    intro k Z
    show independentPath Φ s 0 (Z k) = Z k
    unfold independentPath
    simp [hid]
  | succ t _ih =>
    intro k Z
    by_cases hk : k = i ∨ k = j
    · simp only [backgroundPath, dif_pos hk]
      unfold independentPath
      simp [hid]
    · simp only [backgroundPath, dif_neg hk]
      unfold integralUpdate
      simp
      exact Prod.mk.eta

/-- The tested path at offset zero is the initial mark. -/
theorem idnb_tp_zero {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {n N : ℕ} {i j start : Fin N} (s : ℝ) (hid : ∀ z : Phase, Φ s s z = z) :
    ∀ (t : ℕ) (Z : Config N),
      testedPath α χ row Φ n s N i j start t 0 Z = Z start := by
  intro t
  induction t with
  | zero =>
    intro Z
    show independentPath Φ s 0 (Z start) = Z start
    unfold independentPath
    simp [hid]
  | succ t _ih =>
    intro Z
    unfold testedPath integralUpdate
    simp
    exact Prod.mk.eta

/-- The velocity of one background update, written with the integrand. -/
theorem idnb_bg_fun_vel {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {n N : ℕ} {i j : Fin N} {t : ℕ} {k : Fin N} (hk : ¬ (k = i ∨ k = j)) :
    (fun σ r Z' => velocity (backgroundPath α χ row Φ n σ N i j (t + 1) k r Z')) =
      fun σ r Z' => velocity (Z' k) + ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row Φ n N i j t k σ q Z' := by
  funext σ r Z'
  simp only [backgroundPath, dif_neg hk]
  rfl

/-- The position of one background update, written with the integrand. -/
theorem idnb_bg_fun_pos {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {n N : ℕ} {i j : Fin N} {t : ℕ} {k : Fin N} (hk : ¬ (k = i ∨ k = j)) :
    (fun σ r Z' => position (backgroundPath α χ row Φ n σ N i j (t + 1) k r Z')) =
      fun σ r Z' => position (Z' k) + ∫ r' in (0 : ℝ)..r,
        (velocity (Z' k) + ∫ q in (0 : ℝ)..r', idnb_rhsB α χ row Φ n N i j t k σ q Z') := by
  funext σ r Z'
  simp only [backgroundPath, dif_neg hk]
  rfl

end RieszChaos.ProofsB.S11Migrate.M7
