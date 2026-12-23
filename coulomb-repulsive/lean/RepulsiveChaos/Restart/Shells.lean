module
public import RepulsiveChaos.Step.Comparison

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Shell of the actual near force. The exceptional interface shell at epsilon
is represented separately. All support/envelope facts are proved for this
decomposition, never assumed for the headline. -/
structure RestartShell where
  r : ℝ
  kernel : Pos → Pos
  crossesCore : Bool

def RestartShell.Valid (δ σ : ℝ) (N : ℕ) (C : ℝ) (sh : RestartShell) : Prop :=
  0 < sh.r ∧ sh.r ≤ radiusR δ N ∧ (N:ℝ)^(-5:ℝ) ≤ sh.r ∧
  Continuous sh.kernel ∧ (∀ x, sh.kernel (-x) = -sh.kernel x) ∧
  (∀ x, 4*sh.r < ‖x‖ → sh.kernel x = 0) ∧
  (∀ x, ‖sh.kernel x‖ ≤ C/(max sh.r (coreRadius δ N))^2) ∧
  (sh.crossesCore = true ↔ sh.r = coreRadius δ N) ∧
  (∀ x, ‖x‖ < sh.r/4 → sh.kernel x=0) ∧
  ContDiffOn ℝ 2 sh.kernel {x | ‖x‖ ≠ coreRadius δ N} ∧
  (sh.crossesCore = false → ContDiff ℝ 2 sh.kernel) ∧
  (∀ x, x ≠ 0 → ‖x‖ ≠ coreRadius δ N →
    ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDeriv ℝ n sh.kernel x‖ ≤ C/(sh.r^n*(max sh.r (coreRadius δ N))^2)) ∧
  (∀ x y, ‖sh.kernel x-sh.kernel y‖ ≤ C*‖x-y‖/(sh.r*(max sh.r (coreRadius δ N))^2))

/-- L2: finite smooth radial partition with a single cutoff-interface shell,
plus residual supported in the innermost ball. Exact identity of forces. -/
theorem restart_shell_decompose (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ m : ℕ, (m:ℝ) ≤ C*logScale N ∧
      ∃ sh : Fin m → RestartShell, (∀ k, (sh k).Valid δ σ N C) ∧
        ∃ K₀ : Pos → Pos, Continuous K₀ ∧
          (∀ x, K₀ (-x) = -K₀ x) ∧
          (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) ∧
          (∀ x, ‖K₀ x‖ ≤ C*(coreRadius δ N)^(-2:ℝ)) ∧
          (∀ x, nearForce χ δ σ N x = K₀ x+∑ k, (sh k).kernel x) := by
  sorry

noncomputable def lagStart (δ : ℝ) (N : ℕ) (late : Bool) : ℝ :=
  if late then radiusR δ N else 0

noncomputable def lagEnd (δ : ℝ) (N : ℕ) (late : Bool) : ℝ :=
  if late then avgTau δ N else radiusR δ N

noncomputable def shellU (δ : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  charge N*r/(max r (coreRadius δ N))^2

noncomputable def shellEll (δ : ℝ) (N : ℕ) (late : Bool) (r : ℝ) : ℝ :=
  r/lagEnd δ N late

noncomputable def shellMass (δ : ℝ) (N : ℕ) (late : Bool) (r : ℝ) : ℝ :=
  (N:ℝ)*lagEnd δ N late*r^2

noncomputable def shellPrimitive (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')

noncomputable def relRefPos (φ : ℝ → ℝ → Phase → Phase)
    (t u : ℝ) (z z' : Phase) : Pos := (φ (t+u) t z).1-(φ (t+u) t z').1

noncomputable def relRefVel (φ : ℝ → ℝ → Phase → Phase)
    (t u : ℝ) (z z' : Phase) : Pos := (φ (t+u) t z).2-(φ (t+u) t z').2

noncomputable def shellVisit (δ : ℝ) (N : ℕ) (late : Bool)
    (r ball : ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  shellMass δ N late r/N + r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    (if ‖relRefPos φ t u z z'‖ ≤ ball*r then
      shellEll δ N late r+min 1 (r+‖relRefVel φ t u z z'‖) else 0)

noncomputable def shellAnnulus (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (ball : ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (z z' : Phase) (w : ℝ) : ℝ :=
  if sh.crossesCore then sh.r⁻¹ *
    ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      (if |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧
          ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
        shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0)
  else 0

noncomputable def shellTaylorCost (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (ball : ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (z z' : Phase) (w : ℝ) : ℝ :=
  shellU δ N sh.r*w*(min w 1*shellVisit δ N late sh.r ball φ t z z' +
    shellAnnulus δ N late sh ball φ t z z' (min w 1))

noncomputable def stepUnscale (N : ℕ) (e : Phase) : Phase :=
  (spacingD N • e.1,e.2)

/-- Genuine scaled derivative in the first mark; at exceptional reference pairs
the default fderiv is not used as a genuine derivative (see shell_taylor). -/
noncomputable def shellGradient (δ : ℝ) (N : ℕ) (late : Bool)
    (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : Phase →L[ℝ] ℝ :=
  fderiv ℝ (fun e : Phase =>
    shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z') 0

/-- L2: the discarded smallest ball of the exact partition has negligible
primitive sum, uniformly in all arrays by the co-moving visit bound A02. -/
theorem primitive_tiny_ball (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ K₀ : Pos → Pos,
    Continuous K₀ → (∀ x, K₀ (-x) = -K₀ x) →
    (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) →
    (∀ x, ‖K₀ x‖ ≤ Csh*(coreRadius δ N)^(-2:ℝ)) →
    ∀ Z : Config N, ∀ S : Finset (Fin N),
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        |primitiveP f φ K₀ N (avgTau δ N) t (Z i) (Z j)|) ≤
          C*likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  sorry

/-- L2/L3 (D25): visit and Taylor envelope, with transition annulus.
The scaled first variation is genuine almost everywhere under both product
marks, not assumed at a physical core kink. The reference flow can hit zero. -/
theorem shell_taylor (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ B ball small : ℝ, 0 < B ∧ 1 ≤ ball ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let U := shellU δ N sh.r
      let ell := shellEll δ N late sh.r
      let m := shellMass δ N late sh.r
      let P := shellPrimitive δ N late sh f φ t
      let I := shellVisit δ N late sh.r ball φ t
      let M := shellTaylorCost δ N late sh ball φ t
      let g := shellGradient δ N late sh f φ t
      (∀ z z', 0 ≤ I z z' ∧ I z z' ≤ B ∧ |P z z'| ≤ B*U*I z z') ∧
      (∀ z z' e : Phase, |g z z' e| ≤ B*U*(‖e‖/ell)*I z z') ∧
      (∀ z, Integrable (I z) (markLaw f t) ∧
        (∫ z', I z z' ∂markLaw f t) ≤ B*m/N) ∧
      (∀ w ∈ Icc 0 1, ∀ z,
        Integrable (fun z' => shellAnnulus δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellAnnulus δ N late sh ball φ t z z' w ∂markLaw f t) ≤ B*w*m/N) ∧
      (∀ z z' w, 0 ≤ w → 0 ≤ M z z' w ∧ M z z' w ≤ B*U*w*I z z') ∧
      (∀ z w, 0 ≤ w → Integrable (fun z' => M z z' w) (markLaw f t) ∧
        (∫ z', M z z' w ∂markLaw f t) ≤ B*U*w^2*m/N) ∧
      (∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        HasFDerivAt (fun e : Phase => P (zz.1+stepUnscale N e) zz.2)
          (g zz.1 zz.2) 0 ∧
        ‖g zz.1 zz.2‖ ≤ B*(U/ell)*I zz.1 zz.2 ∧
        ∀ e e' : Phase, (‖e‖+‖e'‖)/ell ≤ small →
          |P (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') - P zz.1 zz.2 -
              g zz.1 zz.2 e - g zz.2 zz.1 e'| ≤
            B*M zz.1 zz.2 ((‖e‖+‖e'‖)/ell)) := by
  sorry

end RepulsiveChaos
