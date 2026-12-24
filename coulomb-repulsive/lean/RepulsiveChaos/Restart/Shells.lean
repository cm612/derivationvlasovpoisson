module
public import RepulsiveChaos.Restart.Shell.Base
public import RepulsiveChaos.Restart.Shell.TinyBall
public import RepulsiveChaos.Restart.Shell.Assembly
public import RepulsiveChaos.Restart.Shell.Taylor.ShellAssembly

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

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
  exact restart_shell_decompose_assembly δ σ χ hχ hδ hδ' hσ hσ'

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
  exact primitive_tiny_ball_assembly δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh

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
  exact shell_taylor_proof δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh

end RepulsiveChaos
