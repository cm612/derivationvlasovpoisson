import RepulsiveChaos.Restart.Shell.Taylor.GramAssembly
import RepulsiveChaos.Restart.Shell.Taylor.SliceDiff
import RepulsiveChaos.Restart.Shell.Taylor.KernelTaylor
import RepulsiveChaos.Restart.Shell.Taylor.RowC2

/-!
# Split of ST11 (`shell_taylor_remainder_ae`) into eight lemmas at a fixed lag

Both marks are moved at once; no mixed second difference occurs.  Notation at the lag `u`, `s = t+u`:
`p = φ s t z`, `q = φ s t z'`, `p' = φ s t (z+U e)`, `q' = φ s t (z'+U e')`, `δp = Dφ(z)(U e)`, `X = (p-q).1`,
`L = lagEnd`, `ell = r/L`, `n = ‖e‖+‖e'‖ = w ell`, `M = max r core`; hence `L n = w r`, and `ell ≤ 1`.
The annulus window: each mark moves its position by at most `D ‖e‖ + exp((1+C)L) L ‖e‖ ≤ 3 L ‖e‖` for large `N` (`shell_flow_pos`,
`L → 0`), so `|‖X'‖-‖X‖| ≤ 3 w r ≤ ball r w`.  The constant of `reference_flow_C11` does not enter the window.
-/

namespace RepulsiveChaos.ShellTaylorSplit
open MeasureTheory Set Filter Topology
open Classical

/-- Row function of the shell kernel. -/
noncomputable def rowR (f : ℝ → Phase → ℝ) (K : Pos → Pos) (s : ℝ) (z : Phase) : ℝ :=
  ∫ w, pairScore f K s z w ∂markLaw f s

/-- Displacement of the reference point, to first order. -/
noncomputable def flowLin (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t u : ℝ) (z e : Phase) : Phase :=
  fderiv ℝ (φ (t+u) t) z (stepUnscale N e)

/-- First variation in the first mark of the centred score at the lag `u`. -/
noncomputable def lagLin (f : ℝ → Phase → ℝ) (K : Pos → Pos) (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t u : ℝ)
    (z z' e : Phase) : ℝ :=
  let p := φ (t+u) t z
  let q := φ (t+u) t z'
  let d := flowLin N φ t u z e
  inner ℝ (fderiv ℝ (score f (t+u)) p d) (K (p.1-q.1)) +
    inner ℝ (score f (t+u) p - score f (t+u) q) (fderiv ℝ K (p.1-q.1) d.1) -
    fderiv ℝ (rowR f K (t+u)) p d

/-- (TS1) Pure algebra: second-order remainder of `⟨S p - S q, K (p.1-q.1)⟩`.  Write `Σ = S p - S q`, `Σ' = S p' - S q'`; the difference is
`⟨Σ', K(X')-K X-A(X'-X)⟩ + ⟨Σ', A(X'-X-h₁)⟩ + ⟨Σ'-Σ, A h₁⟩ + ⟨Σ'-Σ-(a-b), K X⟩`. [30 lines] -/
theorem pair_taylor_algebra (Sg Sg' a b k k' : Pos) (A : Pos →L[ℝ] Pos) (h h₁ : Pos) :
    |inner ℝ Sg' k' - inner ℝ Sg k - (inner ℝ (a-b) k + inner ℝ Sg (A h₁))| ≤
      ‖Sg'‖*‖k'-k-A h‖ + ‖Sg'‖*(‖A‖*‖h-h₁‖) + ‖Sg'-Sg‖*(‖A‖*‖h₁‖) + ‖Sg'-Sg-(a-b)‖*‖k‖ := by
  sorry

/-- (TS2) Displacements at every lag of the window, for large `N`: position `≤ 3 L ‖e‖` (from `shell_flow_pos`: `exp((1+C)L) ≤ 2`), full
`≤ Λ ‖e‖` (`shell_flow_lip`), second-order remainder `≤ Λ L² ‖e‖²` (`reference_flow_C11`, `‖(U e).1‖+u‖(U e).2‖ ≤ 2 L ‖e‖`). [80 lines] -/
theorem flow_displacement (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ z e : Phase,
        t+u ∈ paddedWindow T pad ∧
        ‖(φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z).1‖ ≤ 3*lagEnd δ N late*‖e‖ ∧
        ‖φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z‖ ≤ Λ*‖e‖ ∧
        ‖(flowLin N φ t u z e).1‖ ≤ Λ*lagEnd δ N late*‖e‖ ∧
        ‖flowLin N φ t u z e‖ ≤ Λ*‖e‖ ∧
        ‖φ (t+u) t (z+stepUnscale N e) - φ (t+u) t z - flowLin N φ t u z e‖ ≤
          Λ*(lagEnd δ N late)^2*‖e‖^2 := by
  sorry

/-- (TS3) Second-order remainder of a `C²` function along the flow: `H p' - H p - DH(p) δ` with `‖DH‖, ‖D²H‖ ≤ A`.
Use for `H = score f s` (`A = C`, `field_score_derivatives` with `j = 1, 2`) and `H = rowR` (`A = B r³/M²`, ST7). [40 lines] -/
theorem taylor_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : Phase → F) (hH : ContDiff ℝ 2 H) {A : ℝ}
    (h1 : ∀ z, ‖iteratedFDeriv ℝ 1 H z‖ ≤ A) (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 H z‖ ≤ A) (p p' d : Phase) :
    ‖H p' - H p - fderiv ℝ H p d‖ ≤ A*(‖p'-p-d‖+‖p'-p‖^2) := by
  sorry

/-- (TS4) Second-order remainder of the pair term at one lag off the kernel sphere.  If `‖X‖ > 5 r` all terms vanish (`‖X'-X‖ ≤ r/4`).
Otherwise TS1 with TS2, TS3, ST6 (`shell_kernel_taylor`), `‖DK X‖ ≤ B/(r M²)`, `‖K X‖ ≤ Csh/M²`,
`‖S p' - S q'‖ ≤ B (ell + min 1 (r+‖V‖))`, `‖Σ'-Σ‖ ≤ B n`, `n = w ell`, `ell ≤ 1`.  Annulus: `‖X'-X‖ ≤ 3 r w ≤ ball r w`. [150 lines] -/
theorem lag_pair_remainder (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ z z' e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
        ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N →
        let w := (‖e‖+‖e'‖)/shellEll δ N late sh.r
        let S := score f (t+u)
        let p := φ (t+u) t z
        let q := φ (t+u) t z'
        let d := flowLin N φ t u z e
        let d' := flowLin N φ t u z' e'
        |pairScore f sh.kernel (t+u) (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e')) -
            pairScore f sh.kernel (t+u) p q -
            (inner ℝ (fderiv ℝ S p d - fderiv ℝ S q d') (sh.kernel (p.1-q.1)) +
              inner ℝ (S p - S q) (fderiv ℝ sh.kernel (p.1-q.1) (d.1-d'.1)))| ≤
          B/(max sh.r (coreRadius δ N))^2*
            (w^2*(if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0) +
             w*(if sh.crossesCore = true ∧ |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0)) := by
  sorry

/-- (TS5) Remainder of the centred score at one lag: TS4 plus two row remainders (TS3 for `rowR`, ST7); the double mean cancels; the second slot is
`lagLin` with the marks exchanged (`K` odd, `DK` even, `pairScore` symmetric). [100 lines] -/
theorem lag_remainder (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ z z' e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
        ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N →
        let w := (‖e‖+‖e'‖)/shellEll δ N late sh.r
        |centredScore f sh.kernel (t+u) (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e')) -
            centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z') -
            lagLin f sh.kernel N φ t u z z' e - lagLin f sh.kernel N φ t u z' z e'| ≤
          B/(max sh.r (coreRadius δ N))^2*
            (w^2*sh.r^3 + w^2*(if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0) +
             w*(if sh.crossesCore = true ∧ |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0)) := by
  sorry

/-- (TS6) Identification of the gradient.  In the proof of ST10 replace `dominated_diffAt_zero` by its `HasFDerivAt` form
(`hasFDerivAt_integral_of_dominated_loc_of_lip` gives the value `∫ fderiv`), and compute the lag derivative by the chain rule. [150 lines] -/
theorem shellGradient_eq_integral (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, ∀ᵐ z' ∂markLaw f t,
        (∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))), ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N) ∧
        ∀ e : Phase,
          IntegrableOn (fun u => (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e)
            (Icc (lagStart δ N late) (lagEnd δ N late)) volume ∧
          shellGradient δ N late sh f φ t z z' e =
            charge N*∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e := by
  sorry

/-- (TS7) Integration of the bound of TS5 over the lags: `B U w (min w 1 · visit + annulus)`, for `0 ≤ w ≤ 1`:
`charge r³ L/M² = U · mass/N`, `charge/M² = U/r`, `0 ≤ 1-u/τ ≤ 1`. [80 lines] -/
theorem lag_cost_integral (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase, ∀ w ∈ Icc (0:ℝ) 1,
        let c : ℝ → ℝ := fun u => ((max sh.r (coreRadius δ N))^2)⁻¹*
            (w^2*sh.r^3 + w^2*(if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0) +
             w*(if sh.crossesCore = true ∧ |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0))
        IntegrableOn c (Icc (lagStart δ N late) (lagEnd δ N late)) volume ∧
        charge N*∫ u in Icc (lagStart δ N late) (lagEnd δ N late), c u ≤
          shellTaylorCost δ N late sh ball φ t z z' w := by
  sorry

/-- (TS8) `P z z' = P z' z` (`K` odd). [20 lines] -/
theorem shellPrimitive_symm (δ σ T pad Cdata cdata Csh : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (late : Bool) (sh : RestartShell) (hS : ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh) (z z' : Phase) :
    shellPrimitive δ N late sh f φ t z z' = shellPrimitive δ N late sh f φ t z' z := by
  sorry

/-- (ST11) from TS5, TS6 at `(z,z')` and at `(z',z)` (`Measure.ae_prod_mem_iff`/`Measure.prod_swap` for the exceptional sets), TS7.
The integrand of `shellPrimitive` is integrable (`slicePsi_cont`). [100 lines] -/
theorem shell_taylor_remainder_ae (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        ∀ e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
          |shellPrimitive δ N late sh f φ t (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') -
              shellPrimitive δ N late sh f φ t zz.1 zz.2 -
              shellGradient δ N late sh f φ t zz.1 zz.2 e -
              shellGradient δ N late sh f φ t zz.2 zz.1 e'| ≤
            B*shellTaylorCost δ N late sh ball φ t zz.1 zz.2
              ((‖e‖+‖e'‖)/shellEll δ N late sh.r) := by
  sorry

end RepulsiveChaos.ShellTaylorSplit
