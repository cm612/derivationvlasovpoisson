module
public import RepulsiveChaos.Restart.Shells

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- A_{ik} from the endpoint array at b alone; forward uses a→b, backward
b→a. φ group law identifies the forward endpoint representation with
fullImpulse. -/
noncomputable def impulseAtEnd (δ σ : ℝ) (N : ℕ) (back : Bool)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (a b : ℝ) (z z' : Phase) : Phase :=
  let start := if back then b else a
  let finish := if back then a else b
  ∫ u in start..finish,
    let v := charge N • coreForce (coreRadius δ N) σ
        ((φ u b z).1-(φ u b z').1) -
      ((N:ℝ)-1)⁻¹ • E f u (φ u b z).1
    (((finish-u)/spacingD N) • v,v)

abbrev FlaggedImpulse := Phase × ℝ

noncomputable def clipImpulse (ell bound : ℝ) (A : Phase) : FlaggedImpulse :=
  if ‖A‖ ≤ ell+2*bound then (A,0) else (0,ell)

noncomputable def coefficient {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (a b : ℝ) (Z : Config N) (J : Finset (Fin N)) (i : Fin N) : FlaggedImpulse :=
  ∑ j ∈ J.filter (fun j => j ≠ i),
    clipImpulse ell bound (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))

noncomputable def gradGram (N : ℕ) (μ : Measure Phase)
    (g : Phase → Phase → Phase →L[ℝ] ℝ) (z z' : Phase) : ℝ :=
  (N:ℝ)*∫ w, ‖g z w‖*‖g z' w‖ ∂μ

/-- L4: coefficient bounds on a prescribed source class; the geometric
omissions may be taken common to colour classes, with centred exterior
tests imposed separately. C4,C7,C8, P1,P2; no conditioning on selected lists. -/
theorem clipped_coefficient_test (δ σ T pad Cdata cdata a₀ Cstep : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCstep : 0 < Cstep) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back : Bool, ∀ ell : ℝ, (N:ℝ)^(-6:ℝ) ≤ ell → ell ≤ 1 →
    ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖ ≤
          C*logScale N^K*(ell+likelihoodScale δ N*(spacingD N)^2)) ∧
        (∑ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
          C*logScale N^K*spacingD N := by
  sorry

/-- L5: measurable genuine scaled gradient representative, centred in the
fresh second mark, plus both conditional absolute row bounds and Gram.
L3's a.e. differentiation is used with Fubini and dominated convergence. -/
theorem shell_gradient_gram (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ late : Bool,
    ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let g := shellGradient δ N late sh f φ t
      let μ := markLaw f t
      Measurable (Function.uncurry g) ∧
      (∀ z, Integrable (g z) μ ∧ (∫ z', g z z' ∂μ) = 0) ∧
      (∀ z z', ‖g z z'‖ ≤ C*shellU δ N sh.r/shellEll δ N late sh.r) ∧
      (∀ z, Integrable (fun z' => ‖g z' z‖) μ ∧
        (N:ℝ)*((∫ z', ‖g z z'‖ ∂μ)+(∫ z', ‖g z' z‖ ∂μ)) ≤
          C*(lagEnd δ N late)^2) ∧
      (∀ z z', gradGram N μ g z z' ≤ C*coreM δ N*(lagEnd δ N late)^3) ∧
      ∀ z, Integrable (gradGram N μ g z) μ ∧
        (N:ℝ)*(∫ z', gradGram N μ g z z' ∂μ) ≤ C*(lagEnd δ N late)^4 := by
  sorry

/-- L6: repeated source, with past and future visits on same reference array.
This is an unrestricted two-mark expectation, with the clipping flag included. -/
theorem repeated_source_mass (δ σ T pad Cdata cdata Csh ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) (hball : 0 < ball) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let I := shellVisit δ N late sh.r ball φ b
      let μ := markLaw f b
      (N:ℝ)^2*(∫ z, ∫ z', (U/ell)*I z z' *
        ‖clipImpulse ell (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b z z')‖ ∂μ ∂μ) ≤
        C*logScale N^K*(spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
  sorry

/-- L6/L7: simultaneous signed first variation and positive Taylor remainder
on each product endpoint array. Coefficients use ALL sources. Source colours
are handled inside proof via fixed list tests (P5), not included in hypotheses.
The constants `B, C, K` of the retained list do not depend on the size `Cdel, Kdel` of the further deletions: L8 intersects the lists
of `O(log N)` shells and deletes whole components, so `Cdel, Kdel` are chosen after `C, K`; only the gain `γ` and `N₀` depend on them. -/
theorem shell_variation_test (δ σ T pad Cdata cdata a₀ Csh ball C₁ : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCsh : 0 < Csh) (hball : 0 < ball) (hC₁ : 0 < C₁) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K : ℕ, ∀ (Cdel : ℝ) (Kdel : ℕ), 0 < Cdel → ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let m := shellMass δ N late sh.r
      let g := shellGradient δ N late sh f φ b
      let I := shellVisit δ N late sh.r ball φ b
      let M := shellTaylorCost δ N late sh ball φ b
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S₀ : Finset (Fin N),
        ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ C*logScale N^K*(1+m)) ∧
        ∀ S ⊆ S₀, ((S₀.card-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
          let coef := coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z Finset.univ
          ((back = false) →
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), g (Z i) (Z j) (coef i).1| ≤
              likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M (Z i) (Z j) (C₁*‖coef i‖/ell)) ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) ∧
          (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i),
            U*I (Z i) (Z j)/ell) ≤ C*logScale N^K*(coreM δ N*avgTau δ N+(avgTau δ N)^2)) := by
  sorry

end RepulsiveChaos
