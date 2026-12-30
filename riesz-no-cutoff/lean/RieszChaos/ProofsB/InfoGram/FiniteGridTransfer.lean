module

public import RieszChaos.ProofsB.InfoGram.FiniteTruncationInput
public import RieszChaos.ProofsB.InfoGram.FiniteAnchorFamily
public import RieszChaos.ProofsB.InfoGram.ActiveInitialScore
public import RieszChaos.Proofs.GoodPoints

/-! # Convergent smooth active charts for one genuine finite-regularity ensemble -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ContDiff

noncomputable def finiteGridActive {R : ℝ} {m : ℕ→ℕ}
    (j : ℕ) (p : DenseGridParams R m) (η : ParameterSpace (Fintype.card {z // z∈tbCentres R (m j)})) :
    DenseGridParams R m := Function.update p j η

structure FiniteGridTransfer (M : ℕ) (T R : ℝ) (m : ℕ→ℕ) (a : ℕ→ℝ)
    (X : DenseGridParams R m→FixedDatumRaw) (Y : ℕ→DenseGridParams R m→FixedDatumRaw) where
  Cstar : ℝ
  Cstar_pos : 0<Cstar
  finite : ∀ p,IsFiniteFixedDatum M T (X p)
  smooth : ∀ n p,IsSmoothFixedDatum T (Y n p)
  joint : ∀ s,Continuous (fun q : DenseGridParams R m×Phase=>fixedDatumProfile (X q.1) s q.2)
  joint_approx : ∀ n s,Continuous (fun q : DenseGridParams R m×Phase=>fixedDatumProfile (Y n q.1) s q.2)
  log_error : ∀ ε>0,∀ᶠ n in atTop,∀ p s z,
    |Real.log (fixedDatumProfile (X p) s z)-Real.log (fixedDatumProfile (Y n p) s z)|≤ε
  regular : ∀ j p N s choice,1≤N→
    PosteriorDerivativeBounds
      ⟨fun η=>fixedDatumProfile (X (finiteGridActive j p η)) 0,
        fun n t η=>fixedQ choice (fixedDatumProfile (X (finiteGridActive j p η))) n t⟩
      (a j) N s (m j) Cstar
  regular_approx : ∀ j n p N s choice,j<n→1≤N→
    PosteriorDerivativeBounds
      ⟨fun η=>fixedDatumProfile (Y n (finiteGridActive j p η)) 0,
        fun N t η=>fixedQ choice (fixedDatumProfile (Y n (finiteGridActive j p η))) N t⟩
      (a j) N s (m j) Cstar
  initial_score : ∀ j n p,j<n→
    let g (η : ParameterSpace (Fintype.card {z // z∈tbCentres R (m j)})) :=
      fixedDatumProfile (Y n (finiteGridActive j p η)) 0
    ∀ η∈doubledParameterBox (a j) _,∀ i z,
      fisherScore g (a j) η z i=bumpAt (m j) (tbCen R (m j) i) z-
        ∫ w,bumpAt (m j) (tbCen R (m j) i) w*g η w

theorem fixed_finite_active_eq_patch {R : ℝ} {m : ℕ→ℕ} (j : ℕ) (p : DenseGridParams R m)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R (m j)})) :
    finiteGridActive j p η=infoGram_patch_block j (fun l=>p l.1,η) := by
  funext l
  by_cases hl : l=j
  · subst l; simp [finiteGridActive,infoGram_patch_block]
  · simp [finiteGridActive,infoGram_patch_block,hl]

/-- Applying an active chart uses its exact initial law at time zero. -/
theorem fixed_finite_grid_chart_regularity {ell m : ℕ} {a D C₀ : ℝ}
    (ha : 0<a) (hD : 1≤D) (hC₀ : 0≤C₀)
    (g : ParameterSpace ell→ℝ→Phase→ℝ)
    (hPos : ∀ η t z,0<g η t z)
    (h₀ : paramLogDerivativeBound (fun η=>g η 0) a m C₀)
    (hJet : ∀ t,W1ParameterLogJets (fun η=>g η t) a (D*(m:ℝ)^9)) :
    ∀ N s choice,1≤N→PosteriorDerivativeBounds
      ⟨fun η=>g η 0,fun n t η=>fixedQ choice (g η) n t⟩ a N s m (C₀+6*D^3) :=
  fun N s choice hN=>w1_perturb_posterior_from_jets ha hC₀ hD s (fun η _=>hPos η s) h₀ (hJet s) choice N hN

end RieszChaos.ProofsB
