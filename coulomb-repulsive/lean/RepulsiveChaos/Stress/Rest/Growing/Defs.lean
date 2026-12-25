module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.Rest.Budgets

/-! # Growing work: definitions moved verbatim from `Stress/Work.lean` (which imports this file), plus the
blueprint helpers `chordPt`, `hessNN`, `scalarK`, `scalarKDeriv` (`harness/blueprint/lean/StressRest.lean`, Part D). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

def GrowingList {n : ℕ} (p : StressParams) (m : ℝ → Finset (Fin n)) : Prop :=
  (∀ s t, s ∈ Icc 0 p.T → t ∈ Icc 0 p.T → s ≤ t → m s ⊆ m t) ∧
    ∀ i, MeasurableSet {t | t ∈ Icc 0 p.T ∧ i ∈ m t}

noncomputable def growingImpulse {n : ℕ} (p : StressParams) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) : ℝ :=
  ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
    dimForce p (relR a t i j)*‖relV a t i j‖

noncomputable def growingExterior {n : ℕ} (p : StressParams) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) : ℝ :=
  ∫ t in Icc 0 p.T, ∑ i ∈ m t,
    ‖dimAccel p a t i-(∑ j ∈ (m t).filter (fun j => i ≠ j),
      dimForce p (relR a t i j) • relN a t i j)‖

noncomputable def velGrad (g : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  gradient (fun v => g (t,(z.1,v))) z.2

noncomputable def velHess (g : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) : Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v => velGrad g t (z.1,v)) z.2

/-- The derivatives actually used in III:eq:score. No bound on g or D_v g. -/
def StressScore (p : StressParams) (C : ℝ) (g : ℝ × Phase → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2) ∧
    ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) ∧
    ∀ t ∈ Icc 0 p.T, ∀ z : Phase,
      ‖velHess g t z‖ +
      ‖fderiv ℝ (fun v => velHess g t (z.1,v)) z.2‖ +
      (1+p.T)*(‖fderiv ℝ (fun x => velGrad g t (x,z.2)) z.1‖ +
        ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,z) (1,(z.2,0))‖) ≤ C

noncomputable def signedGrowingWork {n : ℕ} (p : StressParams) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) (g : ℝ × Phase → ℝ) : ℝ :=
  ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
    dimForce p (relR a t i j) * inner ℝ (relN a t i j)
      (velGrad g t (a.x t i,a.v t i)-velGrad g t (a.x t j,a.v t j))

noncomputable def workScale (p : StressParams) (delta' : ℝ) : ℝ :=
  (logScale p.N+(p.N:ℝ)^delta')*(Real.sqrt p.lam*(p.k:ℝ)^(3/2:ℝ)+p.lam*(p.k:ℝ)^2)


/-- The chord point `(x_u, v_u)` at time `t` (blueprint helper). -/
noncomputable def chordPt {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) (u : ℝ) : Phase :=
  (chord u (a.x t i) (a.x t j), chord u (a.v t i) (a.v t j))

/-- `⟨n, D_v²g(t, x_u, v_u) n⟩` with `n = relN` (blueprint helper). -/
noncomputable def hessNN {n : ℕ} (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) (u : ℝ) : ℝ :=
  inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (relN a t i j))

/-- The scalar of III:eq:scalar without `c(r)`: `K(t) = ψ(w) ∫_0^1 ⟨n, D_v²g n⟩ du` (blueprint helper). -/
noncomputable def scalarK {n : ℕ} (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  stressPsi (relV a t i j) * ∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u

/-- Explicit `t`-derivative of `scalarK` (blueprint helper). -/
noncomputable def scalarKDeriv {n : ℕ} (p : StressParams) (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i - dimAccel p a t j) *
      (∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u) +
    stressPsi (relV a t i j) * ∫ u in Icc (0 : ℝ) 1,
      (inner ℝ (relN a t i j)
          (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
            (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))) (relN a t i j)) +
        2 * inner ℝ (velHess g t (chordPt a t i j u) (relN a t i j)) ((relR a t i j)⁻¹ • perpV a t i j))

end RepulsiveChaos
