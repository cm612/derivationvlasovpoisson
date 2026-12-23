module
public import RepulsiveChaos.Stress.Pressure

@[expose] public section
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

/-- D14: Corollary growing. Input is proved by G13. All constants are fixed before
the trajectories, the increasing sublist and the test. -/
theorem growing_work_bound (D Delta sigma B delta' Cinput Cscore : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hscore : 0 ≤ Cscore) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      growingImpulse p a m ≤ C*Real.sqrt p.lam*(p.k:ℝ)^2 ∧
      ∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        |signedGrowingWork p a m g| ≤ C*workScale p delta' := by
  sorry

noncomputable def freeCoordinate (T t : ℝ) (z : Phase) : Phase :=
  (T⁻¹ • (z.1-t • z.2),z.2)

noncomputable def phaseEuclideanNorm (z : Phase) : ℝ :=
  Real.sqrt (‖z.1‖^2+‖z.2‖^2)

noncomputable def positiveBump (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1+(phaseEuclideanNorm z)^2))

structure RemovableBumps where
  m : ℕ
  center : Fin m → Phase
  removal : Fin m → ℝ
  bump : Fin m → Phase → ℝ

def RemovableBumps.Valid (p : StressParams) (C : ℝ) (b : RemovableBumps) : Prop :=
  b.m ≤ p.k ∧ (∀ i, b.removal i ∈ Icc 0 p.T) ∧
  (∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (b.center i-b.center j)) ∧
  ∀ i, ContDiff ℝ 3 (b.bump i) ∧
    (∀ z, 20 < phaseEuclideanNorm z → b.bump i z=0) ∧
    ∀ z j, j ≤ 3 → ‖iteratedFDeriv ℝ j (b.bump i) z‖ ≤ C

noncomputable def removableTest (p : StressParams) (b : RemovableBumps) (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then b.bump i (freeCoordinate p.T tz.1 tz.2-b.center i) else 0

noncomputable def removableMajorant (p : StressParams) (b : RemovableBumps) (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then positiveBump (freeCoordinate p.T tz.1 tz.2-b.center i) else 0

/-- D15: arbitrary removals, including coincident times and entries (integrated
work independent of values at finitely many event times). Exterior impulse
bound comes from B5 after rescaling. -/
theorem removable_work_bound (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k:ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C*workScale p delta' := by
  sorry

end RepulsiveChaos
