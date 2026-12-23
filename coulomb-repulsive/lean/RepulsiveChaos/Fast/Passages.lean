module
public import RepulsiveChaos.Fast.Metric

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

noncomputable def localCountM {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), (1+scaledR a H τ i j)^(-3:ℝ)

def fastPassage {n : ℕ} (p : StressParams) (a : StressPaths n) (H c : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  ell p H*(e.2-e.1)*(∫ τ in Icc e.1 e.2, localCountM a H τ i+localCountM a H τ j) ≤ c

def fastExteriorGood {n : ℕ} (a : StressPaths n) (H c : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  (e.2-e.1)*(∫ τ in Icc e.1 e.2, (‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2) ≤ c

noncomputable def activeFastDurationENN {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : ℝ≥0∞ := by
  classical
  exact ∑' e : ℝ × ℝ, if i ≠ j ∧ retainedExcursion a H s rho i j e ∧
    fastPassage p a H c i j e ∧ τ ∈ Ioo e.1 e.2 then ENNReal.ofReal (e.2-e.1) else 0

noncomputable def activeFastDuration {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : ℝ :=
  (activeFastDurationENN p a H s rho c τ i j).toReal

/-- V2/D2: at most one active complete excursion at an interior time. -/
theorem active_duration_finite {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c τ : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) (i j : Fin n) :
    activeFastDurationENN p a H s rho c τ i j < ⊤ := by
  sorry

noncomputable def fastDirection {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  ‖scaledW a H τ i j‖⁻¹ • scaledW a H τ i j

noncomputable def impactParameter {n : ℕ} (a : StressPaths n) (H : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : ℝ :=
  sSup ((fun τ => crossNorm (relX a (τ/H) i j) (fastDirection a H τ i j)) '' Icc e.1 e.2)

/-- F8a: rank bound and two row sums, valid also at interval endpoints (open
interiors used). At most one active excursion per pair. -/
theorem fast_ranks (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      p.D=D → StressData p a → ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
      (∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C/Real.sqrt (ell p H*m)) ∧
      ell p H*(∑ j, activeFastDuration p a H s rho c τ i j) ≤ C*Real.sqrt (ell p H*p.k) ∧
      ell p H*(∑ j, (activeFastDuration p a H s rho c τ i j)^2) ≤ C*logScale p.N := by
  sorry

/-- F8a: discarded exterior-heavy passages cost only the indicated impulse.
D2 ensures pointwise count and frame weight summability. -/
theorem fast_exterior_discard (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests
      (fun i j e => fastPassage p a H c i j e ∧ ¬fastExteriorGood a H c i j e) ≤
      ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)*budgetE a s/H) := by
  sorry

/-- F8a: fixed absolute c small enough for fast oscillation/mean-speed estimate.
The dichotomy G1 (`long_or_fast`) holds for every `c > 0`; G13 must use the `c` of
`fast_passage_bound`, not the one chosen here. -/
theorem fast_speed_geometry :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → p.sigma ≤ 1/2 → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ (i j : Fin n) (e : ℝ × ℝ),
    i ≠ j → retainedExcursion a H s rho i j e → fastPassage p a H c i j e →
    fastExteriorGood a H c i j e →
    (∀ τ ∈ Icc e.1 e.2, 1/(C*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖ ∧
      ‖scaledW a H τ i j‖ ≤ C/(e.2-e.1) ∧ ‖scaledW a H τ i j‖ ≤ 2) ∧
    (∀ τ τ' : ℝ, τ ∈ Icc e.1 e.2 → τ' ∈ Icc e.1 e.2 →
      ‖scaledW a H τ i j-scaledW a H τ' i j‖ ≤ 1/(8*(e.2-e.1))) := by
  sorry

/-- F8b: impact parameter and direction derivative, on nonzero-speed excursions.
Use with F8a; integral is genuine on compact e. -/
theorem impact_geometry {n : ℕ} (a : StressPaths n) (H : ℝ) (hH : 0 < H)
    (s rho C : ℝ) (hC : 1 ≤ C) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (p : StressParams) (ha : StressData p a) (hs : s ∈ Icc 0 p.T)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j)
    (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1/(C*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖) :
    ∃ τ₀ ∈ Icc e.1 e.2, scaledR a H τ₀ i j ≤ impactParameter a H i j e ∧
    impactParameter a H i j e+excursionDirection a H i j e ≤
      12*C*(∫ τ in Icc e.1 e.2,
        crossNorm (relX a (τ/H) i j) (scaledW a H τ i j) +
          ‖deriv (fun u => fastDirection a H u i j) τ‖) := by
  sorry

noncomputable def stressYVec {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : Pos :=
  if i=j then 0 else Real.sqrt (scaledStress p a H τ i j) • scaledN a H τ i j

/-- F8c: weighted triple tensor estimate, including repeated indices.
This is finite algebra; row/column caps supplied by F8a. -/
theorem weighted_triple_tensor {m : ℕ} (V : Fin m → Pos) (y : Fin m → Fin m → Pos)
    (qij : Fin m → Fin m → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hy : ∀ i, y i i=0) (hys : ∀ i j, y j i = -y i j)
    (hq : ∀ i j, 0 ≤ qij i j)
    (hr : ∀ i, (∑ j, qij i j) ≤ L)
    (hc : ∀ j, (∑ i, qij i j) ≤ L) :
    let A := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)
    let S := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (y i j)
    (∑ i, ∑ j, ∑ l, qij i j*crossNorm (V i-V j) (y i l)) ≤
      12*L*Real.sqrt (mixedTrace A S) := by
  sorry

/-- F8b–c: internal rotation price after using line/plane pressure D10–D12.
c is chosen with the speed geometry estimate (F8a). -/
theorem fast_impact_budget (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
    rho ∈ Icc (1/2:ℝ) 1 →
      ENNReal.ofReal (ell p H) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
          fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e)
        else 0) ≤ ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2)) := by
  sorry

/-- F8: complete fast passage bound, uniform over each level, scale, finite family.
Positive c from F8a–c. D3a, line/plane estimates and F7 prove the bound. -/
theorem fast_passage_bound (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → ∀ (P : CoordinateProj d) H s rho,
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2)) := by
  sorry

end RepulsiveChaos
