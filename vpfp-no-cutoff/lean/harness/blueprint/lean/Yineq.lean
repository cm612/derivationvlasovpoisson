import VPFPChaos.Hierarchy.InitialBound
import VPFPChaos.Hierarchy.WeakHier
import VPFPChaos.Hierarchy.Flux
import VPFPChaos.Hierarchy.Comparison
import VPFPChaos.Setting.Limit
/-! Statements for `Y_ineq` and `prop_weights` (HIERARCHY P1, P2), section "Assembly of P1 and P2" of HIERARCHY.md. -/
open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory
open scoped NNReal ENNReal

/-! ## File `Setting/Oddness.lean` -/
namespace VPFPChaos

/-- The potential is even off the periods. -/
theorem g_neg (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) : I.g (-x) = I.g x := by sorry

/-- The kernel is odd off the periods. -/
theorem K_neg (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) : I.K (-x) = -I.K x := by sorry

end VPFPChaos

namespace VPFPChaos.Hierarchy

/-! ## File `Hierarchy/WeightReg.lean` -/

/-- A smooth function which agrees with the potential at distance `≥ ρ` from the periods. -/
theorem exists_regPot (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ gt : Pos → ℝ, ContDiff ℝ (⊤ : ℕ∞) gt ∧ ∀ x, ρ ≤ Metric.infDist x I.geom.periods → gt x = I.g x := by sorry

/-- The weight `w_k` with the potential `g` replaced by `gt`. -/
noncomputable def wReg (G : Geometry) (gt : Pos → ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) : ℝ :=
  omegaFac G hk z * Real.exp (lam l0 κ t *
    (∑ i, ‖(z i).2‖ ^ 2 + 2 / (N : ℝ) * ∑ i, ∑ j, if i < j then gt ((z i).1 - (z j).1) else 0))

theorem wReg_pos (G : Geometry) (gt : Pos → ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) :
    0 < wReg G gt N hk l0 κ t z := by sorry

theorem wReg_contDiff (G : Geometry) {gt : Pos → ℝ} (hgt : ContDiff ℝ (⊤ : ℕ∞) gt) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ : ℝ) :
    ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => wReg G gt N hk l0 κ q.1 q.2 := by sorry

theorem wReg_eq (I : Interaction) {gt : Pos → ℝ} {ρ : ℝ} (hgt : ∀ x, ρ ≤ Metric.infDist x I.geom.periods → gt x = I.g x)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {z : Fin k → Phase} (hz : ∀ i j, i ≠ j → ρ ≤ rd I.geom (z i).1 (z j).1) :
    wReg I.geom gt N hk l0 κ t z = wk I N hk l0 κ t z := by sorry

/-- The bracket of `energy_inequality` for the weight `w_k` on good configurations. -/
theorem wReg_bracket_le (I : Interaction) (A Cs l0 κ : ℝ)
    (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ) (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ {k : ℕ} (hk : 0 < k), k ≤ N →
      ∀ (gt : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) gt →
      (∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ Real.log 2 / κ → ∀ (z : Fin k → Phase), GoodConf I A N z →
        (fderiv ℝ (fun r : ℝ => wReg I.geom gt N hk l0 κ r z) t 1 + (∑ i : Fin k,
            (inner ℝ (z i).2 (gradient (fun x => wReg I.geom gt N hk l0 κ t (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (intForce I N z i) (gradient (fun v => wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v))) (z i).2)
            + I.σ * Laplacian.laplacian (fun v => wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v))) (z i).2)))
              / wReg I.geom gt N hk l0 κ t z
          + (256 / 2) * ∑ i : Fin k,
              ‖gradient (fun v => Real.log (wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
          - 256 * Wk I.geom N k Cs z ≤ Cb * k := by sorry

/-! ## File `Hierarchy/JointDensity.lean` -/

/-- The surviving law is carried by the good configurations of the first `k` particles. -/
theorem muK_ae_good (I : Interaction) (N : ℕ) (A0 A M Cs : ℝ) {k : ℕ} (hk : k ≤ N) (ν : Measure (UH N)) [SFinite ν]
    {W : Measure C(ℝ≥0, Pos)} (_ : IsWienerMeasure W) {Zr : ℝ≥0 → Samp (UH N) N → Config N}
    (_ : ∀ p, Continuous fun t => Zr t p) (_ : ∀ t, Measurable[filt t] (Zr t)) (t : ℝ≥0) :
    ∀ᵐ z ∂(muK N I.ε A0 A M Cs I.geom ν W Zr hk t), GoodConf I A N z := by sorry

/-- A version of the density of `muK` which is jointly measurable, bounded, with compact support, and vanishes off the good configurations. -/
theorem exists_joint_density {ρ : ℝ} (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs : ℝ) (hCs : 0 ≤ Cs)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) (T : ℝ≥0) :
    ∃ g : ℝ → (Fin k → Phase) → ℝ, (Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2) ∧ (∀ t z, 0 ≤ g t z) ∧
      (∃ (Cg : ℝ) (𝒦 : Set (Fin k → Phase)), IsCompact 𝒦 ∧ ∀ t z, g t z ≤ Cg ∧ (z ∉ 𝒦 → g t z = 0)) ∧
      (∀ t z, ¬ GoodConf I A N z → g t z = 0) ∧
      ∀ t : ℝ≥0, t ≤ T → muK N I.ε A0 A M Cs I.geom ν W Zr hk t = volume.withDensity fun z => ENNReal.ofReal (g t z) := by sorry

/-- The flux with a given density `g` of `k + 1` particles. -/
noncomputable def Jreg (I : Interaction) (N k : ℕ) (i : Fin k) (g : (Fin (k + 1) → Phase) → ℝ) (z : Fin k → Phase) : Pos :=
  (((N : ℝ) - k) / N) • ∫ yu : Phase, g (Fin.snoc (α := fun _ => Phase) z yu) • I.K ((z i).1 - yu.1)

theorem Jreg_ae_eq (I : Interaction) (N k : ℕ) (i : Fin k) {g : (Fin (k + 1) → Phase) → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hfin : IsFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (g z))) :
    Jflux I N k i (volume.withDensity fun z => ENNReal.ofReal (g z)) =ᵐ[volume] Jreg I N k i g := by sorry

theorem Jreg_measurable (I : Interaction) (N k : ℕ) (i : Fin k) {g : ℝ → (Fin (k + 1) → Phase) → ℝ}
    (hg : Measurable fun q : ℝ × (Fin (k + 1) → Phase) => g q.1 q.2) :
    Measurable fun q : ℝ × (Fin k → Phase) => Jreg I N k i (g q.1) q.2 := by sorry

/-- The flux of a bounded compactly supported density which vanishes off the good configurations is bounded with compact support. -/
theorem Jreg_bdd (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {Cg : ℝ} {𝒦 : Set (Fin (k + 1) → Phase)} (h𝒦 : IsCompact 𝒦) :
    ∃ (B : ℝ) (𝒦' : Set (Fin k → Phase)), IsCompact 𝒦' ∧ ∀ g : (Fin (k + 1) → Phase) → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      (∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0)) → (∀ z, ¬ GoodConf I A N z → g z = 0) →
      ∀ (i : Fin k) (z : Fin k → Phase), ‖Jreg I N k i g z‖ ≤ B ∧ (z ∉ 𝒦' → Jreg I N k i g z = 0) := by sorry

/-- The flux term of `hier_weak_ineq`, written with `Jreg`. -/
theorem Jreg_pairing (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {Cg : ℝ} {𝒦 : Set (Fin (k + 1) → Phase)} (h𝒦 : IsCompact 𝒦)
    {g : (Fin (k + 1) → Phase) → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0))
    (hgood : ∀ z, ¬ GoodConf I A N z → g z = 0) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ((N - k : ℝ) / N) * ∫ zyu : Fin (k + 1) → Phase, ∑ i : Fin k,
        inner ℝ (I.K ((zyu (Fin.castSucc i)).1 - (zyu (Fin.last k)).1))
          (gradient (fun v => ψ (Function.update (fun j : Fin k => zyu (Fin.castSucc j)) i
            ((zyu (Fin.castSucc i)).1, v))) (zyu (Fin.castSucc i)).2)
        ∂(volume.withDensity fun z => ENNReal.ofReal (g z))
      = ∑ i : Fin k, ∫ z, inner ℝ (Jreg I N k i g z) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by sorry

/-! ## File `Hierarchy/YIneq.lean` -/

/-- `Y_k(t)` as a real number, `0` outside `1 ≤ k ≤ N`. -/
noncomputable def Yr (I : Interaction) (N : ℕ) (l0 κ : ℝ) (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (k : ℕ) (t : ℝ≥0) : ℝ :=
  if h : 0 < k ∧ k ≤ N then (Ynorm I N h.1 l0 κ t (μs k h.2 t)).toReal else 0

/-- `Y_k` is finite, measurable and bounded on `[0, T]` (for fixed `N, ρ_0`; the bound depends on them). -/
theorem Ynorm_muK_bdd {ρ : ℝ} (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs l0 κ : ℝ) (hCs : 0 ≤ Cs)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) (hρ : ρ = rStarE N I.ε / 2) (hN : 2 ≤ N) (T : ℝ≥0) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ N),
      (Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal (muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T).toNNReal)) ∧
      ∀ t : ℝ≥0, t ≤ T → Ynorm I N hk0 l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr hk t) ≤ ENNReal.ofReal CY := by sorry

/-- **The differential inequality** `Y_k' ≤ C k (Y_k + Y_{k+1})` (paper L506-509). -/
theorem Y_ineq (I : Interaction) (A0 A M Cs l0 κ : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ)
    (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, ∀ [NeZero N] (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (Λ : ℝ)
      (_ : μ1 ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) {Kt : Pos → Pos} (_ : RegKernel I (rStarE N I.ε / 2) Kt)
      (W : Measure C(ℝ≥0, Pos)) (_ : IsWienerMeasure W) (Zr : ℝ≥0 → Samp (UH N) N → Config N),
      IsRegProcess Kt (fun u : UH N => u.1) I.σ (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr →
      ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) ≤ Real.log 2 / κ →
        Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k t
          - Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k s
          ≤ ∫ u in (s : ℝ)..(t : ℝ), C * k *
              (Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k u.toNNReal
                + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) (k + 1) u.toNNReal) := by
  sorry

/-! ## File `Hierarchy/PropWeights.lean` -/

/-- **`prop:weights`** (paper L406-415, `p = 256`), for every finite `ρ_0`, with constants independent of `ρ_0` and `N`. -/
theorem prop_weights (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) :
    ∃ l0 : ℝ, 0 < l0 ∧ 4 * l0 < α ∧ 2 * I.c * l0 ≤ 1 ∧
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ A M : ℝ, 1 ≤ M → ∃ (κ Cs CA : ℝ) (T : ℝ≥0) (N0 : ℕ), 0 < κ ∧ 0 < Cs ∧ 0 ≤ CA ∧ 0 < T ∧
      2 ≤ N0 ∧ (T : ℝ) ≤ Real.log 2 / κ ∧
      ∀ N ≥ N0, ∀ [NeZero N] (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn →
        ∀ (ρ0 : ℝ) {Kt : Pos → Pos} (_ : RegKernel I (rStarE N I.ε / 2) Kt) (W : Measure C(ℝ≥0, Pos)) (_ : IsWienerMeasure W)
          (Zr : ℝ≥0 → Samp (UH N) N → Config N),
          IsRegProcess Kt (fun u : UH N => u.1) I.σ
            (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr →
          ∀ t : ℝ≥0, t ≤ T → ∀ k (hk : 0 < k) (hkN : k ≤ N),
            Ynorm I N hk l0 κ t
              (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
              ≤ ENNReal.ofReal (C0 ^ k) ∧
            (∀ (hlt : k < N) (i : Fin k),
              LpW I N hk l0 κ t (Jflux I N k i
                (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
              ≤ ENNReal.ofReal (CA * C0 ^ (k + 1))) := by sorry

end VPFPChaos.Hierarchy
