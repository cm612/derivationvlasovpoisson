module

public import VPFPChaos.Forward.Liouville
public import VPFPChaos.Forward.Mollify
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Periodic equivariance and comparison of fundamental domains. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

variable {N : ℕ}

local instance (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure :=
  config_volume_isAddHaarMeasure N
private theorem unfoldShift_zero : mollifyShift (0 : MollifyLattice N) = 0 := by
  funext i
  apply Prod.ext
  · ext a
    simp [mollifyShift]
  · simp [mollifyShift]

private theorem unfoldShift_add (n k : MollifyLattice N) :
    mollifyShift (n+k) = mollifyShift n + mollifyShift k := by
  funext i
  apply Prod.ext
  · ext a
    change ((n i a + k i a : ℤ) : ℝ) = (n i a : ℝ) + (k i a : ℝ)
    push_cast
    rfl
  · simp [mollifyShift]

local instance (N : ℕ) : AddAction (MollifyLattice N) (Config N) where
  vadd n y := mollifyShift n + y
  zero_vadd y := by change mollifyShift 0 + y = y; rw [unfoldShift_zero, zero_add]
  add_vadd n k y := by
    change mollifyShift (n+k) + y = mollifyShift n + (mollifyShift k + y)
    rw [unfoldShift_add, add_assoc]

local instance (N : ℕ) : MeasurableConstVAdd (MollifyLattice N) (Config N) where
  measurable_const_vadd n := by change Measurable (fun y : Config N => mollifyShift n + y); fun_prop

local instance (N : ℕ) : VAddInvariantMeasure (MollifyLattice N) (Config N) volume where
  measure_preimage_vadd n s hs := by
    change volume ((fun y => mollifyShift n + y) ⁻¹' s) = volume s
    rw [← Measure.map_apply (by fun_prop : Measurable (fun y : Config N => mollifyShift n+y)) hs,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]

private theorem unfold_mem_domain (y : Config N) :
    y ∈ domainConfig Geometry.torus N ↔ ∀ i a, (y i).1 a ∈ Ico (0:ℝ) 1 := by
  simp [domainConfig, Geometry.domain, Geometry.cell, mem_Ico]

private theorem unfold_fundamental_unique (y : Config N) :
    ∃! n : MollifyLattice N, mollifyShift n + y ∈ domainConfig Geometry.torus N := by
  have hcoord (i : Fin N) (a : Fin 3) : ∃! n : ℤ,
      (y i).1 a + n ∈ Ico (0:ℝ) 1 := by
    let x := (y i).1 a
    refine ⟨⌈-x⌉, ⟨?_, ?_⟩, ?_⟩
    · have := Int.le_ceil (-x)
      change 0 ≤ x + (⌈-x⌉ : ℤ)
      linarith
    · have := Int.ceil_lt_add_one (-x)
      change x + (⌈-x⌉ : ℤ) < 1
      linarith
    · rintro m ⟨h1, h2⟩
      have hc1 := Int.le_ceil (-x)
      have hc2 := Int.ceil_lt_add_one (-x)
      have u1 : (m : ℝ) < (⌈-x⌉ : ℤ) + 1 := by change x + (m:ℝ) < 1 at h2; linarith
      have u2 : ((⌈-x⌉ : ℤ) : ℝ) < m + 1 := by change 0 ≤ x + (m:ℝ) at h1; linarith
      have v1 : m < ⌈-x⌉ + 1 := by exact_mod_cast u1
      have v2 : ⌈-x⌉ < m + 1 := by exact_mod_cast u2
      omega
  choose n hn using fun i a => (hcoord i a).exists
  refine ⟨n, ?_, fun k hk => ?_⟩
  · change mollifyShift n + y ∈ domainConfig Geometry.torus N
    rw [unfold_mem_domain]
    intro i a
    change ((n i a : ℝ) + (y i).1 a) ∈ Ico 0 1
    rw [add_comm]
    exact hn i a
  · change mollifyShift k + y ∈ domainConfig Geometry.torus N at hk
    rw [unfold_mem_domain] at hk
    funext i a
    apply (hcoord i a).unique _ (hn i a)
    have h := hk i a
    change ((k i a : ℝ) + (y i).1 a) ∈ Ico 0 1 at h
    simpa [add_comm] using h

/-- Cell decomposition for the full configuration space. -/
private theorem unfold_fundamental :
    IsAddFundamentalDomain (MollifyLattice N) (domainConfig Geometry.torus N) volume := by
  have hmeas : MeasurableSet (domainConfig Geometry.torus N) := by
    have e : domainConfig Geometry.torus N =
        ⋂ i : Fin N, ⋂ a : Fin 3, (fun y : Config N => (y i).1 a) ⁻¹' Ico (0:ℝ) 1 := by
      ext y
      simp [unfold_mem_domain]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
      (by fun_prop : Measurable (fun y : Config N => (y i).1 a)) measurableSet_Ico
  exact IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet unfold_fundamental_unique

private theorem unfold_periodic_shift {V : Type*} {U : Config N → V}
    (hU : ∀ z i p, p ∈ Geometry.torus.periods → U (Function.update z i ((z i).1+p,(z i).2)) = U z) (n : MollifyLattice N) (y : Config N) :
    U (mollifyShift n + y) = U y := by
  classical
  let Y (s : Finset (Fin N)) : Config N := fun i =>
    if i ∈ s then (mollifyShift n + y) i else y i
  have hY (s : Finset (Fin N)) : U (Y s) = U y := by
    induction s using Finset.induction_on with
    | empty => simp [Y]
    | insert i s hi ih =>
      let p : Pos := (mollifyShift n i).1
      have hp : p ∈ Geometry.torus.periods := fun a => ⟨n i a, rfl⟩
      have heq : Y (insert i s) = Function.update (Y s) i (((Y s) i).1 + p, ((Y s) i).2) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Y, hi, mollifyShift, p, add_comm, Prod.add_def]
        · simp [Y, hj]
      rw [heq, hU _ _ _ hp, ih]
  have he : Y Finset.univ = mollifyShift n + y := by
    funext i
    simp [Y]
  rw [← he]
  exact hY Finset.univ


section equivariance

variable (I : Interaction) {ρ : ℝ}

/-- The regularised flow commutes with simultaneous integer position translations. -/
theorem Phi_lattice_equivariant (hgeom : I.geom = Geometry.torus) (hρ : 0 < ρ)
    (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (n : MollifyLattice N) (z : Config N) :
    Phi I N ρ w r (mollifyShift n + z) = mollifyShift n + Phi I N ρ w r z := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  let F := forceReg I N ρ
  let c := Real.sqrt (2 * I.σ)
  let d := mollifyShift n
  have hper (y : Config N) : F (d+y) = F y :=
    unfold_periodic_shift (U := F) (fun y i p hp =>
      forceReg_periodic_update I hρ y i p (by rw [hgeom]; exact hp)) n y
  let X := solODE c F w z
  let Y (s : ℝ) := d + X s
  have hY0 : Y 0 = d+z := by
    change d + X 0 = d + z
    have h0 : X 0 = z := (solODE_spec hF c w z).1
    rw [h0]
  have hY (s : ℝ) : HasDerivAt Y (regField c F w s (Y s)) s := by
    have h := ((solODE_spec hF c w z).2 s).const_add d
    have hfield : regField c F w s (Y s) = regField c F w s (X s) := by
      funext i
      change ((d i).2 + (X s i).2 + noiseInc c w s i, F (d+X s) i) =
        ((X s i).2 + noiseInc c w s i, F (X s) i)
      rw [hper]
      simp [d, mollifyShift]
    rw [hfield]
    exact h
  have hEq := solODE_unique hF c w (d+z) hY0 hY r.2
  change regSol c F w (d+z) r = d+regSol c F w z r
  change Y (r:ℝ) = solODE c F w (d+z) r at hEq
  unfold regSol
  rw [← hEq]
  funext i
  simp only [Y, X, Pi.add_apply, Prod.add_def]
  apply Prod.ext
  · rfl
  · simp [d, mollifyShift]

/-- Comparison of fundamental domains gives invariance of the quotient-cell
integral. This also handles nonnegative and signed measurable functions. -/
theorem Phi_cell_invariant (hρ : 0 < ρ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (g : Config N → ℝ) (hg : Measurable g)
    (hper : IsPeriodicConfig I.geom N g) (hb : ∃ B, ∀ z, |g z| ≤ B) (hR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → g z = 0)
    (hint : Integrable g (volume.restrict (domainConfig I.geom N))) :
    ∫ z in domainConfig I.geom N, g (Phi I N ρ w r z) = ∫ z in domainConfig I.geom N, g z := by
  have hmp := Phi_measurePreserving I hρ w r
  let Φ := Phi I N ρ w r
  change MeasurePreserving Φ volume volume at hmp
  cases hgeom : I.geom with
  | whole =>
    have he : domainConfig Geometry.whole N = univ := by simp [domainConfig,Geometry.domain,Geometry.cell]
    rw [he, Measure.restrict_univ]
    have h := integral_map hmp.measurable.aemeasurable
      (hg.aestronglyMeasurable (μ := Measure.map Φ volume))
    rw [hmp.map_eq] at h
    exact h.symm
  | torus =>
    let D := domainConfig Geometry.torus N
    let D' := Φ ⁻¹' D
    have hD : IsAddFundamentalDomain (MollifyLattice N) D volume := unfold_fundamental
    have hDm : MeasurableSet D := by
      have he : D = ⋂ i : Fin N, ⋂ a : Fin 3, (fun y : Config N => (y i).1 a) ⁻¹' Ico (0:ℝ) 1 := by
        ext y; simp [D,unfold_mem_domain]
      rw [he]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
        (by fun_prop : Measurable (fun y : Config N => (y i).1 a)) measurableSet_Ico
    have hD'm : MeasurableSet D' := hDm.preimage hmp.measurable
    have hD' : IsAddFundamentalDomain (MollifyLattice N) D' volume := by
      apply IsAddFundamentalDomain.mk' hD'm.nullMeasurableSet
      intro z
      have he (n : MollifyLattice N) : n +ᵥ z ∈ D' ↔ mollifyShift n + Φ z ∈ D := by
        change Φ (mollifyShift n + z) ∈ D ↔ _
        have heq : Φ (mollifyShift n + z) = mollifyShift n + Φ z := Phi_lattice_equivariant I hgeom hρ w r n z
        rw [heq]
      simp_rw [he]
      exact unfold_fundamental_unique (Φ z)
    have hperiod (n : MollifyLattice N) (z : Config N) : g (Φ (n +ᵥ z)) = g (Φ z) := by
      change g (Φ (mollifyShift n + z)) = g (Φ z)
      have heq : Φ (mollifyShift n + z) = mollifyShift n + Φ z := Phi_lattice_equivariant I hgeom hρ w r n z
      rw [heq]
      exact unfold_periodic_shift (by simpa [IsPeriodicConfig,hgeom] using hper) n (Φ z)
    change (∫ z in D, g (Φ z)) = ∫ z in D, g z
    rw [hD.setIntegral_eq hD' hperiod]
    rw [← integral_indicator hD'm, ← integral_indicator hDm]
    have hmap := integral_map hmp.measurable.aemeasurable
      ((hg.indicator hDm).aestronglyMeasurable (μ := Measure.map Φ volume))
    rw [hmp.map_eq] at hmap
    rw [hmap]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : Φ z ∈ D
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ D' from hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ D' from hz)]

/-- Periodic equivariance under a position translation in one slot, in either geometry. -/
theorem Phi_periodic_update (hρ : 0 < ρ)
    (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (z : Config N) (i : Fin N)
    (p : Pos) (hp : p ∈ I.geom.periods) :
    Phi I N ρ w r (Function.update z i ((z i).1+p,(z i).2)) =
      Function.update (Phi I N ρ w r z) i (((Phi I N ρ w r z) i).1+p,((Phi I N ρ w r z) i).2) := by
  cases hgeom : I.geom with
  | whole =>
    have hp0 : p = 0 := by simpa [hgeom,Geometry.periods] using hp
    subst p
    simp
  | torus =>
    rw [hgeom] at hp
    change ∀ a, ∃ n : ℤ, p a = n at hp
    choose n hn using hp
    let k : MollifyLattice N := Pi.single i n
    have heq (y : Config N) :
        Function.update y i ((y i).1 + p, (y i).2) = mollifyShift k + y := by
      funext j
      by_cases hj : j = i
      · subst hj
        apply Prod.ext
        · ext a
          simp [mollifyShift, k, PiLp.add_apply, hn, add_comm]
        · simp [mollifyShift]
      · simp [mollifyShift, k, hj]
        rfl
    rw [heq, Phi_lattice_equivariant I hgeom hρ w r k z, ← heq]

/-- Killing and input periodicity are exactly the periodicity needed for Pk. -/
theorem Pk_periodic (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (j : ℝ)
    (η ψ : Config N → ℝ) (hηp : IsPeriodicConfig I.geom N η)
    (hψp : IsPeriodicConfig I.geom N ψ) (r : ℝ≥0) :
    IsPeriodicConfig I.geom N (Pk I N ρ W j η ψ r) := by
  intro z i p hp
  unfold Pk
  apply integral_congr_ae
  filter_upwards [] with w
  have hψ : ψ (Phi I N ρ w r (Function.update z i ((z i).1+p,(z i).2))) =
      ψ (Phi I N ρ w r z) := by
    rw [Phi_periodic_update I hρ w r z i p hp, hψp _ i p hp]
  have hη (a : ℝ) : η (Phi I N ρ w a.toNNReal (Function.update z i ((z i).1+p,(z i).2))) =
      η (Phi I N ρ w a.toNNReal z) := by
    rw [Phi_periodic_update I hρ w a.toNNReal z i p hp, hηp _ i p hp]
  simp_rw [hψ,hη]

end equivariance

end VPFPChaos
