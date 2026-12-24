module
public import ThermalChaos.Infra.Flow.VolumeAssembly
public import ThermalChaos.Infra.Torus.BoundsAssembly
public import ThermalChaos.Setting.GeometryProofs

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

private theorem dist_zero (g : Geometry) (x y : Pos) : distance g x y=0↔x-y∈singularSet g := by
  obtain ⟨_,_,_,_,_,_,_,h,_,_⟩ := GreenProofs.geometry_facts_proof
  exact (h g x y).2.2

private theorem dist_cont (g : Geometry) : Continuous (fun p : Pos×Pos=>distance g p.1 p.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := GreenProofs.geometry_facts_proof
  exact h g

private theorem green_even (g : Geometry) (hg : ValidGeometry g) : ∀ x,green g (-x)=green g x := by
  obtain ⟨_,_,_,_,h,_⟩ := GreenProofs.green_bounds_proof g hg
  exact h

private theorem green_abs (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ,0<C ∧ ∀ x∉singularSet g,|green g x|≤C*(1+(distance g x 0)⁻¹) := by
  obtain ⟨C,hC,_,_,_,h,_⟩ := GreenProofs.green_bounds_proof g hg
  exact ⟨C,hC,fun x hx=>(h x hx).2.1⟩

theorem fc_energy_const (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ)
    (γ : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) : ∀ t ∈ Icc 0 S, hamLift g s (γ t) = hamLift g s Z := by
  exact fc_energy_const_of g hg s Z S γ h (green_even g hg)

theorem fc_velocity_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℝ), 0 < b → ∀ Z : LiftConfig N,
      (∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1) →
        ∑ i, ‖(Z i).2‖^2/2 ≤ hamLift g s Z + N * (C * (1 + b⁻¹)) := by
  exact fc_velocity_bound_of g hg s (dist_zero g) (green_abs g hg)

theorem fc_compact_set (g : Geometry) (N : ℕ) (R V b : ℝ) (hb : 0 < b) :
    IsCompact {Z : LiftConfig N | (∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V) ∧
      ∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1} ∧
    {Z : LiftConfig N | (∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V) ∧
      ∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1} ⊆ {Z | distinct g Z} := by
  exact fc_compact_set_of g N R V b hb (dist_cont g) (dist_zero g)

theorem fd_reg_acc (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (L : NNReal) (a : (Fin N → Pos) → (Fin N → Pos)), LipschitzWith L a ∧
      ∀ Z : LiftConfig N, (∀ i j : Fin N, i ≠ j → ρ ≤ distance g (Z i).1 (Z j).1) →
        ∀ i, a (fun k => (Z k).1) i = particleAcceleration g s Z i := by
  apply fd_reg_acc_of g hg s N ρ hρ (dist_zero g)
  · intro x y
    simpa using GreenProofs.ga_distance_lipschitz g x 0 y 0
  · obtain ⟨C,hC,_,_,_,h,_⟩ := GreenProofs.green_bounds_proof g hg
    exact ⟨C,hC,fun x hx=>(h x hx).2.2⟩

theorem fd_agree (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (L : NNReal)
    (a : (Fin N → Pos) → (Fin N → Pos)) (ha : LipschitzWith L a)
    (hag : ∀ Z : LiftConfig N, (∀ i j : Fin N, i ≠ j → ρ ≤ distance g (Z i).1 (Z j).1) →
        ∀ i, a (fun k => (Z k).1) i = particleAcceleration g s Z i)
    (Φ : ℝ → LiftConfig N → LiftConfig N) (hΦ0 : ∀ Z, Φ 0 Z = Z)
    (hΦd : ∀ Z t, HasDerivAt (fun r => Φ r Z) (fun i => ((Φ t Z i).2, a (fun k => (Φ t Z k).1) i)) t)
    (Z : LiftConfig N) (T : ℝ) (hT : 0 ≤ T) (hsep : SepOn g ρ T (fun t => Φ t Z)) :
    ∃ S : ℝ, T < S ∧ ∃ γ, TrajectoryOn g s Z S γ ∧ ∀ t ∈ Icc 0 T, γ t = Φ t Z := by
  exact fd_agree_of g hg s ρ hρ L a ha hag Φ hΦ0 hΦd Z T hT hsep (dist_cont g) (dist_zero g)

theorem fd_exhaust (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S T : ℝ)
    (γ : ℝ → LiftConfig N) (hγ : TrajectoryOn g s Z S γ) (hT : 0 ≤ T) (hTS : T < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ SepOn g ρ T γ := by
  exact fd_exhaust_of g hg s Z S T γ hγ hT hTS (dist_cont g) (dist_zero g)

theorem fd_lift_open_continuous (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    (∃ U : Set (ℝ × LiftConfig N), IsOpen U ∧
        {p : ℝ × LiftConfig N | liftSurvives g s p.1 p.2} = U ∩ {p | 0 ≤ p.1}) ∧
      (∀ t : ℝ, 0 ≤ t → IsOpen {Z : LiftConfig N | liftSurvives g s t Z}) ∧
      ContinuousOn (fun p : ℝ × LiftConfig N => liftFlow g s p.1 p.2) {p | liftSurvives g s p.1 p.2} := by
  exact fd_lift_open_continuous_of g hg s N (fd_reg_acc g hg s N) (dist_cont g) (dist_zero g)

theorem fd_cell_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    (∀ t : ℝ, 0 ≤ t → IsOpen (survivalDomain g s N t)) ∧
    Measurable (lifetime g s (N := N)) ∧
    Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) ∧
    Measurable (fun p : ℝ × Config g N => killedFlow g s p.1 p.2) := by
  obtain ⟨ho,hs,hc⟩ := fd_lift_open_continuous g hg s N
  exact fd_cell_measurable_of g hg s N ho hs hc (GreenProofs.ga_measurable g).2.1

theorem fd_lift_volume (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (A : Set (LiftConfig N)) (hA : MeasurableSet A) (hAD : ∀ Z ∈ A, liftSurvives g s t Z) :
    MeasurableSet (liftFlow g s t '' A) ∧ volume (liftFlow g s t '' A) = volume A := by
  exact fd_lift_volume_of g hg s N t ht A hA hAD (fd_reg_acc g hg s N) (dist_cont g) (dist_zero g)

theorem fd_descent (g : Geometry) (N : ℕ) (A : Set (LiftConfig N)) (hA : MeasurableSet A)
    (hinj : InjOn (projectConfig g) A) :
    MeasurableSet (projectConfig g '' A) ∧ configMeasure g N (projectConfig g '' A) = volume A := by
  exact fd_descent_of g N A hA hinj GreenProofs.ga_cell.1 (GreenProofs.ga_measurable g).2.1

theorem finite_lifetime_close_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N)
    (hd : distinct g (fun i => lift g (Z i))) (hf : lifetime g s Z < ⊤) :
    ∀ b : ℝ, 0 < b → ∃ t : ℝ, survives g s t Z ∧
      ∃ i j : Fin N, i ≠ j ∧
        distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 < b := by
  exact fc_finite_lifetime_close_of g hg s N hN Z hd hf (green_even g hg) (dist_zero g) (dist_cont g) (green_abs g hg)

theorem flow_measurable_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    Measurable (lifetime g s (N := N)) ∧
    Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) ∧
    Measurable (fun p : ℝ × Config g N => killedFlow g s p.1 p.2) ∧
    ∀ t : ℝ, 0 ≤ t →
      IsOpen (survivalDomain g s N t) ∧ SymmetricEvent g (survivalDomain g s N t) ∧
      ∀ (π : Equiv.Perm (Fin N)) (Z : Config g N),
        killedFlow g s t (fun i => Z (π i)) = fun i => killedFlow g s t Z (π i) := by
  obtain ⟨ho,hm,hf,hk⟩ := fd_cell_measurable g hg s N
  exact ⟨hm,hf,hk,fun t ht=>⟨ho t ht,fd_symmetric g hg s N t ht⟩⟩

theorem flow_volume_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet (survivalImage g s N t) ∧
    InjOn (liveFlow g s t) (survivalDomain g s N t) ∧
    Measurable (inverseLive g s N t) ∧
    (∀ Z ∈ survivalDomain g s N t, inverseLive g s N t (liveFlow g s t Z)=Z) ∧
    (∀ Y ∈ survivalImage g s N t, liveFlow g s t (inverseLive g s N t Y)=Y) ∧
    MeasurePreserving (liveFlow g s t)
      ((configMeasure g N).restrict (survivalDomain g s N t))
      ((configMeasure g N).restrict (survivalImage g s N t)) := by
  obtain ⟨ho,_,hf,_⟩ := fd_cell_measurable g hg s N
  exact flow_volume_of g hg s N t ht (ho t ht).measurableSet
    (hf.comp (measurable_const.prodMk measurable_id)) GreenProofs.ga_cell.1
    (GreenProofs.ga_measurable g).2.1 (fd_lift_volume g hg s N t ht)


theorem liveLift_distinct (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    (t : ℝ) (Z : Config g N) (hs : survives g s t Z) :
    distinct g (liveLift g s t Z) := by
  obtain ⟨ht,S,hS,γ,hγ⟩ := hs
  rw [liveLift_eq_liftFlow,fb_liftFlow_eq g hg s (liftConfig g Z) S γ hγ t ⟨ht,hS.le⟩ ⟨ht,S,hS,γ,hγ⟩]
  exact (hγ.2.2.2 t ⟨ht,hS.le⟩).1

theorem live_distinct (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    (t : ℝ) (Z : Config g N) (hs : survives g s t Z) :
    distinct g (liftConfig g (liveFlow g s t Z)) := by
  have hd := liveLift_distinct g hg s t Z hs
  cases g with
  | trap w => exact hd
  | torus =>
    intro i j hij hc
    let X := liveLift .torus s t Z
    change wrapVec (X i).1-wrapVec (X j).1 ∈ lattice at hc
    apply hd i j hij
    have h1 := latticeSub.sub_mem (fc_wrap_shift (X i).1) (fc_wrap_shift (X j).1)
    have h2 := latticeSub.sub_mem hc h1
    change (X i).1-(X j).1 ∈ latticeSub
    rw [show wrapVec (X i).1-wrapVec (X j).1-(wrapVec (X i).1-(X i).1-(wrapVec (X j).1-(X j).1))=(X i).1-(X j).1 by abel] at h2
    exact h2

theorem flow_energy_const (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    (t : ℝ) (Z : Config g N) (hs : survives g s t Z) :
    hamiltonian g s (liveFlow g s t Z)=hamiltonian g s Z := by
  obtain ⟨ht,S,hS,γ,hγ⟩ := hs
  change hamiltonian g s (projectConfig g (liveLift g s t Z))=hamiltonian g s Z
  rw [fc_hamiltonian_project,liveLift_eq_liftFlow,
    fb_liftFlow_eq g hg s (liftConfig g Z) S γ hγ t ⟨ht,hS.le⟩ ⟨ht,S,hS,γ,hγ⟩,
    fc_energy_const g hg s (liftConfig g Z) S γ hγ t ⟨ht,hS.le⟩,
    ← fc_hamiltonian_project,fd_project_lift]

end ThermalChaos.FlowProofs
