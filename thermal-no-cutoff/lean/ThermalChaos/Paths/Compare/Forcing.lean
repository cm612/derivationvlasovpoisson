module
public import ThermalChaos.Paths.Motion.Path
public import ThermalChaos.Paths.Force.Basic
public import ThermalChaos.Infra.Flow.Lifetime

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem motion_E_wrap (g : Geometry) (s : Sign) (ρ : Position g→ℝ) (x : Pos) :
    E g s ρ (wrap g x).val=E g s ρ x := by
  cases g with
  | trap w=>rfl
  | torus=>
    let k := wrapVec x-x
    have hk : k∈lattice := by
      change k∈latticeSub
      have hh : x-wrapVec x∈latticeSub := (GreenProofs.ga_wrap x).2.1
      simpa [k,neg_sub] using latticeSub.neg_mem hh
    change E .torus s ρ (wrapVec x)=_
    have he : wrapVec x=x+k := by unfold k;abel
    rw [he,EquilibriumProofs.ed_E_periodic s ρ x k hk]

theorem E_continuous_density (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Continuous (E g s ρ) := by
  obtain ⟨B,hB,h⟩ := EquilibriumProofs.eb_potential_c1 g hg Cρ hCρ
  have hgrad (f : Pos→ℝ) (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.continuous).comp (hf.continuous_fderiv (by norm_num))
  unfold E
  have h1 : Continuous (fun x=>-gradient (W g) x) := (hgrad _ ((FlowProofs.fa_W_smooth g).of_le (by simp))).neg
  have h2 : Continuous (fun x=>s.val • gradient (potential g ρ) x) := (continuous_const : Continuous (fun _ : Pos=>s.val)).smul (hgrad _ (h ρ hρ).1)
  exact h1.add h2

theorem live_acc_continuous (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (T : ℝ) (hT : 0<T) (Z : Config g N) (hs : survives g s T Z) (i : Fin N) :
    ContinuousOn (fun t=>particleAcceleration g s (liveLift g s t Z) i) (Icc 0 T) := by
  have hγ := FlowProofs.fb_trajectory_restrict g hg s N Z T hT hs
  have hF := ((FlowProofs.fa_open_smooth g hg s N).2.continuousOn).comp hγ.2.2.1
    (fun t ht=>(hγ.2.2.2 t ht).1)
  exact (continuous_snd.comp (continuous_apply i)).comp_continuousOn hF

theorem forcing_continuous (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (T : ℝ) (hT : 0<T) (Z : Config g N) (hs : survives g s T Z) (i : Fin N) :
    ContinuousOn (fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (liveLift g s t Z i).1‖)
      (Icc 0 T) := by
  have hγ := FlowProofs.fb_trajectory_restrict g hg s N Z T hT hs
  have hX := (continuous_fst.comp (continuous_apply i)).comp_continuousOn hγ.2.2.1
  exact ((live_acc_continuous g hg s N T hT Z hs i).sub
    ((E_continuous_density g hg s Cρ hCρ ρ hρ).comp_continuousOn hX)).norm

theorem force_norm_field (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    {N : ℕ} (Y : LiftConfig N) (i : Fin N) :
    ‖particleAcceleration g s Y i-E g s ρ (Y i).1‖=
      ‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),gradient (green g) ((Y i).1-(Y j).1))-
        gradient (potential g ρ) (Y i).1‖ := by
  unfold particleAcceleration E
  rw [add_sub_add_left_eq_sub,←smul_smul,←smul_sub,norm_smul]
  cases s <;> simp [Sign.val]

theorem fy_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (hN : 2 ≤ N) (Z : Config g N) (t : ℝ)
    (hs : survives g s t Z) :
    q N * ∑ i, ‖particleAcceleration g s (liveLift g s t Z) i - E g s ρ (liveLift g s t Z i).1‖ =
      Yforce g ρ 0 (configPos (liveFlow g s t Z)) := by
  unfold Yforce
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [←motion_acc_project g s (liveLift g s t Z) i]
  have he : E g s ρ (liveLift g s t Z i).1 =
    E g s ρ ((FlowProofs.liftConfig g (FlowProofs.projectConfig g (liveLift g s t Z))) i).1 :=
    (motion_E_wrap g s ρ _).symm
  rw [he,force_norm_field]
  have hnonneg (j : Fin N) : 0≤distance g ((liveFlow g s t Z i).1.val) ((liveFlow g s t Z j).1.val) :=
    (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.1 g _ _ |>.1
  change ‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),gradient (green g) ((liveFlow g s t Z i).1.val-(liveFlow g s t Z j).1.val)) -
    gradient (potential g ρ) (liveFlow g s t Z i).1.val‖ =
      ‖q N • (∑ j∈Finset.univ.filter (fun j=>j≠i),if 0≤distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val then gradient (green g) ((liveFlow g s t Z i).1.val-(liveFlow g s t Z j).1.val) else 0)-
        gradient (potential g ρ) (liveFlow g s t Z i).1.val‖
  simp only [hnonneg,if_true]

theorem forcing_eq_Y0_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (T : ℝ)
    (hT : 0 < T) (Z : Config g N) (hs : survives g s T Z) :
    q N * ∑ i, forcingError g s ρ T Z i =
      ∫ t in Icc 0 T, Yforce g ρ 0 (configPos (liveFlow g s t Z)) := by
  let f := fun i : Fin N=>fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (liveLift g s t Z i).1‖
  have hI (i : Fin N) : Integrable (f i) (volume.restrict (Icc 0 T)) :=
    (forcing_continuous g hg s Cρ hCρ ρ hρ N T hT Z hs i).integrableOn_compact isCompact_Icc
  change q N*∑ i,(∫ t in Icc 0 T,f i t)=_
  rw [←integral_finsetSum _ (fun i _=>hI i),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact fy_pointwise g hg s Cρ hCρ ρ hρ hN Z t (FlowProofs.fe_survives_mono g s T t Z hs ht)

end ThermalChaos.PathsProofs
