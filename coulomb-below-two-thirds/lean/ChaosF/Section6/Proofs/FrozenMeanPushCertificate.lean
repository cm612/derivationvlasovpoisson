module
public import ChaosF.Section6.Proofs.FrozenMeanDensityUniform
public import ChaosF.Section6.Proofs.FrozenMeanDensityJets
public import ChaosF.Section6.Proofs.FrozenMeanMapGeometry
public import ChaosF.Section6.Proofs.FrozenMeanZeroExtend
public import ChaosF.Section6.Proofs.FrozenMeanAffineError

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
open CoulombCutoff (Pos)
open scoped NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Uniform certificate for the true and affine one-sided position maps.
The true pushed bump is a smooth density plus a pointwise error of size
(O(eta)), in dimensionless coordinates. -/
theorem frozen_push_certificate (M : ℝ) (hM : 1≤M) :
    ∃ K : ℝ, 0≤K ∧ ∀ (φ ψ : Pos → Pos) (b : Pos → ℝ) (η : ℝ),
      0≤η → φ 0=0 → ψ 0=0 →
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) →
      ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3) →
      (∀ x, 1<‖x‖ → b x=0) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x∈ball (0:Pos) 3, dist (φ x) (ψ x) ≤ η) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η) →
      (∀ x∈ball (0:Pos) 3, ∀ j, 1≤j → j≤9 → ‖iteratedFDeriv ℝ j ψ x‖≤M) →
      (∀ x∈ball (0:Pos) 3, ∀ j≤8, ‖iteratedFDeriv ℝ j b x‖≤M) →
      ∃ d e : Pos → ℝ, ContDiff ℝ 8 d ∧
        (∀ x, ‖iteratedFDeriv ℝ 8 d x‖≤K) ∧ (∀ x, |e x| ≤ K*η) ∧
        ∀ D : Pos → Pos, (∫ x, b x • D (φ x)) = ∫ y, (d y+e y) • D y := by
  obtain ⟨δ,hδ,hdet⟩ := frozen_det_lower_bound
  obtain ⟨J,hJ,hcompare⟩ := frozen_push_density_comparison_uniform 2
  obtain ⟨B,hB,htransport⟩ := frozen_transported_density_jet_bound 8 M hM
  let C := M*2/δ+M*(J*(1+M*2))/δ^2
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨max B C,le_trans hB (le_max_left _ _),?_⟩
  intro φ ψ b η hη hφ₀ hψ₀ hφ hψ hb hb₀ hφn hψn hclose hclose' hψj hbj
  let S := ball (0:Pos) 3
  let V := ball (0:Pos) 2
  have hψd (x : Pos) (hx : x∈S) : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hφa := frozen_map_approx_id φ S (convex_ball _ _) hφ hφn
  have hψa := frozen_map_approx_id ψ S (convex_ball _ _) hψd hψn
  have hφc : dist (φ 0) 0≤1/8 := by simp [hφ₀]
  have hψc : dist (ψ 0) 0≤1/8 := by simp [hψ₀]
  have hVi : V ⊆ φ '' S := frozen_map_covers_inner_ball φ 0 hφa hφc
  have hVj : V ⊆ ψ '' S := frozen_map_covers_inner_ball ψ 0 hψa hψc
  have hφi : InjOn φ S := fun x hx y hy hxy => by
    have hh := frozen_map_anti_id φ S hφa x hx y hy
    rw [hxy,dist_self,mul_zero,dist_le_zero] at hh
    exact hh
  have hψi : InjOn ψ S := fun x hx y hy hxy => by
    have hh := frozen_map_anti_id ψ S hψa x hx y hy
    rw [hxy,dist_self,mul_zero,dist_le_zero] at hh
    exact hh
  have hdetφ (x : Pos) (hx : x∈S) := hdet (fderiv ℝ φ x) ((hφn x hx).trans (by norm_num))
  have hdetψ (x : Pos) (hx : x∈S) := hdet (fderiv ℝ ψ x) ((hψn x hx).trans (by norm_num))
  have hbφ (x : Pos) (hx : x∈S) : ‖fderiv ℝ φ x‖≤2 := by
    have hh := norm_add_le (fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos) (ContinuousLinearMap.id ℝ Pos)
    rw [sub_add_cancel,ContinuousLinearMap.norm_id] at hh
    linarith [hφn x hx]
  have hbψ (x : Pos) (hx : x∈S) : ‖fderiv ℝ ψ x‖≤2 := by
    have hh := norm_add_le (fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos) (ContinuousLinearMap.id ℝ Pos)
    rw [sub_add_cancel,ContinuousLinearMap.norm_id] at hh
    linarith [hψn x hx]
  have hψL (x : Pos) (hx : x∈S) (y : Pos) (hy : y∈S) :
      ‖fderiv ℝ ψ x-fderiv ℝ ψ y‖≤M*dist x y := by
    rw [dist_eq_norm]
    exact (frozen_affine_error ψ S isOpen_ball (convex_ball _ _) (hψ.of_le (by simp))
      M (by linarith) (fun x hx => hψj x hx 2 (by norm_num) (by norm_num)) y x hy hx).2
  have hbL (x : Pos) (hx : x∈S) (y : Pos) (hy : y∈S) :
      |b x-b y| ≤ M*dist x y := by
    rw [←Real.norm_eq_abs,dist_eq_norm]
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hb.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      ?_ (convex_ball _ _) hy hx
    intro z hz
    rw [←norm_iteratedFDeriv_one]
    exact hbj z hz 1 (by norm_num)
  let g := Function.invFunOn ψ S
  have hG (y : Pos) (hy : y∈V) : g y∈S ∧ ψ (g y)=y := by
    obtain ⟨x,hx,rfl⟩ := hVj hy
    unfold g
    rw [hψi.leftInvOn_invFunOn hx]
    exact ⟨hx,rfl⟩
  have hInv (y : Pos) (hy : y∈V) :
      ContDiffAt ℝ ∞ₛ g y ∧ fderiv ℝ g y = ContinuousLinearMap.inverse (fderiv ℝ ψ (g y)) := by
    have hh := frozen_invFunOn_contDiffAt (by simp : ∞ₛ ≠ 0) ψ S isOpen_ball hψi (g y) (hG y hy).1
      (hψ.contDiffAt (isOpen_ball.mem_nhds (hG y hy).1)) ((hψn (g y) (hG y hy).1).trans (by norm_num))
    rwa [(hG y hy).2] at hh
  let L := frozenPushDensity φ S b
  let H := frozenPushDensity ψ S b
  let d := V.indicator H
  let e := V.indicator L-d
  have hreg := htransport ψ g b S V isOpen_ball isOpen_ball hψ
    (fun y hy => (hInv y hy).1.contDiffWithinAt) hb (fun y hy => (hG y hy).1)
    (fun y hy => (hψn (g y) (hG y hy).1).trans (by norm_num))
    (fun y hy => (hInv y hy).2) hψj hbj
  have hH : H = fun y => b (g y) * frozenRecipJacobian (fderiv ℝ ψ (g y)) := by
    funext y
    unfold H frozenPushDensity frozenRecipJacobian g
    rw [div_eq_mul_inv]
  have hreg' : ContDiffOn ℝ 8 H V ∧ ∀ y∈V, ‖iteratedFDeriv ℝ 8 H y‖≤B := by
    rw [hH]
    exact ⟨hreg.1.of_le (by simp),fun y hy => hreg.2 y hy 8 le_rfl⟩
  have hd := frozen_collar_extension 0 H 8 B hB hreg'.1
    (fun y hy hh => frozen_push_density_collar ψ 0 hψa hψc b hb₀ hy hh) hreg'.2
  refine ⟨d,e,hd.1,fun y => (hd.2 y).trans (le_max_left _ _),?_,?_⟩
  · intro y
    by_cases hy : y∈V
    · have hh := hcompare φ ψ b S η η M M δ hη hη (by linarith) (by linarith) hδ
        hφi hψi (frozen_map_anti_id φ S hφa) hclose hclose' hψL
        (fun x hx => by simpa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hbj x hx 0 (by norm_num))
        hbL hdetφ hdetψ hbφ hbψ y ⟨hVi hy,hVj hy⟩
      have heq : e y=L y-H y := by simp [e,d,hy]
      rw [heq]
      exact hh.trans ((le_of_eq (by unfold C; ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη))
    · simp only [e,d,indicator_of_notMem hy,Pi.sub_apply,sub_zero,abs_zero]
      positivity
  · intro D
    rw [frozen_local_push_density φ 0 hφa hφc hφ
      (fun x hx => (lt_of_lt_of_le hδ (hdetφ x hx)).ne' |> abs_ne_zero.mp) b hb₀ D,
      ←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    by_cases hy : y∈V <;> simp [d,e,L,V,S,hy]

end ChaosF.S6
