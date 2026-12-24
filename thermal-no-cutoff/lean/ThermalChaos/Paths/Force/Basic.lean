module
public import ThermalChaos.Paths.Defs
public import ThermalChaos.Setting.Equilibrium.ReferenceAssembly
public import ThermalChaos.Setting.Equilibrium.PotentialBounds
public import ThermalChaos.Stop.Shared.Ball

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

theorem E_periodic_lipschitz_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ)
    (hEC : ∃ B : ℝ,0<B ∧ ∀ ρ,Equilibrium g s β Cρ ρ →
      ContDiff ℝ 2 (potential g ρ) ∧ ∀ x,‖fderiv ℝ (E g s ρ) x‖≤B) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      (∀ x y : Pos, ‖E g s ρ x - E g s ρ y‖ ≤ B * ‖x - y‖) ∧
      (g = .torus → ∀ x k : Pos, k ∈ lattice → E g s ρ (x + k) = E g s ρ x) := by
  obtain ⟨B,hB,h⟩ := hEC
  refine ⟨B,hB,fun ρ heq=>⟨?_,?_⟩⟩
  · obtain ⟨hU,hbound⟩ := h ρ heq
    have hgrad (f : Pos→ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) :=
      ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff).comp (hf.fderiv_right (by norm_num))
    have hW : ContDiff ℝ 2 (W g) := (FlowProofs.fa_W_smooth g).of_le (by simp)
    have hE : ContDiff ℝ 1 (E g s ρ) := (hgrad _ hW).neg.add ((hgrad _ hU).const_smul s.val)
    have hL : LipschitzWith ⟨B,hB.le⟩ (E g s ρ) :=
      lipschitzWith_of_nnNorm_fderiv_le (hE.differentiable (by simp)) fun x=>hbound x
    intro x y
    have hh := hL.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh
  · intro hEq
    subst g
    exact EquilibriumProofs.ed_E_periodic s ρ

theorem gradPotential_eq (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (x : Pos) :
    HasGradientAt (potential g ρ) (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (EquilibriumProofs.eb_hasFDerivAt g hg Cρ hCρ ρ hρ x)

theorem force_green_norm (g : Geometry) (hg : ValidGeometry g) :
    ∃ K : ℝ,0<K ∧ ∀ x y : Pos,0<distance g x y →
      ‖gradient (green g) (x-y)‖≤K*(1+(distance g x y)^(-2:ℝ)) := by
  obtain ⟨K,hK,_,_,_,hbound,_⟩ := GreenProofs.green_bounds_proof g hg
  refine ⟨K,hK,fun x y hy=>?_⟩
  obtain ⟨_,_,_,_,_,_,_,hz,_,_⟩ := GreenProofs.geometry_facts_proof
  have hn : x-y∉singularSet g := fun h=>hy.ne' ((hz g x y).2.2.mpr h)
  have he : distance g (x-y) 0=distance g x y := by cases g <;> simp [distance]
  simpa only [he] using (hbound _ hn).2.2.1

noncomputable def forceKernel (g : Geometry) (d : ℝ) (x y : Position g) : Pos :=
  if d≤distance g x.val y.val then gradient (green g) (x.val-y.val) else 0

theorem force_distance_meas (g : Geometry) : Measurable (fun z : Position g×Position g=>distance g z.1.val z.2.val) := by
  have he : (fun z : Position g×Position g=>distance g z.1.val z.2.val)=fun z=>distance g (z.1.val-z.2.val) 0 := by
    funext z; cases g <;> simp [distance]
  rw [he]
  exact (StopProofs.ballDistance_meas g).comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))

theorem forceKernel_meas (g : Geometry) (d : ℝ) : Measurable (Function.uncurry (forceKernel g d)) := by
  unfold forceKernel Function.uncurry
  exact Measurable.ite (measurableSet_le measurable_const (force_distance_meas g))
    ((FlowProofs.fe_gradient_meas (green g)).comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))) measurable_const

theorem forceKernel_bound (g : Geometry) (hg : ValidGeometry g) (d : ℝ) (hd : 0<d) :
    ∃ B : ℝ,0<B ∧ ∀ x y : Position g,‖forceKernel g d x y‖≤B := by
  obtain ⟨K,hK,hb⟩ := force_green_norm g hg
  refine ⟨K*(1+d^(-2:ℝ)),by positivity,fun x y=>?_⟩
  unfold forceKernel
  split
  · rename_i hxy
    exact (hb _ _ (hd.trans_le hxy)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hd hxy (by norm_num))) hK.le)
  · simp;positivity

theorem yforce_bounded_measurable (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    Measurable (fun X : Fin N → Position g => Yforce g ρ (q N) X) ∧
      ∃ B : ℝ, ∀ X : Fin N → Position g, |Yforce g ρ (q N) X| ≤ B := by
  have hq : 0<q N := by unfold q;positivity
  have hK := forceKernel_meas g (q N)
  have hpair (i j : Fin N) : Measurable (fun X : Fin N→Position g=>forceKernel g (q N) (X i) (X j)) := by
    have hp : Measurable (fun X : Fin N→Position g=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hh := hK.comp hp
    exact hh
  have hm (i : Fin N) : Measurable (fun X : Fin N→Position g=>‖q N • ∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g (q N) (X i) (X j) - gradient (potential g ρ) (X i).val‖) := by
    have hpsum : Measurable (fun X : Fin N→Position g=>∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g (q N) (X i) (X j)) := Finset.measurable_sum _ fun j _=>hpair i j
    have hcoord : Measurable (fun X : Fin N→Position g=>(X i).val) := measurable_subtype_coe.comp (measurable_pi_apply i)
    exact ((hpsum.const_smul (q N)).sub ((FlowProofs.fe_gradient_meas (potential g ρ)).comp hcoord)).norm
  have hm' : Measurable (fun X : Fin N→Position g=>Yforce g ρ (q N) X) :=
    (Finset.measurable_sum _ fun i _=>hm i).const_mul _
  refine ⟨hm',?_⟩
  obtain ⟨B,hB,hb⟩ := forceKernel_bound g hg (q N) hq
  obtain ⟨C,hC,hc⟩ := EquilibriumProofs.pb_force_bound g hg Cρ hCρ
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  refine ⟨B+C,fun X=>?_⟩
  have hrow (i : Fin N) : ‖q N • ∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g (q N) (X i) (X j) - gradient (potential g ρ) (X i).val‖≤B+C := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg hq.le]
      calc
        _≤q N*∑ j∈Finset.univ.filter (fun j=>j≠i),‖forceKernel g (q N) (X i) (X j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq.le
        _≤q N*(∑ _j : Fin N,B) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>norm_nonneg _) |>.trans
            (Finset.sum_le_sum fun j _=>hb _ _)) hq.le
        _=B := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,hNq,one_mul]
    · rw [(gradPotential_eq g hg Cρ hCρ ρ hρ _).gradient]
      exact hc ρ hρ _
  unfold Yforce
  rw [abs_of_nonneg (by positivity)]
  calc
    _≤q N*∑ i : Fin N,(B+C) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hrow i) hq.le
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,hNq,one_mul]

end ThermalChaos.PathsProofs
