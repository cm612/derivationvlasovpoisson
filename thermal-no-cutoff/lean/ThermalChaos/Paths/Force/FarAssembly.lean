module
public import ThermalChaos.Paths.Force.FarRow

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem row_meas {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] (N : ℕ) (F : α→α→E)
    (hF : Measurable (Function.uncurry F)) (φ : α→E→ℝ≥0∞)
    (hφ : Measurable (Function.uncurry φ)) (i : Fin N) :
    Measurable (fun X : Fin N→α=>φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))) := by
  have hpair (j : Fin N) : Measurable (fun X : Fin N→α=>F (X i) (X j)) := by
    have hp : Measurable (fun X : Fin N→α=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hF.comp hp
  have hsum : Measurable (fun X : Fin N→α=>∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) :=
    Finset.measurable_sum _ fun j _=>hpair j
  exact hφ.comp ((measurable_pi_apply i).prodMk hsum)

set_option maxHeartbeats 500000 in
theorem fe_far (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ X, ENNReal.ofReal (q N * ∑ i : Fin N, ‖q N • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (if (N:ℝ)^(-(1/3 : ℝ)) ≤ distance g (X i).val (X j).val
            then gradient (green g) ((X i).val - (X j).val) else 0) -
          ∫ y, (if (N:ℝ)^(-(1/3 : ℝ)) ≤ distance g (X i).val y.val
            then gradient (green g) ((X i).val - y.val) else 0) ∂mu g ρ‖)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/3 : ℝ))) := by
  obtain ⟨B,hB,hbm⟩ := forceKernel_moments g hg Cρ hCρ
  refine ⟨3*Real.sqrt B+B,by positivity,?_⟩
  intro ρ hρ N hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  cases N with
  | zero => omega
  | succ n =>
    let b := ((n+1:ℕ):ℝ)^(-(1/3:ℝ))
    obtain ⟨hb,hb1,hbq⟩ := force_scale (n+1) hN
    let F := forceKernel g b
    let φ := fun x : Position g => fun v : Pos => ENNReal.ofReal ‖q (n+1) • v - ∫ y,F x y ∂mu g ρ‖
    have hFm : Measurable (Function.uncurry F) := forceKernel_meas g b
    have hmean : Measurable (fun x=>∫ y,F x y ∂mu g ρ) :=
      hFm.stronglyMeasurable.integral_prod_right'.measurable
    have hφ : Measurable (Function.uncurry φ) := by
      change Measurable (fun z : Position g × Pos => ENNReal.ofReal ‖q (n+1) • z.2 - ∫ y,F z.1 y ∂mu g ρ‖)
      have h1 : Measurable (fun z : Position g × Pos=>q (n+1) • z.2) := ((measurable_const : Measurable (fun _ : Position g × Pos=>q (n+1)))).smul (measurable_snd : Measurable (Prod.snd : Position g × Pos → Pos))
      have h2 : Measurable (fun z : Position g × Pos=>∫ y,F z.1 y ∂mu g ρ) := hmean.comp measurable_fst
      exact (h1.sub h2).norm.ennreal_ofReal
    obtain ⟨D,hD,hDb⟩ := forceKernel_bound g hg b hb
    let ν := Measure.pi (fun _ : Fin (n+1)=>mu g ρ)
    have hrow (i : Fin (n+1)) : (∫⁻ X,φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) ∂ν)≤ENNReal.ofReal ((3*Real.sqrt B+B)*b) := by
      rw [row_condition (mu g ρ) n i F hFm φ hφ]
      calc
        _ ≤ ∫⁻ _x : Position g, ENNReal.ofReal ((3*Real.sqrt B+B)*b) ∂mu g ρ := by
          apply lintegral_mono
          intro x
          obtain ⟨_,_,hm,hv⟩ := hbm ρ hρ b hb hb1 x
          exact iid_far_row (mu g ρ) n hN (F x) (forceKernel_row_meas g b x) D (hDb x) B hB b hb hb1 hbq hm hv
        _ = _ := by simp
    have hrowm := row_meas (n+1) F hFm φ hφ
    have hq : 0<q (n+1) := by unfold q;positivity
    have hNq : q (n+1)*((n+1:ℕ):ℝ)=1 := by unfold q;field_simp
    change (∫⁻ X,ENNReal.ofReal (q (n+1)*∑ i : Fin (n+1), ‖q (n+1) • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) - ∫ y,F (X i) y ∂mu g ρ‖) ∂ν)≤_
    simp_rw [ENNReal.ofReal_mul hq.le,ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    change (∫⁻ X,ENNReal.ofReal (q (n+1))*∑ i : Fin (n+1),φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) ∂ν)≤_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _=>hrowm i),lintegral_finsetSum' _ (fun i _=>(hrowm i).aemeasurable)]
    calc
      _≤ENNReal.ofReal (q (n+1))*∑ _i : Fin (n+1),ENNReal.ofReal ((3*Real.sqrt B+B)*b) := by gcongr;exact hrow _
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];rw [←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hq.le,hNq,ENNReal.ofReal_one,one_mul]

end ThermalChaos.PathsProofs
