module
public import RepulsiveChaos.Step.Rest.ExteriorAbsRows
public import RepulsiveChaos.Step.Rest.RowL2

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Jointly continuous square-row observable, clamped outside the physical
time interval. Needed for the actual exceptional-time event. -/
noncomputable def exteriorSquare {N : ℕ} (χ : ℝ → ℝ) (δ σ d T : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i : Fin N, ‖exteriorStepRow χ δ σ d f (tpClamp T t) Z Finset.univ i‖^2

theorem exteriorSquare_continuous {T pad Cd cd δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1≤N)
    (hσ : 0<σ) (hσ' : σ<1) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (d : ℝ) :
    Continuous (fun q : ℝ × Config N => exteriorSquare χ δ σ d T f q.1 q.2) := by
  unfold exteriorSquare exteriorStepRow
  apply continuous_finsetSum
  intro i _
  apply Continuous.pow _ _
  apply Continuous.norm
  apply continuous_finsetSum
  intro j _
  have h := outer_forceRow_joint (δ:=δ) (σ:=σ) hf hN hσ hσ' i j
  have hr := (coreForce_bound (coreRadius_pos hN δ) hσ hσ').1
  have hx : Continuous (fun q : ℝ × Config N => (q.2 i).1-(q.2 j).1) :=
    (continuous_fst.comp ((continuous_apply i).comp continuous_snd)).sub
      (continuous_fst.comp ((continuous_apply j).comp continuous_snd))
  have hc : Continuous (fun q : ℝ × Config N => χ (‖(q.2 i).1-(q.2 j).1‖/(d/4))) :=
    hχ.smooth.continuous.comp (hx.norm.div_const _)
  exact h.sub ((hc.smul (hr.comp hx)).const_smul (charge N))

/-- The absolute complement row controls the exterior centred row plus
one continuum field. No cancellation or bound on velocities is assumed. -/
theorem exteriorStepRow_norm_cap {T pad Cd cd δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 2≤N)
    (hδ : 0<δ) (hσ : 0<σ) (hσ' : σ<1) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (d : ℝ)
    (t : ℝ) (ht : t∈Icc 0 T) (Z : Config N) (i : Fin N) :
    ‖exteriorStepRow χ δ σ d f t Z Finset.univ i‖≤(N:ℝ)^2+Cd := by
  let F := Finset.univ.filter (fun j : Fin N => j≠i)
  let K := fun x => smallExteriorKernel χ (coreRadius δ N) σ d x
  have hq : 0≤charge N := by unfold charge;positivity
  have hmass : (F.card:ℝ) * ((N:ℝ)-1)⁻¹ = 1 := by
    have hc : F.card=N-1 := by
      have hEq : F=Finset.univ.erase i := by ext j; simp [F,Ne.symm]
      rw [hEq,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    rw [hc,Nat.cast_sub (by omega),Nat.cast_one,mul_inv_cancel₀]
    have hN' : (2:ℝ)≤N := by exact_mod_cast hN
    linarith
  have he : exteriorStepRow χ δ σ d f t Z Finset.univ i=
      (∑ j∈F,charge N • K ((Z i).1-(Z j).1))-E f t (Z i).1 := by
    unfold exteriorStepRow
    have hh (j : Fin N) (hj : j∈F) :
        forceRow δ σ f t Z i j-charge N • radialForce χ (coreForce (coreRadius δ N) σ) (d/4) ((Z i).1-(Z j).1)=
          charge N • K ((Z i).1-(Z j).1)-((N:ℝ)-1)⁻¹ • E f t (Z i).1 := by
      unfold forceRow K smallExteriorKernel
      rw [if_neg (Ne.symm (Finset.mem_filter.mp hj).2),smul_sub]
      abel
    change (∑ j∈F,_) = _
    rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hmass,one_smul]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (E_norm_le hf (stop_padded hf ht) _))
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,Real.norm_of_nonneg hq]
  exact (exteriorAbsRow_cap (by omega) χ hχ δ σ d hδ hσ hσ' Z i).2

theorem exteriorSquare_cap {T pad Cd cd δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 2≤N)
    (hδ : 0<δ) (hσ : 0<σ) (hσ' : σ<1) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (d : ℝ)
    (t : ℝ) (Z : Config N) (hCd : Cd≤N) :
    exteriorSquare χ δ σ d T f t Z≤4*(N:ℝ)^5 := by
  unfold exteriorSquare
  have hN' : (2:ℝ)≤N := by exact_mod_cast hN
  calc
    _ ≤ ∑ i : Fin N,(2*(N:ℝ)^2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) ((exteriorStepRow_norm_cap hf hN hδ hσ hσ' χ hχ d _ (tpClamp_mem hf.T_pos.le t) Z i).trans (by nlinarith)) _
    _ = _ := by simp [nsmul_eq_mul];ring

end RepulsiveChaos.StepRest
