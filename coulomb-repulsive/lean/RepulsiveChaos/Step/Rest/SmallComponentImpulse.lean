module
public import RepulsiveChaos.Step.Rest.SmallComponentWork
public import RepulsiveChaos.Step.Rest.ExteriorAbsRows
public import RepulsiveChaos.Step.Rest.LabelDuhamel

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem pairForce_nonneg {N : ℕ} (δ σ : ℝ) (Z : Config N) (i j : Fin N) :
    0≤physicalPairForce δ σ Z i j := by unfold physicalPairForce charge;positivity

theorem pairForce_symm {N : ℕ} (δ σ : ℝ) (Z : Config N) (i j : Fin N) :
    physicalPairForce δ σ Z i j=physicalPairForce δ σ Z j i := by
  unfold physicalPairForce
  rw [← neg_sub (Z i).1 (Z j).1,coreForce_odd,norm_neg]

theorem pairForce_diag {N : ℕ} (δ σ : ℝ) (Z : Config N) (i : Fin N) :
    physicalPairForce δ σ Z i i=0 := by simp [physicalPairForce,coreForce]

/-- Incident force row is bounded by twice the ordered pair sum. -/
theorem incident_force_le_work {N : ℕ} (δ σ : ℝ) (Z : Config N) (J : Finset (Fin N))
    (i : Fin N) (hi : i∈J) (s : ℝ) (hs : 0<s) :
    s*(∑ j∈J,physicalPairForce δ σ Z i j)≤
      2*(∑ j∈J,∑ k∈J.filter (fun k => j < k),
        physicalPairForce δ σ Z j k*(s+pairSpeed Z j k)) := by
  let F := fun j k => physicalPairForce δ σ Z j k
  let W := fun j => ∑ k∈J.filter (fun k => j < k),F j k*(s+pairSpeed Z j k)
  have hW (j : Fin N) : 0≤W j := Finset.sum_nonneg fun k _ =>
    mul_nonneg (pairForce_nonneg δ σ Z j k) (by unfold pairSpeed;positivity)
  have hlow : (∑ j∈J, if j < i then s*F i j else 0)≤∑ j∈J,W j := by
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with h
    · have hmem : i∈J.filter (fun k => j < k) := Finset.mem_filter.mpr ⟨hi,h⟩
      rw [show F i j=F j i from pairForce_symm δ σ Z i j]
      calc
        _ ≤ F j i*(s+pairSpeed Z j i) := by
          rw [mul_comm s];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (pairForce_nonneg δ σ Z j i)
        _ ≤ W j := Finset.single_le_sum (f:=fun k => F j k*(s+pairSpeed Z j k)) (fun k _ => mul_nonneg (pairForce_nonneg δ σ Z j k) (by unfold pairSpeed;positivity)) hmem
    · exact hW j
  have hupp : (∑ j∈J, if i < j then s*F i j else 0)≤∑ j∈J,W j := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans (Finset.single_le_sum (fun j _ => hW j) hi)
    rw [mul_comm s]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (pairForce_nonneg δ σ Z i j)
  rw [Finset.mul_sum]
  change (∑ j∈J,s*F i j)≤2*∑ j∈J,W j
  have he : (∑ j∈J,s*F i j) = (∑ j∈J,if j < i then s*F i j else 0)+∑ j∈J,if i < j then s*F i j else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rcases lt_trichotomy j i with h|h|h
    · simp [h,not_lt_of_gt h]
    · subst j; simp [F,pairForce_diag]
    · simp [h,not_lt_of_gt h]
  rw [he]
  linarith

/-- The absolute force on any member is controlled by its component's
interior and exterior scalar impulses. -/
theorem force_norm_le_component {N : ℕ} (δ σ : ℝ) (Z : Config N) (J : Finset (Fin N))
    (i : Fin N) (hi : i∈J) :
    ‖force δ σ Z i‖≤(∑ j∈J,physicalPairForce δ σ Z i j)+
      ∑ j∈J,∑ k∈Finset.univ.filter (fun k => k∉J),physicalPairForce δ σ Z j k := by
  have hq : 0≤charge N := by unfold charge;positivity
  have hh : ‖force δ σ Z i‖≤∑ j : Fin N,physicalPairForce δ σ Z i j := by
    unfold force CoulombCutoff.particleForce
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq).trans ?_
    unfold physicalPairForce
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => by positivity)
  have hsplit : (∑ j : Fin N,physicalPairForce δ σ Z i j)=
      (∑ j∈J,physicalPairForce δ σ Z i j)+
      ∑ j∈Finset.univ.filter (fun j => j∉J),physicalPairForce δ σ Z i j := by
    have h := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun j => j∈J)
      (f:=fun j => physicalPairForce δ σ Z i j)
    rw [show (Finset.univ.filter (fun j => j∈J))=J by ext j; simp] at h
    exact h.symm
  rw [hsplit] at hh
  exact hh.trans (add_le_add_right (Finset.single_le_sum
    (fun j _ => Finset.sum_nonneg fun k _ => pairForce_nonneg δ σ Z j k) hi) _)

/-- Basic continuity for integrating component forces. -/
theorem physicalPairForce_continuous {N : ℕ} (hN : 1≤N) (δ σ : ℝ)
    (hσ : 0<σ) (hσ' : σ<1) (γ : ℝ → Config N) (hc : Continuous γ) (i j : Fin N) :
    Continuous (fun t => physicalPairForce δ σ (γ t) i j) := by
  unfold physicalPairForce
  exact continuous_const.mul (((coreForce_bound (coreRadius_pos hN δ) hσ hσ').1.comp
    ((continuous_fst.comp ((continuous_apply i).comp hc)).sub
      (continuous_fst.comp ((continuous_apply j).comp hc)))).norm)

theorem physicalForce_continuous {N : ℕ} (hN : 1≤N) (δ σ : ℝ)
    (hσ : 0<σ) (hσ' : σ<1) (γ : ℝ → Config N) (hc : Continuous γ) (i : Fin N) :
    Continuous (fun t => force δ σ (γ t) i) := by
  unfold force CoulombCutoff.particleForce
  exact (continuous_finsetSum _ fun j _ => (coreForce_bound (coreRadius_pos hN δ) hσ hσ').1.comp
    ((continuous_fst.comp ((continuous_apply i).comp hc)).sub
      (continuous_fst.comp ((continuous_apply j).comp hc)))).const_smul ((N:ℝ)⁻¹)

/-- Component scalar weighted work and exterior impulse control every
member's absolute acceleration integral. -/
theorem component_accel_integral {N : ℕ} (hN : 1≤N) (δ σ a b s : ℝ) (hs : 0<s)
    (hσ : 0<σ) (hσ' : σ<1) (γ : ℝ → Config N) (hc : Continuous γ)
    (J : Finset (Fin N)) (i : Fin N) (hi : i∈J) :
    (∫ t in Icc a b,‖force δ σ (γ t) i‖) ≤
      2/s*(∫ t in Icc a b,∑ j∈J,∑ k∈J.filter (fun k => j < k),
        physicalPairForce δ σ (γ t) j k*(s+pairSpeed (γ t) j k))+
      physicalExterior δ σ γ (fun _ => J) a b := by
  let U := fun t => ∑ j∈J,physicalPairForce δ σ (γ t) i j
  let W := fun t => ∑ j∈J,∑ k∈J.filter (fun k => j < k),physicalPairForce δ σ (γ t) j k*(s+pairSpeed (γ t) j k)
  let E := fun t => ∑ j∈J,∑ k∈Finset.univ.filter (fun k => k∉J),physicalPairForce δ σ (γ t) j k
  have hU : Continuous U := continuous_finsetSum _ fun j _ => physicalPairForce_continuous hN δ σ hσ hσ' γ hc i j
  have hE : Continuous E := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    physicalPairForce_continuous hN δ σ hσ hσ' γ hc j k
  have hW : Continuous W := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    (physicalPairForce_continuous hN δ σ hσ hσ' γ hc j k).mul
      (continuous_const.add ((continuous_snd.comp ((continuous_apply j).comp hc)).sub
        (continuous_snd.comp ((continuous_apply k).comp hc))).norm)
  have hUi := hU.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=a) (b:=b))
  have hEi := hE.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=a) (b:=b))
  have hWi := hW.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=a) (b:=b))
  have hFi := (physicalForce_continuous hN δ σ hσ hσ' γ hc i).norm.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=a) (b:=b))
  have hmain := setIntegral_mono_on hFi (hUi.add hEi) isClosed_Icc.measurableSet
    (fun t _ => force_norm_le_component δ σ (γ t) J i hi)
  change _ ≤ ∫ t in Icc a b,U t+E t at hmain
  rw [integral_add hUi hEi] at hmain
  have hrow : (∫ t in Icc a b,U t)≤2/s*(∫ t in Icc a b,W t) := by
    have hh := setIntegral_mono_on (hUi.const_mul s) (hWi.const_mul 2) isClosed_Icc.measurableSet
      (fun t _ => incident_force_le_work δ σ (γ t) J i hi s hs)
    rw [integral_const_mul,integral_const_mul] at hh
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs).mpr (by linarith)
  exact hmain.trans (add_le_add_left hrow _)

end RepulsiveChaos.StepRest
