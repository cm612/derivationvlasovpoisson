module
public import ChaosF.Section5.Proofs.FutureTuplePair

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter

/-- Two prescribed centres for a joint visit, with the other internal
pair joining those two centres. Integrate the visiting mark first. -/
theorem future_joint_tuple_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (D : α→α→α→ℝ) (P : α→α→ℝ) (M R m n : ℝ)
    (hM : 0≤M) (hR : 0≤R) (hm : 0≤m) (hn : 0≤n)
    (hDm : Measurable (fun p : α×α×α=>D p.1 p.2.1 p.2.2))
    (hPm : Measurable (Function.uncurry P))
    (hDb : ∀ x y z,0≤D x y z ∧ D x y z≤M) (hPb : ∀ x y,0≤P x y ∧ P x y≤R)
    (hDmean : ∀ x y,∫ z,D x y z ∂μ≤m) (hPmean : ∀ x,∫ y,P x y ∂μ≤n) :
    (∫ Z,D (Z k) (Z i) (Z j)*P (Z i) (Z k) ∂Measure.pi (fun _ : Fin N=>μ))≤m*n := by
  let μN := Measure.pi (fun _ : Fin N=>μ)
  let G := fun Z : Fin N→α=>P (Z i) (Z k)
  let F := fun Z : Fin N→α=>D (Z k) (Z i) (Z j)*G Z
  have hGm : Measurable G := hPm.comp (show Measurable (fun Z : Fin N→α=>(Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hFm : Measurable F := (hDm.comp (show Measurable (fun Z : Fin N→α=>(Z k,Z i,Z j)) from
    (measurable_pi_apply k).prodMk ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))).mul hGm
  have hGb (Z : Fin N→α) := hPb (Z i) (Z k)
  have hFb (Z : Fin N→α) : 0≤F Z ∧ F Z≤M*R := ⟨mul_nonneg (hDb _ _ _).1 (hGb Z).1,
    mul_le_mul (hDb _ _ _).2 (hGb Z).2 (hGb Z).1 hM⟩
  have hFi : Integrable F μN := visit_integrable_bounded μN F hFm _ hFb
  have hGi : Integrable G μN := visit_integrable_bounded μN G hGm _ (fun Z=>hGb Z)
  have h := future_tuple_condition μ j F (fun Z=>m*G Z) hFm (hGm.const_mul _) (fun Z=>(hFb Z).1)
    (fun Z=>mul_nonneg hm (hGb Z).1) hFi (hGi.const_mul _)
    (fun Z z=>by unfold G; rw [Function.update_of_ne hij,Function.update_of_ne hjk.symm])
    (fun Z=>by
      have hEq (z : α) : F (Function.update Z j z)=D (Z k) (Z i) z*G Z := by
        unfold F G; rw [Function.update_self,Function.update_of_ne hij,Function.update_of_ne hjk.symm]
      simp_rw [hEq,ENNReal.ofReal_mul (hDb _ _ _).1]
      have hDm' : Measurable (D (Z k) (Z i)) := hDm.comp (show Measurable (fun z : α=>(Z k,Z i,z)) by fun_prop)
      have hDi := visit_integrable_bounded μ _ hDm' M (hDb (Z k) (Z i))
      rw [lintegral_mul_const _ hDm'.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ fun z=>(hDb _ _ _).1),
        ENNReal.ofReal_mul hm]
      simpa only [mul_comm] using mul_le_mul_right (ENNReal.ofReal_le_ofReal (hDmean (Z k) (Z i))) (ENNReal.ofReal (G Z)))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (future_tuple_pair μ i k hik P R n hR hn hPm hPb hPmean) hm)

/-- Repeated encounter edge and a fresh internal edge attached to
either endpoint: the fresh leaf is integrated out first. -/
theorem future_repeat_joint_tuple_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k p : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hp : p=i ∨ p=j)
    (D : α→α→α→ℝ) (P : α→α→ℝ) (M R m n : ℝ)
    (hM : 0≤M) (hR : 0≤R) (hm : 0≤m) (hn : 0≤n)
    (hDm : Measurable (fun p : α×α×α=>D p.1 p.2.1 p.2.2))
    (hPm : Measurable (Function.uncurry P))
    (hDb : ∀ x y z,0≤D x y z ∧ D x y z≤M) (hPb : ∀ x y,0≤P x y ∧ P x y≤R)
    (hDmean : ∀ x y,∫ z,D x y z ∂μ≤m) (hPmean : ∀ x,∫ y,P x y ∂μ≤n) :
    (∫ Z,D (Z i) (Z i) (Z j)*P (Z p) (Z k) ∂Measure.pi (fun _ : Fin N=>μ))≤m*n := by
  let U := fun x y=>D x x y
  have hUm : Measurable (Function.uncurry U) := hDm.comp (show Measurable (fun p : α×α=>(p.1,p.1,p.2)) by fun_prop)
  let G := fun Z : Fin N→α=>U (Z i) (Z j)
  have hGm : Measurable G := hUm.comp (show Measurable (fun Z : Fin N→α=>(Z i,Z j)) by exact (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hpk : p≠k := hp.elim (fun h=>h▸hik) (fun h=>h▸hjk)
  have h := future_tuple_leaf μ p k hpk P R n hR hn hPm hPb hPmean G M hM hGm (fun Z=>hDb _ _ _)
    (fun Z z=>by unfold G; rw [Function.update_of_ne hik,Function.update_of_ne hjk])
  have hG := future_tuple_pair μ i j hij U M m hM hm hUm (fun x y=>hDb x x y) (fun x=>hDmean x x)
  calc
    _ = ∫ Z,P (Z p) (Z k)*G Z ∂Measure.pi (fun _ : Fin N=>μ) := by apply integral_congr_ae; filter_upwards [] with Z; unfold G U; ring
    _ ≤ _ := h
    _ ≤ n*m := mul_le_mul_of_nonneg_left hG hn
    _ = _ := by ring
end ChaosF.Proofs
