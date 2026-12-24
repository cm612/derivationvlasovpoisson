module
public import ChaosF.Section5.Proofs.FutureTuplePair

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter

/-- Three-edge tree: the last edge is attached at either the centre
or the end of the second edge. -/
theorem future_tuple_three {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k l p : Fin N) (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hp : p=i ∨ p=k)
    (U V W : α→α→ℝ) (M R S m n o : ℝ)
    (hM : 0≤M) (hR : 0≤R) (hS : 0≤S) (hm : 0≤m) (hn : 0≤n) (ho : 0≤o)
    (hUm : Measurable (Function.uncurry U)) (hVm : Measurable (Function.uncurry V)) (hWm : Measurable (Function.uncurry W))
    (hUb : ∀ x y,0≤U x y ∧ U x y≤M) (hVb : ∀ x y,0≤V x y ∧ V x y≤R) (hWb : ∀ x y,0≤W x y ∧ W x y≤S)
    (hmean : ∀ x,∫ y,U x y ∂μ≤m) (hmean' : ∀ x,∫ y,V x y ∂μ≤n) (hmean'' : ∀ x,∫ y,W x y ∂μ≤o) :
    (∫ Z,U (Z i) (Z j)*V (Z i) (Z k)*W (Z p) (Z l) ∂Measure.pi (fun _ : Fin N=>μ))≤m*n*o := by
  let G := fun Z : Fin N→α=>U (Z i) (Z j)*V (Z i) (Z k)
  have hGm : Measurable G :=
    (hUm.comp (show Measurable (fun Z : Fin N→α=>(Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))).mul
      (hVm.comp (show Measurable (fun Z : Fin N→α=>(Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k)))
  have hGb (Z : Fin N→α) : 0≤G Z ∧ G Z≤M*R :=
    ⟨mul_nonneg (hUb _ _).1 (hVb _ _).1,mul_le_mul (hUb _ _).2 (hVb _ _).2 (hVb _ _).1 hM⟩
  have hpl : p≠l := hp.elim (fun h=>h▸hil) (fun h=>h▸hkl)
  have h := future_tuple_leaf μ p l hpl W S o hS ho hWm hWb hmean'' G (M*R) (mul_nonneg hM hR) hGm hGb
    (fun Z z=>by unfold G; rw [Function.update_of_ne hil,Function.update_of_ne hjl,Function.update_of_ne hkl])
  have hG := future_tuple_two μ i j k hij hik hjk U V M R m n hM hR hm hn hUm hVm hUb hVb hmean hmean'
  calc
    _ = ∫ Z,W (Z p) (Z l)*G Z ∂Measure.pi (fun _ : Fin N=>μ) := by apply integral_congr_ae; filter_upwards [] with Z; unfold G; ring
    _ ≤ _ := h
    _ ≤ o*(m*n) := mul_le_mul_of_nonneg_left hG ho
    _ = _ := by ring

/-- The only cycle in the three-edge energy is a triangle. Integrate
its third label by the uniform second-moment bound. -/
theorem future_tuple_triangle {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (U B : α→α→ℝ) (M R m n : ℝ) (hM : 0≤M) (hR : 0≤R) (hm : 0≤m) (hn : 0≤n)
    (hUm : Measurable (Function.uncurry U)) (hBm : Measurable (Function.uncurry B))
    (hUb : ∀ x y,0≤U x y ∧ U x y≤M) (hBb : ∀ x y,0≤B x y ∧ B x y≤R)
    (hmean : ∀ x,∫ y,U x y ∂μ≤m) (hsecond : ∀ x,∫ y,(B x y)^2 ∂μ≤n) :
    (∫ Z,U (Z i) (Z j)*B (Z i) (Z k)*B (Z j) (Z k) ∂Measure.pi (fun _ : Fin N=>μ))≤m*n := by
  let P := Measure.pi (fun _ : Fin N=>μ)
  let G := fun Z : Fin N→α=>U (Z i) (Z j)
  let F := fun Z : Fin N→α=>G Z*B (Z i) (Z k)*B (Z j) (Z k)
  have hGm : Measurable G := hUm.comp
    (show Measurable (fun Z : Fin N→α=>(Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hB₁ : Measurable (fun Z : Fin N→α=>B (Z i) (Z k)) := hBm.comp
    (show Measurable (fun Z : Fin N→α=>(Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hB₂ : Measurable (fun Z : Fin N→α=>B (Z j) (Z k)) := hBm.comp
    (show Measurable (fun Z : Fin N→α=>(Z j,Z k)) from (measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hFm : Measurable F := (hGm.mul hB₁).mul hB₂
  have hGb := fun Z : Fin N→α=>hUb (Z i) (Z j)
  have hFb (Z : Fin N→α) : 0≤F Z ∧ F Z≤M*R*R :=
    ⟨mul_nonneg (mul_nonneg (hGb Z).1 (hBb _ _).1) (hBb _ _).1,mul_le_mul
      (mul_le_mul (hGb Z).2 (hBb _ _).2 (hBb _ _).1 hM) (hBb _ _).2 (hBb _ _).1 (mul_nonneg hM hR)⟩
  have hFi : Integrable F P := visit_integrable_bounded P F hFm _ hFb
  have hGi : Integrable G P := visit_integrable_bounded P G hGm _ hGb
  have hRow (Z : Fin N→α) : (∫ y,F (Function.update Z k y) ∂μ)≤n*G Z := by
    have hEq (y : α) : F (Function.update Z k y)=G Z*(B (Z i) y*B (Z j) y) := by
      unfold F G; rw [Function.update_self,Function.update_of_ne hik,Function.update_of_ne hjk]; ring
    simp_rw [hEq]; rw [integral_const_mul]
    have hBrow (x : α) : Measurable (B x) := hBm.comp (measurable_const.prodMk measurable_id)
    have hI₁ (x : α) : Integrable (fun y=>(B x y)^2) μ := visit_integrable_bounded μ _ ((hBrow x).pow_const 2) (R^2)
      (fun y=>⟨sq_nonneg _,pow_le_pow_left₀ (hBb _ _).1 (hBb _ _).2 2⟩)
    have hI₂ : Integrable (fun y=>((B (Z i) y)^2+(B (Z j) y)^2)/2) μ := ((hI₁ _).add (hI₁ _)).div_const _
    have hCS := integral_mono_of_nonneg (f:=fun y=>B (Z i) y*B (Z j) y) (Filter.Eventually.of_forall fun y=>mul_nonneg (hBb _ _).1 (hBb _ _).1) hI₂
      (Filter.Eventually.of_forall fun y=>by nlinarith [sq_nonneg (B (Z i) y-B (Z j) y)])
    rw [integral_div,integral_add (hI₁ _) (hI₁ _)] at hCS
    have hh : (∫ y,B (Z i) y*B (Z j) y ∂μ)≤n := by linarith [hsecond (Z i),hsecond (Z j)]
    exact (mul_le_mul_of_nonneg_left hh (hGb Z).1).trans_eq (by ring)
  have h := future_tuple_condition μ k F (fun Z=>n*G Z) hFm (hGm.const_mul _) (fun Z=>(hFb Z).1)
    (fun Z=>mul_nonneg hn (hGb Z).1) hFi (hGi.const_mul _) (fun Z y=>by unfold G; rw [Function.update_of_ne hik,Function.update_of_ne hjk])
    (fun Z=>by
      have hmeas : Measurable (fun y=>F (Function.update Z k y)) := by
        have heq : (fun y=>F (Function.update Z k y))=fun y=>G Z*B (Z i) y*B (Z j) y := by
          funext y; unfold F G; rw [Function.update_self,Function.update_of_ne hik,Function.update_of_ne hjk]
        rw [heq]
        have h₁ : Measurable (B (Z i)) := hBm.comp (measurable_const.prodMk measurable_id)
        have h₂ : Measurable (B (Z j)) := hBm.comp (measurable_const.prodMk measurable_id)
        exact (h₁.const_mul _).mul h₂
      have hI := visit_integrable_bounded μ _ hmeas (M*R*R) (fun y=>hFb (Function.update Z k y))
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun y=>(hFb (Function.update Z k y)).1)]
      exact ENNReal.ofReal_le_ofReal (hRow Z))
  rw [integral_const_mul] at h
  have hG := future_tuple_pair μ i j hij U M m hM hm hUm hUb hmean
  exact (h.trans (mul_le_mul_of_nonneg_left hG hn)).trans_eq (by ring)

end ChaosF.Proofs
