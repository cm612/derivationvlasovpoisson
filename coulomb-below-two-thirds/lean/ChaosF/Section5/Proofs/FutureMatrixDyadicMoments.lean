module
public import ChaosF.Section5.Proofs.FutureMatrixBall

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Finset
open scoped ENNReal

/-- Abstract conditional first and second moment bounds for the inverse
cube based on single- and double-ball estimates. -/
theorem future_matrix_dyadic_moments {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (d D C : ℝ) (hd : 0<d) (hd1 : d≤1) (hD : 0≤D) (hD1 : D≤1) (hC : 1≤C)
    (K : ℕ) (hK : 2/d≤(2:ℝ)^K) (hK' : (2:ℝ)^K≤4/d)
    (X Y : α→ℝ) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : ∀ z,0≤X z) (hY : ∀ z,0≤Y z)
    (hXmass : ∀ r>0,(μ {z | X z≤r}).toReal≤C*r^3)
    (hYmass : ∀ r>0,(μ {z | Y z≤r}).toReal≤C*r^3)
    (hXYmass : ∀ r s : ℝ,d/4≤r → d/4≤s →
       (μ {z | X z≤r ∧ Y z≤s}).toReal/(r^3*s^3)≤C*((d+D)^3)⁻¹) :
    (∫ z,((max d (X z))^3)⁻¹ ∂μ)≤(1+8*C*K) ∧
    (∫ z,((max d (X z))^3)⁻¹*((max d (Y z))^3)⁻¹ ∂μ)≤
      64*C*((K:ℝ)+1)^2*((d+D)^3)⁻¹ := by
  let r := fun k : ℕ=>(1/2:ℝ)^k
  let w := fun k : ℕ=>(8:ℝ)^(k+1)
  let A := fun k z=>if X z≤r k then w k else 0
  let B := fun k z=>if Y z≤r k then w k else 0
  let P := fun z=>1+∑ k∈range K,A k z
  let Q := fun z=>1+∑ k∈range K,B k z
  have hw (k : ℕ) : 0<w k := by unfold w; positivity
  have hr (k : ℕ) : 0<r k := by unfold r; positivity
  have he (k : ℕ) : w k*(r k)^3=8 := by
    unfold w r
    rw [pow_succ,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
    rw [show (8:ℝ)^k*8*((1/8:ℝ)^k)=8*((8:ℝ)^k*(1/8:ℝ)^k) by ring,← mul_pow]
    norm_num
  have hAb (k : ℕ) (z : α) : 0≤A k z ∧ A k z≤w k := by unfold A; split <;> simp [hw k |>.le]
  have hBb (k : ℕ) (z : α) : 0≤B k z ∧ B k z≤w k := by unfold B; split <;> simp [hw k |>.le]
  have hAm (k : ℕ) : Measurable (A k) := Measurable.ite (measurableSet_le hXm measurable_const) measurable_const measurable_const
  have hBm (k : ℕ) : Measurable (B k) := Measurable.ite (measurableSet_le hYm measurable_const) measurable_const measurable_const
  have hAi (k : ℕ) : Integrable (A k) μ := visit_integrable_bounded μ _ (hAm k) (w k) (hAb k)
  have hBi (k : ℕ) : Integrable (B k) μ := visit_integrable_bounded μ _ (hBm k) (w k) (hBb k)
  have hPi : Integrable P μ := (integrable_const 1).add (integrable_finsetSum _ (fun k _=>hAi k))
  have hQi : Integrable Q μ := (integrable_const 1).add (integrable_finsetSum _ (fun k _=>hBi k))
  have hP (z : α) : ((max d (X z))^3)⁻¹≤P z := future_matrix_cube_dom d (X z) hd (hX z) K hK
  have hQ (z : α) : ((max d (Y z))^3)⁻¹≤Q z := future_matrix_cube_dom d (Y z) hd (hY z) K hK
  have hAn (k : ℕ) : ∫ z,A k z ∂μ≤8*C := by
    have hEq : A k=({z | X z≤r k} : Set α).indicator (fun _=>w k) := by funext z; by_cases h : X z≤r k <;> simp [A,h]
    rw [hEq,integral_indicator (measurableSet_le hXm measurable_const),setIntegral_const,smul_eq_mul,Measure.real_def]
    exact (mul_le_mul_of_nonneg_right (hXmass (r k) (hr k)) (hw k).le).trans_eq (by rw [mul_assoc,mul_comm ((r k)^3) (w k),he]; ring)
  have hBn (k : ℕ) : ∫ z,B k z ∂μ≤8*C := by
    have hEq : B k=({z | Y z≤r k} : Set α).indicator (fun _=>w k) := by funext z; by_cases h : Y z≤r k <;> simp [B,h]
    rw [hEq,integral_indicator (measurableSet_le hYm measurable_const),setIntegral_const,smul_eq_mul,Measure.real_def]
    exact (mul_le_mul_of_nonneg_right (hYmass (r k) (hr k)) (hw k).le).trans_eq (by rw [mul_assoc,mul_comm ((r k)^3) (w k),he]; ring)
  have hABi (k l : ℕ) : Integrable (fun z=>A k z*B l z) μ :=
    visit_integrable_bounded μ _ ((hAm k).mul (hBm l)) (w k*w l) (fun z=>⟨mul_nonneg (hAb k z).1 (hBb l z).1,
      mul_le_mul (hAb k z).2 (hBb l z).2 (hBb l z).1 (hw k).le⟩)
  have hABn (k l : ℕ) (hk : k∈range K) (hl : l∈range K) :
      ∫ z,A k z*B l z ∂μ≤64*C*((d+D)^3)⁻¹ := by
    let J := {z : α | X z≤r k ∧ Y z≤r l}
    have hJ : MeasurableSet J := (measurableSet_le hXm measurable_const).inter (measurableSet_le hYm measurable_const)
    have hEq : (fun z=>A k z*B l z)=J.indicator (fun _=>w k*w l) := by
      funext z
      by_cases h₁ : X z≤r k <;> by_cases h₂ : Y z≤r l <;> simp [A,B,J,h₁,h₂]
    rw [hEq,integral_indicator hJ,setIntegral_const,smul_eq_mul,Measure.real_def]
    have hh := (div_le_iff₀ (by positivity : 0<(r k)^3*(r l)^3)).mp
      (hXYmass (r k) (r l) (future_matrix_radius d hd K k hK' (mem_range.mp hk))
        (future_matrix_radius d hd K l hK' (mem_range.mp hl)))
    calc
      _ ≤ (C*((d+D)^3)⁻¹*((r k)^3*(r l)^3))*(w k*w l) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = C*((d+D)^3)⁻¹*((w k*(r k)^3)*(w l*(r l)^3)) := by ring
      _ = _ := by rw [he,he]; ring
  have hAs : ∫ z,∑ k∈range K,A k z ∂μ≤(K:ℝ)*(8*C) := by
    rw [integral_finsetSum _ (fun k _=>hAi k)]
    exact (sum_le_sum fun k _=>hAn k).trans_eq (by simp)
  have hBs : ∫ z,∑ k∈range K,B k z ∂μ≤(K:ℝ)*(8*C) := by
    rw [integral_finsetSum _ (fun k _=>hBi k)]
    exact (sum_le_sum fun k _=>hBn k).trans_eq (by simp)
  refine ⟨?_,?_⟩
  · have hh := integral_mono_of_nonneg (Eventually.of_forall fun z=>by positivity : ∀ᵐ z ∂μ,0≤((max d (X z))^3)⁻¹)
      hPi (Eventually.of_forall hP)
    unfold P at hh
    rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun k _=>hAi k)),integral_const] at hh
    simp only [probReal_univ,one_smul] at hh
    linarith
  · have hPP : Integrable (fun z=>P z*Q z) μ := by
      refine visit_integrable_bounded μ _ ?_ ((1+∑ k∈range K,w k)^2) ?_
      · exact ((measurable_const.add (Finset.measurable_sum _ fun k _=>hAm k)).mul
          (measurable_const.add (Finset.measurable_sum _ fun k _=>hBm k)))
      · intro z
        have hp : 0≤P z ∧ P z≤1+∑ k∈range K,w k := ⟨by unfold P; exact add_nonneg one_pos.le (sum_nonneg fun k _=>(hAb k z).1),by unfold P; gcongr; exact (hAb _ _).2⟩
        have hq : 0≤Q z ∧ Q z≤1+∑ k∈range K,w k := ⟨by unfold Q; exact add_nonneg one_pos.le (sum_nonneg fun k _=>(hBb k z).1),by unfold Q; gcongr; exact (hBb _ _).2⟩
        exact ⟨mul_nonneg hp.1 hq.1,by rw [sq]; exact mul_le_mul hp.2 hq.2 hq.1 (by positivity [sum_nonneg (s:=range K) fun k _=>(hw k).le])⟩
    have hh := integral_mono_of_nonneg
      (Eventually.of_forall fun z=>by positivity : ∀ᵐ z ∂μ,0≤((max d (X z))^3)⁻¹*((max d (Y z))^3)⁻¹)
      hPP (Eventually.of_forall fun z=>mul_le_mul (hP z) (hQ z) (by positivity) ((by positivity : 0≤((max d (X z))^3)⁻¹).trans (hP z)))
    let S := fun z=>∑ k∈range K,∑ l∈range K,A k z*B l z
    have hS : Integrable S μ := integrable_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>hABi k l))
    have hEq : (fun z=>P z*Q z)=fun z=>1+(∑ k∈range K,A k z)+(∑ l∈range K,B l z)+S z := by
      funext z
      unfold P Q S
      rw [add_mul,one_mul,mul_add,mul_one,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      ring
    rw [hEq] at hh
    have hIA : Integrable (fun z=>∑ k∈range K,A k z) μ := integrable_finsetSum _ (fun k _=>hAi k)
    have hIB : Integrable (fun z=>∑ k∈range K,B k z) μ := integrable_finsetSum _ (fun k _=>hBi k)
    have hIAB := ((integrable_const (μ:=μ) (1:ℝ)).add hIA).add hIB
    have hAdd₁ := integral_add hIAB hS
    change (∫ z,1+(∑ k∈range K,A k z)+(∑ l∈range K,B l z)+S z ∂μ)=_ at hAdd₁
    rw [hAdd₁] at hh
    have hAdd₂ := integral_add ((integrable_const (μ:=μ) (1:ℝ)).add hIA) hIB
    change (∫ z,1+(∑ k∈range K,A k z)+(∑ l∈range K,B l z) ∂μ)=_ at hAdd₂
    change _≤(∫ z,1+(∑ k∈range K,A k z)+(∑ l∈range K,B l z) ∂μ)+_ at hh
    rw [hAdd₂] at hh
    have hAdd₃ := integral_add (integrable_const (μ:=μ) (1:ℝ)) hIA
    change (∫ z,1+(∑ k∈range K,A k z) ∂μ)=_ at hAdd₃
    change _≤((∫ z,1+(∑ k∈range K,A k z) ∂μ)+(∫ z,∑ l∈range K,B l z ∂μ))+_ at hh
    rw [hAdd₃,integral_const] at hh
    simp only [probReal_univ,one_smul] at hh
    have hSs : ∫ z,S z ∂μ≤(K:ℝ)^2*(64*C*((d+D)^3)⁻¹) := by
      unfold S
      rw [integral_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>hABi k l))]
      calc
        _ ≤ ∑ k∈range K,∑ l∈range K,64*C*((d+D)^3)⁻¹ := by
          apply sum_le_sum; intro k hk
          rw [integral_finsetSum _ (fun l _=>hABi k l)]
          exact sum_le_sum fun l hl=>hABn k l hk hl
        _ = _ := by simp; ring
    have hdd : 1/8≤((d+D)^3)⁻¹ := by
      rw [show (1/8:ℝ)=((2:ℝ)^3)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) (by gcongr; linarith)
    have hC0 : 0≤C := zero_le_one.trans hC
    have hK0 : 0≤(K:ℝ) := Nat.cast_nonneg _
    have hbase : 8*C≤64*C*((d+D)^3)⁻¹ := by nlinarith [mul_le_mul_of_nonneg_left hdd hC0]
    have hbase1 : 1≤64*C*((d+D)^3)⁻¹ := by linarith
    refine hh.trans ?_
    calc
      _ ≤ 1+(K:ℝ)*(8*C)+(K:ℝ)*(8*C)+(K:ℝ)^2*(64*C*((d+D)^3)⁻¹) := by linarith [hAs,hBs,hSs]
      _ ≤ (64*C*((d+D)^3)⁻¹)+(K:ℝ)*(64*C*((d+D)^3)⁻¹)+(K:ℝ)*(64*C*((d+D)^3)⁻¹)+(K:ℝ)^2*(64*C*((d+D)^3)⁻¹) := by gcongr
      _ = _ := by ring

end ChaosF.Proofs
