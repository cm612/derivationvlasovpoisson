module
public import RepulsiveChaos.Step.Rest.PriceCandidates

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- All required reference kernels for one finite family of dyadic bins. -/
structure PriceKernelData (δ : ℝ) (N J : ℕ) (A M P : ℝ) (μ : Measure Phase) where
  U : PriceBin J → Phase → Phase → ℝ
  W : Phase → Phase → ℝ
  U_meas : ∀ b,Measurable (Function.uncurry (U b))
  W_meas : Measurable (Function.uncurry W)
  U_range : ∀ b z z',0≤U b z z' ∧ U b z z'≤1
  W_range : ∀ z z',0≤W z z' ∧ W z z'≤1
  U_mean : ∀ b z, (∫ y,U b z y ∂μ)≤M*spacingD N*(binRadius δ N b)^2*(binSpeed δ N b)^4
  W_mean : ∀ z, (∫ y,W z y ∂μ)≤P

/-- Per-index price expectation in each of the three support types. -/
noncomputable def priceMeanCap (N J : ℕ) (A M P : ℝ) : PriceIndex N J → ℝ
  | .inl _ => 32*M*spacingD N*(charge N)^2*(A*logScale N)
  | .inr (.inl _) => 32*M^2*(spacingD N)^4*(charge N)^2*(A*logScale N)^7
  | .inr (.inr _) => 32*M^2*(spacingD N)^4*(charge N)^2*(A*logScale N)^7*P

noncomputable def productMeanCap (N J : ℕ) (A M P : ℝ) : PriceIndex N J → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 64*M^2*(spacingD N)^4*(charge N)^2*logScale N^20*(A*logScale N)^6
  | .inr (.inr _) => 64*M^2*(spacingD N)^4*(charge N)^2*logScale N^20*(A*logScale N)^6*P

theorem priceMeanCap_nonneg (N J : ℕ) (hN : 2≤N) (A M P : ℝ)
    (hA : 0≤A) (hM : 0≤M) (hP : 0≤P) (a : PriceIndex N J) : 0≤priceMeanCap N J A M P a := by
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  have hD := spacingD_pos (by omega : 0<N)
  rcases a with a|a|a <;> simp only [priceMeanCap] <;> unfold charge <;> positivity

theorem productMeanCap_nonneg (N J : ℕ) (hN : 2≤N) (A M P : ℝ)
    (hA : 0≤A) (hM : 0≤M) (hP : 0≤P) (a : PriceIndex N J) : 0≤productMeanCap N J A M P a := by
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  rcases a with a|a|a <;> unfold productMeanCap charge <;> first | exact le_rfl | positivity

theorem priceValue_mean (δ : ℝ) (N J : ℕ) (hN : 2≤N) (A M P : ℝ) (hA : 0≤A) (hM : 0≤M) (hP : 0≤P)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : PriceKernelData δ N J A M P μ)
    (a : PriceIndex N J) :
    (∫ Z,priceValue δ N A K.U K.W a Z ∂Measure.pi (fun _ : Fin N => μ))≤priceMeanCap N J A M P a := by
  have hc := coreRadius_pos (show 1≤N by omega) δ
  have hD := spacingD_pos (by omega : 0<N)
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  have hr (b : PriceBin J) : 0<binRadius δ N b := by unfold binRadius;positivity
  have hu (b : PriceBin J) : 0<binSpeed δ N b := by unfold binSpeed;positivity
  by_cases h : PriceIndex.Valid δ N A a
  swap
  · simp [priceValue,priceVisit,h,priceMeanCap_nonneg N J hN A M P hA hM hP a]
  rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩
  · have hbin : BinValid δ N A b := h.2
    simp only [priceValue,priceVisit,h,if_true,priceCoeff,priceMeanCap]
    refine (one_price_moment μ i j h.1 (K.U b) (K.U_meas b) (K.U_range b) M _ _ _ _
      hM hD (hr b) (hu b) (K.U_mean b)).trans ?_
    exact mul_le_mul_of_nonneg_left hbin.2.1 (by positivity)
  · have hv := h
    obtain ⟨hij,hik,hjk,hb,hc'⟩ := h
    have hub := hu b
    have huc := hu c
    have hrc := hr c
    simp only [priceValue,priceVisit,hv,if_true,priceCoeff,priceMeanCap]
    refine (shared_price_moment μ i j k hij hik hjk (K.U b) (K.U c) (K.U_meas b) (K.U_meas c)
      (K.U_range b) (K.U_range c) M _ _ _ _ _ _ hM hD (hr b) (hu b) (hr c) (hu c) (K.U_mean b) (K.U_mean c)).trans ?_
    calc
      _ ≤ 32*M^2*(spacingD N)^3*(charge N)^2*(A*logScale N*spacingD N)*(A*logScale N)^3*(A*logScale N)^3 := by
        gcongr <;> first | positivity | exact hb.2.1 | exact hc'.1 | exact hc'.2.1
      _ = _ := by ring
  · have hv := h
    obtain ⟨hij,hik,hil,hjk,hjl,hkl,hb,hc'⟩ := h
    have hub := hu b
    have huc := hu c
    have hrc := hr c
    simp only [priceValue,priceVisit,hv,if_true,priceCoeff,priceMeanCap]
    refine (disjoint_price_moment μ i j k l hij hik hil hjk hjl hkl (K.U b) (K.U c) K.W (K.U_meas b) (K.U_meas c) K.W_meas
      (K.U_range b) (K.U_range c) K.W_range M _ _ _ _ _ _ P hM hD (hr b) (hu b) (hr c) (hu c) (K.U_mean b) (K.U_mean c) K.W_mean).trans ?_
    calc
      _ ≤ 32*M^2*(spacingD N)^3*(charge N)^2*(A*logScale N*spacingD N)*(A*logScale N)^3*(A*logScale N)^3*P := by
        gcongr <;> first | positivity | exact hb.2.1 | exact hc'.1 | exact hc'.2.1
      _ = _ := by ring

theorem priceProductFlag_mean (δ : ℝ) (N J : ℕ) (hN : 2≤N) (A M P : ℝ) (hA : 0≤A) (hM : 0≤M) (hP : 0≤P)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : PriceKernelData δ N J A M P μ)
    (a : PriceIndex N J) :
    (∫ Z,priceProductFlag δ N A K.U K.W a Z ∂Measure.pi (fun _ : Fin N => μ))≤productMeanCap N J A M P a := by
  have hc := coreRadius_pos (show 1≤N by omega) δ
  have hD := spacingD_pos (by omega : 0<N)
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  have hr (b : PriceBin J) : 0<binRadius δ N b := by unfold binRadius;positivity
  have hu (b : PriceBin J) : 0<binSpeed δ N b := by unfold binSpeed;positivity
  have hq : 0≤charge N := by unfold charge;positivity
  by_cases hflag : productFlag δ N a
  swap
  · simp [priceProductFlag,hflag,productMeanCap_nonneg N J hN A M P hA hM hP a]
  by_cases h : PriceIndex.Valid δ N A a
  swap
  · simp [priceProductFlag,priceVisit,hflag,h,productMeanCap_nonneg N J hN A M P hA hM hP a]
  rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩
  · exact hflag.elim
  · have hv := h
    obtain ⟨hij,hik,hjk,hb,hc'⟩ := h
    have hub := hu b
    have huc := hu c
    have hrc := hr c
    simp only [priceProductFlag,priceVisit,hflag,hv,if_true,productMeanCap]
    refine (price_shared_pair_moment μ i j k hij hik hjk (K.U b) (K.U c) (K.U_meas b) (K.U_meas c) (K.U_range b) (K.U_range c)
      _ _ (K.U_mean b) (K.U_mean c)).trans ?_
    exact bad_product_probability_algebra M (spacingD N) (charge N) _ _ _ _ (logScale N) (A*logScale N)
      hM hD hq (hr b) (hu b) (hr c) (hu c) hL0 (by positivity) hb.2.1 hc'.2.1 hflag
  · have hv := h
    obtain ⟨hij,hik,hil,hjk,hjl,hkl,hb,hc'⟩ := h
    have hub := hu b
    have huc := hu c
    have hrc := hr c
    simp only [priceProductFlag,priceVisit,hflag,hv,if_true,productMeanCap]
    refine (price_disjoint_pair_moment μ i j k l hij hik hil hjk hjl hkl (K.U b) (K.U c) K.W (K.U_meas b) (K.U_meas c) K.W_meas
      (K.U_range b) (K.U_range c) K.W_range _ _ P (K.U_mean b) (K.U_mean c) K.W_mean).trans ?_
    exact mul_le_mul_of_nonneg_right (bad_product_probability_algebra M (spacingD N) (charge N) _ _ _ _ (logScale N) (A*logScale N)
      hM hD hq (hr b) (hu b) (hr c) (hu c) hL0 (by positivity) hb.2.1 hc'.2.1 hflag) hP

end RepulsiveChaos.StepRest
