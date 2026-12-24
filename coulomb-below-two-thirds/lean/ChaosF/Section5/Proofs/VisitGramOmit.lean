module
public import ChaosF.Section5.Proofs.VisitGram

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter RepulsiveChaos
open scoped ENNReal

/-- One omission test controls both the visit row and the Gram row.
The Gram diagonal is added explicitly after the off-diagonal test. -/
theorem visit_gram_omit {α : Type} [MeasurableSpace α] (a C : ℝ) (ha : 0<a) (hC : 0<C) :
    ∃ B : ℝ,0<B ∧ ∃ k N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (W : α → α → ℝ) (m : ℝ),0<m →
        Measurable (Function.uncurry W) → (∀ z z',W z z'=W z' z) →
        (∀ z z',0≤W z z' ∧ W z z'≤C) →
        (∀ z,∫ z',W z z' ∂μ≤C*m/N) →
        ∃ G : Set (Fin N → α),MeasurableSet G ∧
          (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
          ∀ Z∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤B*logScale N^k*likelihoodScale N ∧
            (∀ i,∑ j ∈ Dᶜ.erase i,W (Z i) (Z j)≤B*logScale N^k*(1+m)) ∧
            ∀ i∈Dᶜ,∑ j∈Dᶜ,visitGram μ N W (Z i) (Z j)≤B*logScale N^k*(m+m^2) := by
  obtain ⟨Co,hCo,k,N₀,hO⟩ := omit_rows (α:=α) (100315*eta) a 1 0 (by norm_num [eta]) ha one_pos
  let B := Co+2*C*Co+C^2*(2*Co+1)
  have hB : 0<B := by positivity
  refine ⟨B,hB,k,N₀,?_⟩
  intro N hN h2 μ _ W m hm hWm hWs hWb hWr
  let V := visitGram μ N W
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hVm,hVb,hVr⟩ := visit_gram_moments μ N (by omega) W C m hC hm hWm hWs hWb hWr
  let d₁ := C*(1+m)
  let d₂ := C^2*(m+m^2)
  have hd₁ : 0<d₁ := by positivity
  have hd₂ : 0<d₂ := by positivity
  let U := fun z z'=>(W z z'/d₁+V z z'/d₂)/2
  have hUm : Measurable (Function.uncurry U) := ((hWm.div_const _).add (hVm.div_const _)).div_const _
  have hUb (z z' : α) : 0≤U z z' ∧ U z z'≤1 := by
    have h1 : W z z'/d₁≤1 := (div_le_one hd₁).mpr ((hWb z z').2.trans (by unfold d₁; nlinarith [mul_nonneg hC.le hm.le]))
    have h2 : V z z'/d₂≤1 := (div_le_one hd₂).mpr ((hVb z z').2.trans (by unfold d₂; nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg m)]))
    exact ⟨div_nonneg (add_nonneg (div_nonneg (hWb z z').1 hd₁.le) (div_nonneg (hVb z z').1 hd₂.le)) (by norm_num),by unfold U; linarith⟩
  have hUr (z : α) : (N:ℝ)*(∫ z',U z z' ∂μ)≤1*RepulsiveChaos.logScale N^0 := by
    have hI₁ : Integrable (W z) μ := (integrable_const C).mono'
      (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hWb z y).1]; exact (hWb z y).2)
    have hI₂ : Integrable (V z) μ := (integrable_const (C^2*m)).mono'
      (hVm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hVb z y).1]; exact (hVb z y).2)
    have h1 : (N:ℝ)*(∫ y,W z y ∂μ)/d₁≤1 := by
      apply (div_le_one hd₁).mpr
      have hh := mul_le_mul_of_nonneg_left (hWr z) hn.le
      rw [show (N:ℝ)*(C*m/N)=C*m by field_simp] at hh
      exact hh.trans (by unfold d₁; nlinarith)
    have h2 : (N:ℝ)*(∫ y,V z y ∂μ)/d₂≤1 :=
      (div_le_one hd₂).mpr ((hVr z).trans (by unfold d₂; nlinarith [mul_nonneg (sq_nonneg C) hm.le]))
    unfold U
    rw [integral_div,integral_add (hI₁.div_const _) (hI₂.div_const _),integral_div,integral_div,pow_zero,mul_one]
    rw [show (N:ℝ)*(((∫ y,W z y ∂μ)/d₁+(∫ y,V z y ∂μ)/d₂)/2) =
        ((N:ℝ)*(∫ y,W z y ∂μ)/d₁+(N:ℝ)*(∫ y,V z y ∂μ)/d₂)/2 by ring]
    linarith
  obtain ⟨D,_,G,hGm,hGp,hrows⟩ := hO N hN h2 μ U hUm hUb hUr
  refine ⟨G,hGm,?_,?_⟩
  · simpa only [likelihoodScale] using hGp
  · intro Z hZ
    obtain ⟨hc,hrow⟩ := hrows Z hZ
    let L := logScale N^k
    have hlog : 1≤logScale N := mid_logScale_one_le N h2
    have hL : 1≤L := one_le_pow₀ hlog
    have hp : 0≤likelihoodScale N := Real.rpow_nonneg hn.le _
    have hR (i : Fin N) : ∑ j ∈ (D Z)ᶜ.erase i,U (Z i) (Z j)≤Co*L := by
      have he : (Finset.univ.filter (fun j=>j≠i ∧ j∉D Z))=(D Z)ᶜ.erase i := by ext j;simp
      rw [← he]
      exact hrow i
    have hw (i : Fin N) : ∑ j∈(D Z)ᶜ.erase i,W (Z i) (Z j)≤2*d₁*Co*L := by
      have h := mul_le_mul_of_nonneg_left (hR i) (show 0≤2*d₁ by positivity)
      rw [Finset.mul_sum] at h
      refine (Finset.sum_le_sum fun j _=>?_).trans (h.trans_eq (by ring))
      have hh : 0≤V (Z i) (Z j)/d₂ := div_nonneg (hVb _ _).1 hd₂.le
      unfold U
      have he : 2*d₁*((W (Z i) (Z j)/d₁+V (Z i) (Z j)/d₂)/2)=
          W (Z i) (Z j)+d₁*(V (Z i) (Z j)/d₂) := by field_simp
      rw [he]
      exact le_add_of_nonneg_right (by positivity)
    have hv (i : Fin N) : ∑ j∈(D Z)ᶜ.erase i,V (Z i) (Z j)≤2*d₂*Co*L := by
      have h := mul_le_mul_of_nonneg_left (hR i) (show 0≤2*d₂ by positivity)
      rw [Finset.mul_sum] at h
      refine (Finset.sum_le_sum fun j _=>?_).trans (h.trans_eq (by ring))
      have hh : 0≤W (Z i) (Z j)/d₁ := div_nonneg (hWb _ _).1 hd₁.le
      unfold U
      have he : 2*d₂*((W (Z i) (Z j)/d₁+V (Z i) (Z j)/d₂)/2)=
          V (Z i) (Z j)+d₂*(W (Z i) (Z j)/d₁) := by field_simp; ring
      rw [he]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨D Z,?_,?_,?_⟩
    · have hh : ((D Z).card:ℝ)≤Co*L*likelihoodScale N := by simpa [likelihoodScale,logScale,L,mul_comm,mul_left_comm,mul_assoc] using hc
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith) (by positivity)) hp)
    · intro i
      refine (hw i).trans ?_
      have hBc : 2*C*Co≤B := by unfold B; nlinarith [show 0≤C^2*(2*Co+1) by positivity]
      unfold d₁
      exact (show 2*(C*(1+m))*Co*L=(2*C*Co)*L*(1+m) by ring).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBc (by positivity)) (by positivity))
    · intro i hi
      rw [← Finset.sum_erase_add _ _ hi]
      have hdiag := (hVb (Z i) (Z i)).2
      refine (add_le_add (hv i) hdiag).trans ?_
      have hh : C^2*m≤C^2*L*(m+m^2) := by
        have h := mul_le_mul hL (show m≤m+m^2 by nlinarith) hm.le (by positivity : 0≤L)
        simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg C)
      have hBc : C^2*(2*Co+1)≤B := by unfold B; nlinarith
      calc
        _ ≤ 2*d₂*Co*L+C^2*L*(m+m^2) := add_le_add_right hh _
        _ = C^2*(2*Co+1)*L*(m+m^2) := by unfold d₂; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBc (by positivity)) (by positivity)

end ChaosF.Proofs
