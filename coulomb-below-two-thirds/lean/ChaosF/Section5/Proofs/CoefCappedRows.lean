module
public import ChaosF.Section5.Proofs.CoefWeightedRows
public import ChaosF.Section5.Proofs.CoefRowSquare
public import ChaosF.Section5.Proofs.CoefBudgetEvents

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- General capped-row event: removal is adaptive, while the
probability tests see all independent product marks. -/
theorem coef_capped_rows (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ,0 < C ∧ ∃ k N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (U : Phase→Phase→ℝ) (s m₁ m₂ : ℝ),
        0 < s → 0 ≤ m₁ → 0 ≤ m₂ → Measurable (Function.uncurry U) →
        (∀ x y,0 ≤ U x y ∧ U x y≤s) →
        (∀ x y,U x y=U y x) →
        (∀ x,∫ y,U x y ∂μ≤m₁) →
        (∀ x,∫ y,U x y^2 ∂μ≤m₂) →
        (N:ℝ)*m₁≤s →
        ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>μ) G ∧
          ∀ w∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤2*C*logScale N^k*likelihoodScale N ∧
            (∀ i∉D,∑ j∈univ.erase i,U (w i) (w j)≤2*C*logScale N^k*s) ∧
            ∑ i∈Dᶜ,(∑ j∈univ.erase i,U (w i) (w j))^2≤
              2*Real.exp 1*((N:ℝ)^2*m₂+(N:ℝ)^3*m₁^2)+
                2*(a+4)*likelihoodScale N*3*(3*(2*C*logScale N^k*s)^2) := by
  obtain ⟨C,hC,k,N₀,hR⟩ := coef_row_event a ha
  refine ⟨C,hC,k,N₀,?_⟩
  intro N hN h2 μ hμ U s m₁ m₂ hs hm₁ hm₂ hUm hUb hSym hm₁' hm₂' hms
  let W := fun x y=>U x y/s
  have hWm : Measurable (Function.uncurry W) := hUm.div_const _
  have hWb (x y : Phase) : 0≤W x y ∧ W x y≤1 :=
    ⟨div_nonneg (hUb x y).1 hs.le,(div_le_one hs).2 (hUb x y).2⟩
  have hWmean (x : Phase) : (N:ℝ)*(∫ y,W x y ∂μ)≤1 := by
    unfold W
    rw [integral_div,←mul_div_assoc]
    exact (div_le_one hs).2 ((mul_le_mul_of_nonneg_left (hm₁' x) (by positivity)).trans hms)
  obtain ⟨Gr,hGr,hGr'⟩ := hR N hN h2 μ W hWm hWb hWmean
  obtain ⟨n,hn,hn',hprob⟩ := future_bin_confidence a ha N h2
  obtain ⟨Gt,hGtm,hGtp,hGt⟩ := coef_triple_budget μ U s m₁ m₂ hs.le hm₁ hm₂ hUm hUb hm₁' hm₂' N n hn
  have hGt' : SampleGood (a+1) 1 (Measure.pi fun _ : Fin N=>μ) Gt := by
    refine ⟨hGtm,?_⟩
    rw [one_mul]
    exact hGtp.trans ((show ENNReal.ofReal (Real.exp (-(n:ℝ)))≤4*ENNReal.ofReal (Real.exp (-(n:ℝ))) by
      calc
        _ = 1*ENNReal.ofReal (Real.exp (-(n:ℝ))) := by simp
        _ ≤ _ := by gcongr; norm_num).trans hprob)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hGr'prob : SampleGood (a+1) 1 (Measure.pi fun _ : Fin N=>μ) Gr := by
    refine ⟨hGr.1,hGr.2.trans ?_⟩
    simp only [one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  refine ⟨Gr∩Gt,⟨hGr.1.inter hGtm,?_⟩,?_⟩
  · rw [Set.compl_inter,one_mul]
    have h := add_le_add hGr'prob.2 hGt'.2
    simp only [one_mul] at h
    exact (measure_union_le _ _).trans (h.trans (confidence_two le_rfl hp))
  intro w hw
  obtain ⟨D₀,hD₀,hr⟩ := hGr' w hw.1
  let B := fun i j : Fin N=>if i=j then 0 else U (w i) (w j)
  have hB (i j : Fin N) : 0≤B i j := by unfold B; split; exact le_rfl; exact (hUb (w i) (w j)).1
  have hBs (i j : Fin N) : B i j=B j i := by by_cases h : i=j <;> simp [B,h,eq_comm,hSym]
  have hBd (i : Fin N) : B i i=0 := by simp [B]
  let K := C*logScale N^k*s
  have hK : 0<K := by positivity [zero_lt_one.trans_le (mid_logScale_one_le N h2)]
  have hrB (i : Fin N) : ∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),B i j≤K := by
    have he : (∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),B i j)=s*(∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),W (w i) (w j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hij := (mem_filter.mp hj).2.1
      simp [B,W,hij.symm]
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hr i) hs.le).trans_eq (by unfold K; ring)
  obtain ⟨D,_,hDc,hout,hin⟩ := coef_weighted_rows B hB hBs hBd D₀ K hK (coef_weighted_row_compl D₀ B hBd K hrB)
  have hrows (i : Fin N) : (∑ j,B i j)=∑ j∈univ.erase i,U (w i) (w j) := by
    rw [←sum_erase_add univ (B i) (mem_univ i),hBd,add_zero]
    exact sum_congr rfl (fun j hj=>by simp [B,(mem_erase.mp hj).1.symm])
  have hDc' : (D.card:ℝ)≤2*C*logScale N^k*likelihoodScale N := by
    have he := mul_le_mul_of_nonneg_left hD₀ (show 0≤(2:ℝ) by norm_num)
    nlinarith only [hDc,he]
  refine ⟨D,hDc',fun i hi=>by rw [←hrows]; exact (hout i hi).trans_eq (by unfold K; ring),?_⟩
  let A := univ.filter (fun p : Fin N×Fin N×Fin N=>p.1∉D)
  let V := fun p : Fin N×Fin N×Fin N=>B p.1 p.2.1*B p.1 p.2.2
  have hV (p : Fin N×Fin N×Fin N) : V p=coefTripleValue U p w := by
    by_cases h : p.1=p.2.1 ∨ p.1=p.2.2
    · rcases h with he|he <;> simp [V,B,coefTripleValue,he]
    · push_neg at h
      simp [V,B,coefTripleValue,h.1,h.2]
  obtain ⟨he,hinc⟩ := coef_triple_incidence B hB D (2*K) (by positivity) hout
    (fun j=>(hin j).trans (by linarith))
  have hsum := future_tuple_budget_subset coefTripleSupport (fun p=>coefTripleValue U p w) ((N:ℝ)^2*m₂+(N:ℝ)^3*m₁^2) n 3 (hGt w hw.2)
    A (3*(2*K)^2) (by positivity) (fun i=>by simpa only [←hV] using hinc i)
  simp_rw [←hV] at hsum
  rw [he] at hsum
  simp_rw [hrows] at hsum
  refine hsum.trans ?_
  have hnum := mul_le_mul_of_nonneg_right hn' (show 0≤2*3*(3*(2*K)^2) by positivity)
  unfold K at *
  norm_num at hsum ⊢
  nlinarith only [hnum]

end ChaosF.Proofs
