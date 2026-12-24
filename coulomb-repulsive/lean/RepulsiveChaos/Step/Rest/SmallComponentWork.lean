module
public import RepulsiveChaos.Step.Virial
public import RepulsiveChaos.Step.Rest.LargeComponentBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- GT6 exact fixed-component specialization of the projected virial theorem. -/
theorem small_component_work (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (Cext : ℝ) (hCext : 0 < Cext) (k₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ a b : ℝ, a ≤ b → b-a ≤ spacingD N →
      ∀ J : Finset (Fin N), (J.card:ℝ) ≤ k₀*logScale N → 1 ≤ J.card →
      physicalExterior δ σ (fun t => particleFlow δ σ t Z) (fun _ => J) a b ≤ Cext*(J.card:ℝ)*spacingD N →
      (∫ t in Icc a b, ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k),
        physicalPairForce δ σ (particleFlow δ σ t Z) j k *
          (scatterS δ N+pairSpeed (particleFlow δ σ t Z) j k)) ≤
        C*logScale N^3*((scatterS δ N)^2+scatterS δ N*spacingD N) := by
  have hσ1 : σ<1 := by linarith
  obtain ⟨Cv,hCv,hVir⟩ := projected_virial δ σ hδ hδ' hσ hσ1
  let kC := max 1 k₀
  let C := Cv*kC^3*(1+Cext)
  have hkC : 1≤kC := le_max_left _ _
  refine ⟨C,by dsimp [C]; positivity,2,?_⟩
  intro N hN Z hZ a b hab hlen J hcard hJ hExt
  let entry : Fin N → ℝ := fun i => if i∈J then a else b+1
  have hentry (t : ℝ) (ht : t∈Icc a b) : activeLabels entry t=J := by
    ext i
    unfold activeLabels entry
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i∈J
    · simp [hi,ht.1]
    · simp [hi,show ¬b+1≤t by linarith [ht.2]]
  have hAct : ∀ t∈Icc a b,(activeLabels entry t).card≤J.card := fun t ht => by rw [hentry t ht]
  have hV := hVir N (by omega) Z hZ a b hab J.card hJ entry hAct
  have hEqE : physicalExterior δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b =
      physicalExterior δ σ (fun t => particleFlow δ σ t Z) (fun _ => J) a b := by
    unfold physicalExterior
    apply setIntegral_congr_fun isClosed_Icc.measurableSet
    intro t ht; dsimp only; rw [hentry t ht]
  have hEqW : physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b =
      physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (fun _ => J) a b := by
    unfold physicalWeightedWork
    apply setIntegral_congr_fun isClosed_Icc.measurableSet
    intro t ht; dsimp only; rw [hentry t ht]
  rw [hEqW,hEqE] at hV
  let s := scatterS δ N
  let L := logScale N
  let D := spacingD N
  have hs : 0<s := by unfold s scatterS; exact Real.sqrt_pos.2 (div_pos (by unfold charge; exact inv_pos.mpr (by exact_mod_cast (show 0<N by omega))) (coreRadius_pos (by omega) δ))
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 1≤L := by
    unfold L logScale
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have hN' : (2:ℝ)≤N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hK : (J.card:ℝ)≤kC*L := hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hW := hV.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hExt (by positivity : 0≤(J.card:ℝ))) _) hCv.le)
  have hscale : (∫ t in Icc a b, ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k),
      physicalPairForce δ σ (particleFlow δ σ t Z) j k *
        (s+pairSpeed (particleFlow δ σ t Z) j k)) =
      s*physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (fun _ => J) a b := by
    unfold physicalWeightedWork
    rw [← integral_const_mul]
    apply setIntegral_congr_fun isClosed_Icc.measurableSet
    intro t ht
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    change _ = s*(_*(1+pairSpeed (particleFlow δ σ t Z) j k/s))
    field_simp
  change (∫ t in Icc a b, ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j<k),
      physicalPairForce δ σ (particleFlow δ σ t Z) j k *
        (s+pairSpeed (particleFlow δ σ t Z) j k))≤C*L^3*(s^2+s*D)
  rw [hscale]
  have hK3 : (J.card:ℝ)^3≤(kC*L)^3 := pow_le_pow_left₀ (by positivity) hK _
  have hK2 : (J.card:ℝ)^2≤(kC*L)^3 := by
    refine (pow_le_pow_left₀ (by positivity : 0≤(J.card:ℝ)) hK 2).trans ?_
    have hkl := one_le_mul_of_one_le_of_one_le hkC hL
    exact pow_le_pow_right₀ hkl (by norm_num)
  calc
    _ ≤ s*(Cv*((J.card:ℝ)^3*s+(J.card:ℝ)*(Cext*(J.card:ℝ)*D))) :=
      mul_le_mul_of_nonneg_left hW hs.le
    _ ≤ s*(Cv*((kC*L)^3*s+Cext*(kC*L)^3*D)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply mul_le_mul_of_nonneg_left _ hCv.le
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 hCext.le) hD.le
      nlinarith [mul_le_mul_of_nonneg_right hK3 hs.le]
    _ ≤ _ := by
      unfold C
      have hh := mul_nonneg (show 0≤Cv*kC^3*L^3*s by positivity) (show 0≤Cext*s+D by positivity)
      nlinarith

end RepulsiveChaos.StepRest
