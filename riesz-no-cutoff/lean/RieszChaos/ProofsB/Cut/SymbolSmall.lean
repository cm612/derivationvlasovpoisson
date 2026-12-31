module

public import RieszChaos.ProofsB.Cut.CoulMixtureAssembly

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

structure cut_symbol_small_data (D : CutTrial) (P : (N : ℕ) → ConfigObservable N) : Prop where
  regular : ∀ᶠ N : ℕ in atTop,
    Measurable (Function.uncurry (P N)) ∧ TransportDifferentiable D.T (D.S N) (P N) ∧
    ∀ s ∈ Icc 0 D.T, (∀ Z, |P N s Z| ≤ 2) ∧
      MicroIntegrable D.T (D.F N) (D.S N) (P N) (cut_small D N) s
  error : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Icc 0 D.T, microCoulombError D.T (D.F N) (D.S N) (P N)
      (cut_small D N) s ≤ C * (N:ℝ)^ε

set_option maxHeartbeats 650000 in
theorem cut_symbol_small_witness (D : CutTrial)
    (hr : D.row = scalesRowCoulomb) (h8a : cut_E8a) (h8b : cut_E8b) :
    ∃ P, cut_symbol_small_data D P := by
  obtain ⟨δ,hδ,hA⟩ := h8a D
  have hB := h8b D
  obtain ⟨n,hA,hB⟩ := (hA.and hB).exists
  let P := cut_clipped D n
  have hdata (ε : ℝ) (hε : 0 < ε) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      Measurable (Function.uncurry (P N)) ∧ TransportDifferentiable D.T (D.S N) (P N) ∧
      ∀ s ∈ Icc 0 D.T, (∀ Z, |P N s Z| ≤ 2) ∧
        MicroIntegrable D.T (D.F N) (D.S N) (P N) (cut_small D N) s ∧
        microCoulombError D.T (D.F N) (D.S N) (P N) (cut_small D N) s ≤
          (2*A+B) * (N:ℝ)^ε := by
    obtain ⟨A,hA₀,HA⟩ := hA ε hε
    obtain ⟨B,hB₀,HB⟩ := hB ε hε
    refine ⟨A,B,hA₀,hB₀,?_⟩
    filter_upwards [HA,HB,eventually_ge_atTop (1:ℕ)] with N HA HB hN
    let H := (N:ℝ)^coulombOmega
    let I := (N:ℝ)^(-coulombOmega)
    let u := (N:ℝ)^ε
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hp := zero_lt_one.trans_le hn
    have hH : 0 ≤ H := Real.rpow_nonneg hp.le _
    have hI : 0 ≤ I := Real.rpow_nonneg hp.le _
    have hu : 0 ≤ u := Real.rpow_nonneg hp.le _
    have hHI : H*I = 1 := by
      dsimp [H,I]
      rw [← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero]
    have hHH : H * signH D.row N * H = 1 := by
      unfold H signH lengthScale
      rw [hr, ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num [coulombOmega,scalesRowCoulomb]
    have hBudget : S11.transcostHscale D.row N = H := by
      rw [← cut_discard_budget_eq D.row D.hrow hN, hr]
      rfl
    have hdec : (N:ℝ)^(-(8:ℝ)/1000) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
    have hdec₀ : 0 ≤ (N:ℝ)^(-(8:ℝ)/1000) := Real.rpow_nonneg hp.le _
    have hNv : cut_threshold N ≤ 1 := by
      unfold cut_threshold
      apply Real.rpow_le_one_of_one_le_of_nonpos hn
      norm_num
    have hAz (s : ℝ) (hs : s ∈ Icc 0 D.T) := HA s hs
    have Hsent := hAz 0 ⟨le_rfl,D.hT.le⟩
    refine ⟨Hsent.1,Hsent.2.1,fun s hs => ?_⟩
    obtain ⟨_,_,hSup,hMI,hL,hRes⟩ := HA s hs
    obtain ⟨hDif,hDifL⟩ := HB s hs
    have hd0 : (D.row.d : ℝ) = 0 := by rw [hr,scalesRowCoulomb_d_eq_zero,Rat.cast_zero]
    rw [ite_eq_left hd0,hBudget] at hL hRes
    rw [hBudget] at hDifL
    let X := fun Z : Config N => particleTransportDerivative D.T (D.S N) (P N) s Z +
      pairKernelAverage (cut_Q D N s) Z
    let Y := fun Z : Config N => pairKernelAverage (cut_small D N s) Z -
      pairKernelAverage (cut_Q D N s) Z
    let Z₀ := fun Z : Config N => particleTransportDerivative D.T (D.S N) (P N) s Z +
      pairKernelAverage (cut_small D N s) Z
    have hXY (Z : Config N) : Z₀ Z = X Z + Y Z := by dsimp [Z₀,X,Y]; ring
    have hXYeq : Z₀ = fun Z => X Z + Y Z := funext hXY
    have hXI : Integrable X (productLaw (D.F N) s N) := hMI.2
    have hYI : Integrable Y (productLaw (D.F N) s N) := hDif
    refine ⟨fun Z => (hSup Z).trans (by linarith), ⟨hMI.1, ?_⟩, ?_⟩
    · change Integrable Z₀ (productLaw (D.F N) s N)
      rw [hXYeq]
      exact hXI.add hYI
    · have hZL : configL1Norm (D.F N) s Z₀ ≤ configL1Norm (D.F N) s X + configL1Norm (D.F N) s Y := by
        rw [hXYeq]
        exact cut_coul_first_add hXI hYI
      have hX : configL1Norm (D.F N) s X ≤ A*u*H := hRes
      have hY : configL1Norm (D.F N) s Y ≤ B*u*H := by
        refine hDifL.trans ?_
        change B*u*(H*((N:ℝ)^(-(8:ℝ)/1000))) ≤ B*u*H
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hH hdec) (mul_nonneg hB₀ hu)
      have hS : configL1Norm (D.F N) s (P N s) ≤ signH D.row N*(A*u*H) := hL
      change H * configL1Norm (D.F N) s (P N s) + I * configL1Norm (D.F N) s Z₀ ≤ _
      calc
        _ ≤ H*(signH D.row N*(A*u*H)) + I*(A*u*H+B*u*H) :=
          add_le_add (mul_le_mul_of_nonneg_left hS hH)
            (mul_le_mul_of_nonneg_left (hZL.trans (add_le_add hX hY)) hI)
        _ = (H*signH D.row N*H)*(A*u) + (H*I)*((A+B)*u) := by ring
        _ = _ := by rw [hHH,hHI]; ring
  refine ⟨P,?_⟩
  constructor
  · obtain ⟨A,B,_,_,H⟩ := hdata 1 zero_lt_one
    filter_upwards [H] with N H
    exact ⟨H.1,H.2.1,fun s hs => ⟨(H.2.2 s hs).1,(H.2.2 s hs).2.1⟩⟩
  · intro ε hε
    obtain ⟨A,B,hA,hB,H⟩ := hdata ε hε
    exact ⟨2*A+B,by positivity,H.mono (fun N H s hs => (H.2.2 s hs).2.2)⟩

end RieszChaos.ProofsB
