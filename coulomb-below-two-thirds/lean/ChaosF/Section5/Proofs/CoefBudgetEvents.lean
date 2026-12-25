module
public import ChaosF.Section5.Proofs.CoefRowEvent
public import ChaosF.Section5.Proofs.FutureBinConfidence
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

/-- The two independent pair-budget tests are performed before
selecting any retained labels. Their constants are uniform over
all bounded kernels with the prescribed conditional mean. -/
theorem coef_budget_events (a : ℝ) (ha : 0<a) {N : ℕ} (hN : 2≤N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (V : Phase→Phase→ℝ)
    (M m s : ℝ) (hM : 0≤M) (hm : 0≤m) (hs : 0<s)
    (hVm : Measurable (Function.uncurry V)) (hVb : ∀ x y,0≤V x y ∧ V x y≤M)
    (hmean : ∀ x,∫ y,V x y ∂μ≤m) :
    ∃ n : ℕ,(n:ℝ)≤(a+4)*likelihoodScale N ∧
      ∃ G : Set (Config N),SampleGood (a+1) 1 (Measure.pi fun _ : Fin N=>μ) G ∧
      ∀ w∈G,
        FutureTupleBudget coefPairSupport (fun p=>coefPairValue V p w) ((N:ℝ)^2*m) n 2 ∧
        FutureTupleBudget coefPairSupport (fun p=>coefPairValue (fun x y=>if s<V x y then 1 else 0) p w) ((N:ℝ)^2*(m/s)) n 2 := by
  obtain ⟨n,hn,hn',hnp⟩ := future_bin_confidence a ha N hN
  obtain ⟨hFm,hFm'⟩ := coef_threshold_mean μ V M m s hM hs hVm hVb hmean
  let F := fun x y=>if s<V x y then (1:ℝ) else 0
  have hFb (x y : Phase) : 0≤F x y ∧ F x y≤1 := by unfold F; split <;> norm_num
  obtain ⟨G,hGm,hGp,hG⟩ := coef_pair_budget μ V M m hM hm hVm hVb hmean N n hn
  obtain ⟨H,hHm,hHp,hH⟩ := coef_pair_budget μ F 1 (m/s) zero_le_one (div_nonneg hm hs.le) hFm hFb hFm' N n hn
  refine ⟨n,hn',G∩H,⟨hGm.inter hHm,?_⟩,fun w hw=>⟨hG w hw.1,hH w hw.2⟩⟩
  rw [compl_inter,one_mul]
  refine (measure_union_le _ _).trans ((add_le_add hGp hHp).trans (le_trans ?_ hnp))
  rw [←two_mul]
  gcongr <;> norm_num

end ChaosF.Proofs
