module
public import ChaosF.Section5.Proofs.MidLinearJointFibre
public import RepulsiveChaos.Restart.Pure.Lists

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical Set MeasureTheory
open scoped ENNReal

/-- Uniformity over all prescribed lists (with a bounded omission
budget), and a negligible fraction of bad colours. -/
theorem mid_linear_uniform {N : ℕ} (hN : 2≤N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (W : Phase→Phase→ℝ) (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (U ell Cw Cg m J Γ B D₂ L M t v lam a b ξ : ℝ)
    (hU : 0≤U) (hell : 0<ell) (hCw : 0≤Cw) (hCg : 4≤Cg) (hm : 0≤m)
    (hJ : 0≤J) (hΓ : 0≤Γ) (hB : 0≤B)
    (hW : Measurable (Function.uncurry W)) (hG : Measurable (Function.uncurry G))
    (hC : Measurable (Function.uncurry C))
    (hWb : ∀ x y,0≤W x y ∧ W x y≤Cw) (hWs : ∀ x y,W x y=W y x)
    (hWr : ∀ x,∫ y,W x y ∂μ≤Cw*m/N)
    (hGb : ∀ x y,‖G x y‖≤Cg*(U/ell)*W x y) (hGc : ∀ x,∫ y,G x y ∂μ=0)
    (hM : 16*U*Cw*m/ell^2*D₂≤M)
    (hv : 0<v) (hcap : Cg*(U/ell)*J*B≤v) (hlam : 0≤lam) (hlamv : lam*v≤1)
    (hb : 0≤b) (hExp : 2*lam^2*(Γ*D₂)-lam*L≤-((N:ℝ)^(100315*eta+ξ)))
    (hExp' : -t/v≤-((N:ℝ)^(100315*eta+ξ)))
    (hAbs : ((N:ℝ)+1)^⌊b⌋₊*(N:ℝ)^100*(3*Real.exp (-((N:ℝ)^(100315*eta+ξ))))≤
      Real.exp (-a*likelihoodScale N)) :
    ∃ H : Set (Config N),SampleGood a 1 (Measure.pi (fun _ : Fin N=>μ)) H ∧
      ∀ w∈H,∀ S : Finset (Fin N),(Sᶜ.card:ℝ)≤b→
        ((univ.filter (fun c : Fin N→Bool=>w∈MidLinearBad μ W G C U ell S c J Γ B D₂ L M t)).card:ℝ)≤(N:ℝ)^(-100:ℤ)*2^N := by
  let lists := univ.filter (fun S : Finset (Fin N)=>(Sᶜ.card:ℝ)≤b)
  have hc : lists.card≤(N+1)^⌊b⌋₊ := by
    have he : lists=univ.filter (fun S : Finset (Fin N)=>((N-S.card:ℕ):ℝ)≤b) := by
      ext S; simp [lists,card_compl,Fintype.card_fin]
    rw [he]
    exact RepulsiveChaos.VariationAssembly.lists_card_le N b hb
  have hc' : (lists.card:ℝ)≤((N:ℝ)+1)^⌊b⌋₊ := by exact_mod_cast hc
  let δ := 3*Real.exp (-((N:ℝ)^(100315*eta+ξ)))
  let Bad := fun (c : Fin N→Bool) (S : Finset (Fin N))=>MidLinearBad μ W G C U ell S c J Γ B D₂ L M t
  have hBm (c : Fin N→Bool) (S : Finset (Fin N)) : MeasurableSet (Bad c S) :=
    mid_linear_bad_meas μ W G C U ell hW hG hC S c J Γ B D₂ L M t
  have hprob (c : Fin N→Bool) (S : Finset (Fin N)) : (Measure.pi (fun _ : Fin N=>μ)) (Bad c S)≤ENNReal.ofReal δ := by
    have hh := mid_linear_joint_fibre (by omega : 0<N) μ W G C U ell Cw Cg m J Γ B D₂ L M t v lam
      hU hell hCw hCg hm hJ hΓ hB hW hG hC hWb hWs hWr hGb hGc hM hv hcap hlam hlamv S c
    refine hh.trans ?_
    unfold δ
    rw [ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    have hh₁ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)
    have hh₂ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp')
    exact (add_le_add (mul_le_mul_of_nonneg_left hh₁ (by positivity)) hh₂).trans_eq (by ring)
  obtain ⟨H,hHm,hHp,hH⟩ := RepulsiveChaos.colour_lists_union (by omega : 1≤N) (Measure.pi (fun _ : Fin N=>μ))
    Bad hBm lists δ (by positivity) (fun c S _=>hprob c S)
  refine ⟨H,⟨hHm,?_⟩,?_⟩
  · rw [one_mul]
    exact hHp.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) (by positivity : 0≤δ)).trans hAbs))
  · intro w hw S hS
    exact (hH w hw S (mem_filter.mpr ⟨mem_univ _,hS⟩)).le

end ChaosF.Proofs
