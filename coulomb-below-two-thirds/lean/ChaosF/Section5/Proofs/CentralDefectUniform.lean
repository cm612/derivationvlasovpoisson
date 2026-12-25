module
public import ChaosF.Section5.Proofs.CentralDefectLists
public import ChaosF.Section5.Proofs.CentralDefectUnionScale
public import ChaosF.Section5.MidDefs

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical
open scoped ENNReal

theorem central_defect_uniform_one {N : ℕ} (hN : 2≤N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ) (U C J G Dmax D₂ lam L M a b ξ : ℝ)
    (hC : 0≤C) (hU : 0≤U) (hG : 0≤G) (hlam : 0≤lam) (hL : 0≤L) (hM : 0≤M) (hb : 0≤b)
    (hd : ∀ x y,0≤d x y) (hdm : Measurable (Function.uncurry d))
    (hWm : Measurable (Function.uncurry W)) (hW : ∀ x y,0≤W x y ∧ W x y≤C)
    (hWs : ∀ x y,W x y=W y x) (hVm : Measurable (Function.uncurry (visitGram μ N W)))
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (hKc : ∀ x z,∫ y,K x y z ∂μ=0) (hcrude : ∀ x y z,|K x y z|≤M)
    (hcap : lam*(U*Dmax*J)≤1)
    (hExp : 2*lam^2*(U^2*G*D₂)-lam*L≤-((N:ℝ)^(100315*eta+ξ)))
    (hAbs : ((N:ℝ)+1)^⌊b⌋₊*(N:ℝ)^100*(2*Real.exp (-1*(N:ℝ)^(100315*eta+ξ)))≤
      Real.exp (-a*likelihoodScale N)) :
    ∃ H : Set (Config N),SampleGood a 1 (Measure.pi (fun _ : Fin N=>μ)) H ∧
      ∀ w∈H,∀ S : Finset (Fin N),(Sᶜ.card:ℝ)≤b→CentralDefectGeometry μ W d S J G Dmax D₂ w→
        |centralDistinctTotal K S w|≤8*(L+(N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M)) := by
  let lists := univ.filter (fun S : Finset (Fin N)=>(Sᶜ.card:ℝ)≤b)
  have hc : lists.card≤(N+1)^⌊b⌋₊ := by
    have he : lists=univ.filter (fun S : Finset (Fin N)=>((N-S.card:ℕ):ℝ)≤b) := by
      ext S; simp [lists,card_compl,Fintype.card_fin]
    rw [he]
    exact RepulsiveChaos.VariationAssembly.lists_card_le N b hb
  have hc' : (lists.card:ℝ)≤((N:ℝ)+1)^⌊b⌋₊ := by exact_mod_cast hc
  obtain ⟨H,hHm,hHp,hH⟩ := central_defect_lists hN μ K d W U C J G Dmax D₂ lam L M hC hU hG hlam hL hM
    hd hdm hWm hW hWs hVm hKm hK hKc hcrude hcap lists
  refine ⟨H,⟨hHm,?_⟩,?_⟩
  · rw [one_mul]
    apply hHp.trans
    apply ENNReal.ofReal_le_ofReal
    have htail := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num : 0≤(2:ℝ))
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hc' (by positivity : 0≤(N:ℝ)^100)) htail
      (by positivity) (by positivity)
    rw [neg_one_mul] at hAbs
    exact hh.trans hAbs
  · intro w hw S hS hgeom
    exact hH w hw S (mem_filter.mpr ⟨mem_univ _,hS⟩) hgeom

end ChaosF.Proofs
