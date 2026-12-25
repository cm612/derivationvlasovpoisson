module
public import ChaosF.Section5.Proofs.LightNearConfidence
public import ChaosF.Section5.Proofs.LightNearBounds
public import ChaosF.Section5.Proofs.LightScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

/-- Product-law near cover with probability at the likelihood
scale. The exceptional hull is measurable without imposing
any measurability obligation on the choice of cover centres. -/
theorem light_near_cover (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 2 ≤ N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (U : Phase→Phase→Pos)
    (hUm : Measurable (Function.uncurry U))
    (ℓ ρs m : ℝ) (hℓ : 0 ≤ ℓ) (hρs : 2*ℓ < ρs)
    (hclip : ∀ x y,‖U x y‖ ≤ 2*tStar N)
    (hfast : ∀ x y,logScale N^2 < ‖y.2‖→U x y=0)
    (hloc : ∀ x y,‖x.2‖ ≤ logScale N^2→U x y≠0→‖x.1-y.1‖ ≤ ℓ)
    (hvar : ∀ x,‖x.2‖ ≤ logScale N^2→(N:ℝ)*∫ y,‖U x y‖^2 ∂μ ≤ (tStar N)^2)
    (hmean : ∀ x,‖x.2‖ ≤ logScale N^2→‖∫ y,U x y ∂μ‖ ≤ m)
    (hm : 0 ≤ m) (hm' : 2*likelihoodScale N*m ≤ tStar N) :
    ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>μ) G ∧ ∀ w∈G,
      ∃ B : Finset (Fin N),(B.card:ℝ) ≤ 2*likelihoodScale N ∧
        ∀ i,‖(w i).2‖ ≤ logScale N^2 →
          (∀ j∈B,ρs < ‖(w i).1-(w j).1‖) →
          ‖∑ j∈univ.erase i,(U (w i) (w j)-∫ y,U (w i) y ∂μ)‖ ≤ (12*(a+10)+1)*logScale N*tStar N := by
  obtain ⟨n,hn,hn',lam,hlam,he,prob⟩ := light_near_confidence a ha N hN
  have ht := (coef_large_scales N hN).1
  have hthr := light_near_threshold a (logScale N) (tStar N) lam ((tStar N)^2) ha
    (mid_logScale_one_le N hN) ht hlam he (sq_nonneg _) le_rfl
  let thr := (12*(a+10)+1)*logScale N*tStar N
  let Bad := fun w : Config N=>univ.filter (fun i=>‖(w i).2‖ ≤ logScale N^2 ∧
    thr < ‖∑ j∈univ.erase i,(U (w i) (w j)-∫ y,U (w i) y ∂μ)‖)
  let F := {w : Config N | ¬∃ B⊆Bad w,B.card < n ∧ ∀ i∈Bad w,∃ j∈B,‖(w i).1-(w j).1‖ ≤ ρs}
  let P := Measure.pi fun _ : Fin N=>μ
  have hF : P F ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
    refine (near_cover_probability_proof hn μ U hUm ht hclip hfast hloc hρs hℓ hvar (sq_nonneg _) hmean
      ((mul_le_mul_of_nonneg_right hn' hm).trans hm') (zero_lt_one.trans_le hlam) hthr).trans ?_
    exact ENNReal.ofReal_le_ofReal prob
  let G := (toMeasurable P F)ᶜ
  refine ⟨G,⟨(measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · unfold G
    rw [compl_compl,measure_toMeasurable,one_mul]
    exact hF
  · intro w hw
    have h := fun hf : w∈F=>hw (subset_toMeasurable P F hf)
    obtain ⟨B,hBsub,hBcard,hBcover⟩ := not_not.mp h
    refine ⟨B,(show (B.card:ℝ) ≤ n by exact_mod_cast hBcard.le).trans hn',?_⟩
    intro i hi hfar
    by_contra! hbig
    have hiBad : i∈Bad w := mem_filter.mpr ⟨mem_univ _,hi,hbig⟩
    obtain ⟨j,hj,hclose⟩ := hBcover i hiBad
    exact not_lt_of_ge hclose (hfar j hj)

end ChaosF.Proofs
