module
public import RepulsiveChaos.Step.Rest.SpeedTailProduct
public import RepulsiveChaos.Step.Rest.StepTransfer

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- GT2 strengthened to the weighted tail sum required later by GT8. -/
theorem endpoint_speed_tail_weighted (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C₃ C c : ℝ, 1 ≤ C₃ ∧ 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          speedTail (C₃*logScale N) (particleFlow δ σ ab.1 Z) +
          speedTail (C₃*logScale N) (particleFlow δ σ ab.2 Z) ≤ C*likelihoodScale δ N := by
  by_cases hCd : 0<Cdata
  swap
  · exact ⟨1,1,1,le_rfl,by norm_num,by norm_num,0,fun f hf => (hCd hf.C_pos).elim⟩
  by_cases hcd : 0<cdata
  swap
  · exact ⟨1,1,1,le_rfl,by norm_num,by norm_num,0,fun f hf => (hcd hf.c_pos).elim⟩
  let conf := B+4
  have hconf : 0<conf := by dsimp [conf]; positivity
  have hσ1 : σ<1 := by linarith
  obtain ⟨C₃,Ct,hC₃,hCt,hTail⟩ := speed_tail_product δ T pad Cdata cdata conf hδ hδ' hCd hcd hconf
  obtain ⟨Cg,c,hCg,hc,N₀,htr⟩ := transferred_tests δ σ T pad Cdata cdata B conf (meshPower+1)
    hδ hδ' hσ hσ1 hB (by dsimp [conf]; linarith)
  let C := max Cg (2*Ct)
  refine ⟨C₃,C,c,hC₃,hCg.trans_le (le_max_left _ _),hc,N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  obtain ⟨ht,hcards,hends⟩ := stepEndpoints_facts hN2 tuning T meshPower steps hcard hdata
  let p := likelihoodScale δ N
  let R := C₃*logScale N
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  let Bad : Set (Config N) := {Z | Ct*p<speedTail R Z}
  let A : Set (ℝ × Config N) := univ ×ˢ Bad
  have hA : MeasurableSet A := MeasurableSet.univ.prod
    (measurableSet_lt measurable_const (speedTail_measurable R))
  have hprob (t : ℝ) (ht : t∈Icc 0 T) :
      productLaw f t N {Z | (t,Z)∈A}≤ENNReal.ofReal (Real.exp (-conf*p)) := by
    have he : {Z : Config N | (t,Z)∈A}=Bad := by ext Z; simp [A,Bad]
    rw [he]
    exact hTail f hf N hN2 t ht
  obtain ⟨G,hG,hTest⟩ := htr f hf N hN hN2 (stepEndpoints steps) ht hcards A hA hprob
  have hG' := sampleGood_inter_goodInitial (show 1≤N by omega) hσ hσ1 hf hG
  refine ⟨G∩goodInitial δ σ,⟨hG'.1,hG'.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩,inter_subset_right,?_⟩
  intro Z hZ ab hab hs
  have htime := hdata ab hab
  have h₁ := (hTest Z hZ.1).1 ab.1 (hends ab hab).1 (htime.2.1.1.trans hs)
  have h₂ := (hTest Z hZ.1).1 ab.2 (hends ab hab).2 hs
  have ha : speedTail R (particleFlow δ σ ab.1 Z)≤Ct*p := by
    by_contra! hh; exact h₁ ⟨mem_univ _,hh⟩
  have hb : speedTail R (particleFlow δ σ ab.2 Z)≤Ct*p := by
    by_contra! hh; exact h₂ ⟨mem_univ _,hh⟩
  exact (add_le_add ha hb).trans (by
    have hh := mul_le_mul_of_nonneg_right (le_max_right Cg (2*Ct)) hp
    linarith)

/-- Count is bounded by the sum of speeds whenever the threshold is at least one. -/
theorem speedTail_count {N : ℕ} (R : ℝ) (hR : 1≤R) (X Y : Config N) :
    ((Finset.univ.filter (fun i : Fin N => R<‖(X i).2‖ ∨ R<‖(Y i).2‖)).card:ℝ)≤
      speedTail R X+speedTail R Y := by
  calc
    _ = ∑ i : Fin N, if R<‖(X i).2‖ ∨ R<‖(Y i).2‖ then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ i : Fin N, ((if R<‖(X i).2‖ then ‖(X i).2‖ else 0)+
        (if R<‖(Y i).2‖ then ‖(Y i).2‖ else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hx : R<‖(X i).2‖ <;> by_cases hy : R<‖(Y i).2‖ <;>
        simp [hx,hy] <;> linarith [norm_nonneg (X i).2,norm_nonneg (Y i).2]
    _ = _ := by rw [Finset.sum_add_distrib];rfl

/-- Exact GT2 count statement. -/
theorem endpoint_speed_tail (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C₃ C c : ℝ, 0 < C₃ ∧ 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          ((Finset.univ.filter (fun i : Fin N => C₃*logScale N < ‖(particleFlow δ σ ab.1 Z i).2‖ ∨
              C₃*logScale N < ‖(particleFlow δ σ ab.2 Z i).2‖)).card:ℝ) ≤ C*likelihoodScale δ N := by
  obtain ⟨C₃,C,c,h₃,hC,hc,N₀,h⟩ := endpoint_speed_tail_weighted δ σ T pad Cdata cdata tuning hδ hδ' hσ hσ' B hB meshPower
  refine ⟨C₃,C,c,zero_lt_one.trans_le h₃,hC,hc,N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  obtain ⟨G,hG,hsub,hTest⟩ := h f hf φ hφ N hN hN2 steps hcard hdata
  refine ⟨G,hG,hsub,?_⟩
  intro Z hZ ab hab hs
  have hL : 1≤logScale N := by
    unfold logScale
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have he := Real.exp_one_lt_d9
    have hN' : (2:ℝ)≤N := by exact_mod_cast hN2
    linarith
  exact (speedTail_count (C₃*logScale N) (one_le_mul_of_one_le_of_one_le h₃ hL)
    (particleFlow δ σ ab.1 Z) (particleFlow δ σ ab.2 Z)).trans (hTest Z hZ ab hab hs)

end RepulsiveChaos.StepRest
