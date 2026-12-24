module
public import RepulsiveChaos.Step.Rest.LargeComponentBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Deterministic large-component bound from the transferred shape tests.
The bad-time allowance is handled by bounded *increments* of speed. -/
theorem large_components_on_step {N : ℕ} (hN : 2≤N) (δ σ C c₀ M a b : ℝ)
    (hδ : 0<δ) (hσ : 0<σ) (hσ' : σ<1) (hC : 0<C) (hc₀ : 0<c₀)
    (hM : 1≤M) (hab : a≤b)
    (Z : Config N) (hZ : Z∈goodInitial δ σ)
    (tuning : StepTuning)
    (h₀ : tuning.c₀=c₀) (h₁ : tuning.c₁=1/(2000*(C+1))) (hSize : tuning.sizeC=2000*(C+1))
    (hlen : b-a≤stepLength tuning N)
    (ha : ShapeGood (stepSide tuning N) (1/1000) C M (particleFlow δ σ a Z))
    (hbad : volume {t∈Icc a b | ¬ShapeGood (stepSide tuning N) (1/1000) C M (particleFlow δ σ t Z)} ≤
       ENNReal.ofReal (Real.exp (-likelihoodScale δ N)))
    (hpoly : (N:ℝ)^3*Real.exp (-likelihoodScale δ N)≤1) :
    ((largeLabels tuning (fun t => particleFlow δ σ t Z) a b).card:ℝ) ≤ 2000*(C+1)*M := by
  let γ : ℝ → Config N := fun t => particleFlow δ σ t Z
  let d := stepSide tuning N
  let S := largeLabels tuning γ a b
  let J := fun t => ∑ i∈S, ‖(γ t i).2‖
  let L := logScale N
  have hd : 0<d := by unfold d stepSide; rw [h₀]; unfold spacingD; positivity
  have hγ := particleFlow_cont_all δ σ Z
  have hJ : Continuous J := continuous_finsetSum _ fun i _ =>
    (continuous_snd.comp ((continuous_apply i).comp hγ)).norm
  obtain ⟨m,cells,hconn,hdis,hS,hn,hsize⟩ :=
    enumerate_large_components tuning γ a b hab hd hγ.continuousOn
  let n : ℝ := ∑ l, ((cells l).card:ℝ)
  let k : ℝ := S.card
  let A := {t : ℝ | ¬ShapeGood d (1/1000) C M (γ t)}
  have hAm : MeasurableSet A := (hγ.measurable (shapeGood_measurable d (1/1000) C M)).compl
  have hshape (t : ℝ) (ht : t∈Icc a b) (hgood : ShapeGood d (1/1000) C M (γ t)) :
      k≤n/1000+C*(m*L+M) ∧ J t≤C*(n+m*L+M) := by
    have h := hgood m cells (hconn t ht) hdis
    dsimp only at h
    rw [hS t ht] at h
    unfold k J n L
    push_cast at h
    exact ⟨by linarith [h.1],h.2⟩
  have hka := (hshape a (left_mem_Icc.mpr hab) ha).1
  have hJa := (hshape a (left_mem_Icc.mpr hab) ha).2
  have hJall (t : ℝ) (ht : t∈Icc a b) : J t≤C*(n+m*L+M)+(N:ℝ)^3*(b-a) := by
    have hc : J t≤J a+(N:ℝ)^3*(b-a) := by
      calc
        J t ≤ ∑ i∈S, (‖(γ a i).2‖+(N:ℝ)^2*(b-a)) := by
          exact Finset.sum_le_sum fun i _ =>
            (speed_increment_cap (by omega) δ σ hδ hσ hσ' Z hZ a t ht.1 i).trans
              (by gcongr; exact ht.2)
        _ = J a+(S.card:ℝ)*((N:ℝ)^2*(b-a)) := by simp [J,Finset.sum_add_distrib,nsmul_eq_mul]
        _ ≤ _ := by
          have hc : (S.card:ℝ)≤N := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin N)
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right hc (show 0≤(N:ℝ)^2*(b-a) by positivity)]
    linarith
  have hvol : volume (Icc a b ∩ A) ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := hbad
  have hI := exceptional_integral_bound a b hab J hJ A hAm (C*(n+m*L+M)) ((N:ℝ)^3*(b-a)) (Real.exp (-likelihoodScale δ N))
    (by positivity) (Real.exp_pos _).le hvol
    (fun t ht ha => (hshape t ht (not_not.mp ha)).2) hJall
  have hnt : 0≤n := by unfold n; positivity
  have hkt : 0≤k := by unfold k; positivity
  have hL : 0≤L := by unfold L logScale; exact Real.log_nonneg (by exact_mod_cast (show 1≤2*N by omega))
  have hmt : 0≤(m:ℝ)*L := by positivity
  have hI' : (∫ t in a..b,J t) ≤ (b-a)*(C*(n+m*L+M)+1) := by
    nlinarith [mul_le_mul_of_nonneg_right hpoly (sub_nonneg.mpr hab)]
  have hlen' : b-a≤d/(2000*(C+1)) := by
    unfold stepLength at hlen
    rw [h₁] at hlen
    convert hlen using 1 <;> ring
  have hdiv : (∫ t in a..b,J t)/d≤(C*(n+m*L+M)+1)/(2000*(C+1)) := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ (b-a)*(C*(n+m*L+M)+1) := hI'
      _ ≤ (d/(2000*(C+1)))*(C*(n+m*L+M)+1) :=
        mul_le_mul_of_nonneg_right hlen' (by positivity)
      _ = _ := by ring
  have hn' : n = ((⋃ i∈S,componentCubes γ a b d i).ncard:ℝ) := by
    unfold n
    exact_mod_cast hn
  have hcover := whole_component_cube_count δ σ a b d hd hab Z hZ S (largeLabels_whole tuning γ a b)
  change (↑(⋃ i∈S,componentCubes γ a b d i).ncard:ℝ) ≤ 125*(k+(∫ t in a..b,J t)/d) at hcover
  rw [← hn'] at hcover
  have hlarge : 2000*(C+1)*(m*L)≤n+k := by
    rw [hSize] at hsize
    unfold n k L
    push_cast at hsize
    linarith
  exact large_component_absorb C n k (m*L) M hC hnt hkt hmt hM hka
    (hcover.trans (by linarith)) hlarge

end RepulsiveChaos.StepRest
