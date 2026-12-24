module
public import RepulsiveChaos.Step.Rest.Monotonicity
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical

theorem internalEdges_mem {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) {e : EdgeLabel N}
    (he : e ∈ internalEdges s S) : e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧
      sameComponent (physical s) s.a s.b (stepSide s.tuning N) e.1 e.2 := by
  unfold internalEdges at he
  have hh := Finset.mem_filter.mp he
  exact ⟨(Finset.mem_product.mp hh.1).1,(Finset.mem_product.mp hh.1).2,hh.2⟩

theorem refStep_self {N : ℕ} (T pad Cdata cdata : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad Cdata cdata)
    (back : Bool) (i : Fin N) : refStep s back (stepLaunch s back) i=physical s (stepLaunch s back) i := by
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hs
  have hmem : stepLaunch s back ∈ Icc (0:ℝ) T := by
    unfold stepLaunch
    split_ifs
    · exact ⟨ha.1.trans hb.1,hb.2⟩
    · exact ha
  exact htr.1.self _ (paddedWindow_of_Icc hd.pad_pos hmem) _

theorem edge_price_consequences (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ e ∈ internalEdges s S,
      edgeImpulse s back e ≤ Real.sqrt (spacingD N*edgeSpeed s back e/likelihoodScale δ N) ∧
      edgeSpeed s back e ≤ C'*logScale N ∧
      (∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
        spacingD N*edgeImpulse s back f/edgeRadius s back e) ≤ C'*(logScale N)^(-8:ℝ) := by
  refine ⟨1+4*Cgeom+Cgeom^2,by positivity,2,?_⟩
  intro N hN s hs hδs S hS back hP e he
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (le_trans (by decide : 1≤2) hN)
  have hNp : 0 < (N:ℝ) := by linarith
  have hL := step_logScale_one_le hN
  have hLp : 0 < logScale N := by linarith
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hcoreD : coreRadius δ N ≤ spacingD N := by
    unfold coreRadius spacingD
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have hq : charge N=(spacingD N)^3 := by
    unfold charge spacingD
    rw [← Real.rpow_mul_natCast hNp.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have ⟨hei,hej,hij,hcomp⟩ := internalEdges_mem s S he
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e hij.ne
  have hr : 0 < edgeRadius s back e := hcore.trans_le (hδs ▸ hExt.2.1)
  have hu := hExt.2.2.1
  have hprice := hP.2.1 e he
  have hspeed : edgeSpeed s back e ≤ (1+4*Cgeom)*logScale N := by
    have ht : stepLaunch s back ∈ Icc s.a s.b := by unfold stepLaunch; split_ifs <;> exact ⟨by linarith [hs.2.2.2.2.2.2.2.2.2.2.1.1],by linarith [hs.2.2.2.2.2.2.2.2.2.2.1.1]⟩
    have hγ : ContinuousOn (physical s) (Icc s.a s.b) := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
    have hd : 0 < stepSide s.tuning N := by unfold stepSide; have hh := hs.2.2.2.2.2.1.1; positivity
    have hside : stepSide s.tuning N ≤ spacingD N :=
      mul_le_of_le_one_left hD.le hs.2.2.2.2.2.1.2.1
    have hdist := (component_geometry (physical s) s.a s.b (stepSide s.tuning N)
      (ht.1.trans ht.2) hd hγ).2.2.2.2 e.1 e.2 hcomp _ _ ht ht
    have hsize := hS.2.2.1 e.1 hei
    have hrle : edgeRadius s back e ≤ max (coreRadius δ N) (pairDist (physical s (stepLaunch s back)) e.1 e.2) := by
      refine hExt.1.2 ?_
      refine ⟨stepLaunch s back,ht,?_⟩
      unfold edgeRho pairDist
      rw [hδs,refStep_self T pad Cdata cdata s hs back e.1,refStep_self T pad Cdata cdata s hs back e.2]
    have hrle' : edgeRadius s back e ≤ (1+4*Cgeom)*logScale N*spacingD N := by
      refine hrle.trans (max_le ?_ ?_)
      · exact hcoreD.trans (le_mul_of_one_le_left hD.le (by nlinarith))
      · unfold pairDist
        refine hdist.trans ?_
        calc
          _ ≤ 4*spacingD N*(Cgeom*logScale N) := mul_le_mul (mul_le_mul_of_nonneg_left hside (by norm_num)) hsize (by positivity) (by positivity)
          _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ logScale N) hD.le]
    unfold edgeSpeed
    apply max_le
    · unfold pairSpeed
      exact (norm_sub_le _ _).trans (by linarith [hS.2.2.2.1 e.1 hei _ ht,hS.2.2.2.1 e.2 hej _ ht])
    · exact (div_le_iff₀ hD).2 hrle'
  refine ⟨?_,hspeed.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Cgeom]) (by linarith)),?_⟩
  · apply (sq_le_sq₀ (edgeImpulse_nn s back e) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by unfold likelihoodScale; positivity)]
    rw [hδs] at hprice
    exact (div_le_iff₀ hu).1 hprice |>.trans_eq (by ring_nf)
  · let F := (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f)
    let J := componentLabels (physical s) s.a s.b (stepSide s.tuning N) e.1
    have hsub : F ⊆ J.product J := by
      intro f hf
      obtain ⟨hfm,hfne,hfsame⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfi,hfj,hfij,hfcomp⟩ := internalEdges_mem s S hfm
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfsame⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfsame.trans hfcomp⟩⟩
    have hcard : (F.card:ℝ) ≤ (Cgeom*logScale N)^2 := by
      have hh : (J.card:ℝ) ≤ Cgeom*logScale N := by
        refine le_trans ?_ (hS.2.2.1 e.1 hei)
        unfold J componentSize
        exact_mod_cast Nat.le_add_right _ _
      calc
        _ ≤ ((J.product J).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (J.card:ℝ)^2 := by simp [pow_two]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hh _
    have hterm (f : EdgeLabel N) (hf : f ∈ F) : spacingD N*edgeImpulse s back f/edgeRadius s back e ≤ (logScale N)^(-10:ℝ) := by
      obtain ⟨hfm,hfne,hfcomp⟩ := Finset.mem_filter.mp hf
      have hfr : 0 < edgeRadius s back f := hcore.trans_le (hδs ▸ (step_extrema_facts T pad Cdata cdata s hs back f (internalEdges_mem s S hfm).2.2.1.ne).2.1)
      have hfu := (step_extrema_facts T pad Cdata cdata s hs back f (internalEdges_mem s S hfm).2.2.1.ne).2.2.1
      have hh := hP.2.2 e he f hfm hfne hfcomp
      unfold edgeImpulse
      rw [Real.rpow_neg hLp.le,Real.rpow_ofNat]
      have hprod : 0 < edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f := by positivity
      rw [show spacingD N*(charge N/(edgeRadius s back f*edgeSpeed s back f))/edgeRadius s back e =
        (charge N*spacingD N)/(edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f) by field_simp [hr.ne',hfr.ne',hfu.ne']]
      exact (div_le_iff₀ hprod).2 ((le_inv_mul_iff₀ (by positivity : 0 < logScale N^10)).2 (by linarith [hh]))
    change (∑ f ∈ F,_) ≤ _
    calc
      _ ≤ ∑ f ∈ F,(logScale N)^(-10:ℝ) := Finset.sum_le_sum hterm
      _ = (F.card:ℝ)*(logScale N)^(-10:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ (Cgeom*logScale N)^2*(logScale N)^(-10:ℝ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cgeom^2*(logScale N)^(-8:ℝ) := by
        rw [mul_pow,mul_assoc,← Real.rpow_natCast (logScale N) 2,← Real.rpow_add hLp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end RepulsiveChaos.StepRest
