module
public import ChaosF.Level0.Proofs.RowSum
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

theorem random_subset_hits_proof {T R S : Type*} [Fintype T] [DecidableEq T] [Fintype R] [Fintype S] [DecidableEq S] (slab : T  →  S)
    (A B : R  →  Finset T) (m c₂ L2 : ℝ) (hm : 0 < m) (hL2 : 0  ≤  L2)
    (hA : ∀ r, c₂ * m  ≤  (A r).card) (hB : ∀ r, c₂ * m  ≤  (B r).card) (lam : S  →  ℝ) (hlam0 : ∀ s, 0 < lam s)
    (hlam : ∀ s, min 1 (L2 / m) * ((Finset.univ.filter (fun t => slab t = s)).card : ℝ)  ≤  lam s)
    (hfail : 2 * (Fintype.card R : ℝ) * Real.exp (-(c₂ * L2)) + 1 / 4 +
      ∑ s, (1 / 2 : ℝ) ^ (2 * Real.exp 1 * lam s) < 1) :
    ∃ Sel : Finset T, (∀ r, (Sel ∩ A r).Nonempty ∧ (Sel ∩ B r).Nonempty) ∧
      (Sel.card : ℝ)  ≤  4 * min 1 (L2 / m) * (Fintype.card T : ℝ) ∧
      ∀ s, ((Sel.filter (fun t => slab t = s)).card : ℝ) < 2 * Real.exp 1 * lam s := by
  classical
  let π := min 1 (L2/m)
  have hp0 : 0  ≤  π := le_min zero_le_one (div_nonneg hL2 hm.le)
  have hp1 : π  ≤  1 := min_le_left _ _
  let p : unitInterval := ⟨π,hp0,hp1⟩
  let μ := bernoulliMeasure true false p
  let P := Measure.pi (fun _ : T=> μ)
  let sel := fun b : T → Bool=> Finset.univ.filter (fun t=>b t=true)
  let X := fun t : T=>fun b : T → Bool=>if b t=true then (1:ℝ) else 0
  let miss := fun F : Finset T=>{b : T → Bool | ¬(sel b ∩ F).Nonempty}
  have hmiss (F : Finset T) (hF : c₂*m  ≤  F.card) : P (miss F)  ≤  ENNReal.ofReal (Real.exp (-(c₂*L2))) := by
    have hset : miss F = Set.univ.pi (fun t=>if t ∈ F then {false} else Set.univ) := by
      ext b
      simp only [miss,Set.mem_setOf_eq,Set.mem_univ_pi,Finset.Nonempty]
      constructor
      · intro h t
        by_cases htF : t ∈ F
        · have htfalse : b t=false := by
            by_contra! hh
            apply h
            exact ⟨t,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hbt : b t <;> simp_all⟩,htF⟩⟩
          simp [htF,htfalse]
        · simp [htF]
      · intro h ⟨t,ht⟩
        have hh := h t
        have htF := (Finset.mem_inter.mp ht).2
        have htrue := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).2
        simpa [htF,htrue] using hh
    rw [hset,Measure.pi_pi]
    have heq : (∏ t : T,μ (if t ∈ F then {false} else Set.univ)) = (ENNReal.ofReal (1-π))^F.card := by
      have he (t : T) : μ (if t ∈ F then {false} else Set.univ) = if t ∈ F then ENNReal.ofReal (1-π) else 1 := by
        by_cases h : t ∈ F
        · rw [if_pos h,if_pos h,show μ {false}=↑(unitInterval.toNNReal (unitInterval.symm p)) from bernoulliMeasure_apply_singleton_right p (by decide)]
          apply (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mp
          simp [p, unitInterval.symm, unitInterval.toNNReal,ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
          rfl
        · simp [h,μ]
      simp_rw [he]
      rw [Finset.prod_ite_mem_eq,Finset.prod_const]
    rw [heq,←ENNReal.ofReal_pow (by linarith : 0 ≤ 1-π)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hπ : π=1
    · rw [hπ,sub_self]
      by_cases hcard : F.card=0
      · rw [hcard,pow_zero]
        have hc : c₂ ≤ 0 := by
          have h := hF
          rw [hcard,Nat.cast_zero] at h
          nlinarith
        exact Real.one_le_exp (by nlinarith)
      · simp [hcard, (Real.exp_pos _).le]
    · have hπ' : π=L2/m := by
        unfold π at hπ ⊢
        apply min_eq_right
        by_contra! h; exact hπ (min_eq_left h.le)
      calc
        _  ≤  Real.exp (-π)^F.card := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp (-π)]
        _ = Real.exp (-π*(F.card:ℝ)) := by rw [←Real.exp_nat_mul]; congr 1; ring
        _  ≤  _ := by
          apply Real.exp_le_exp.mpr
          have hh := mul_le_mul_of_nonneg_left hF hp0
          have he : π*(c₂*m)=c₂*L2 := by rw [hπ']; field_simp
          rw [he] at hh
          linarith
  have hXmeas (t : T) : Measurable (X t) := by unfold X; fun_prop
  have hXi (t : T) : Integrable (X t) P := Integrable.of_bound (hXmeas t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b=>by simp [X]; split_ifs <;> norm_num)
  have hXint (t:T) : ∫ b,X t b ∂P=π := by
    let g := fun b : Bool=>if b=true then (1:ℝ) else 0
    have hg : Measurable g := by unfold g; fun_prop
    have h := measurePreserving_eval (μ:=fun _ : T=>μ) t
    have hm : P.map (Function.eval t)=μ := h.map_eq
    have hi : (∫ b, g b ∂(P.map (Function.eval t))) = ∫ b,X t b ∂P := integral_map h.measurable.aemeasurable hg.aestronglyMeasurable
    rw [←hi,hm,integral_bernoulliMeasure]
    simp [g,p]
  have hsum (b : T → Bool) : (sel b).card = ∑ t, if b t=true then (1:ℕ) else 0 := by simp [sel]
  have hsumR (b : T → Bool) : ((sel b).card:ℝ)=∑ t,X t b := by
    rw [hsum,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : b t=true <;> simp [X,h]
  let W := fun b : T → Bool=>∑ t,X t b
  have hWi : Integrable W P := integrable_finsetSum _ (fun t _=>hXi t)
  have hW0 (b : T → Bool) : 0 ≤ W b := by change 0≤∑ t,X t b; rw [←hsumR]; positivity
  have hWmean : ∫ b,W b ∂P=π*(Fintype.card T:ℝ) := by
    rw [show W = fun b=>∑ t,X t b from rfl,integral_finsetSum _ (fun t _=>hXi t)]
    simp [hXint,Finset.sum_const,nsmul_eq_mul,mul_comm]
  let large := {b : T → Bool | 4*π*(Fintype.card T:ℝ) < ((sel b).card:ℝ)}
  have hlarge : P large  ≤  ENNReal.ofReal (1/4) := by
    let E := π*(Fintype.card T:ℝ)
    have hE : 0 ≤ E := by positivity
    by_cases hE0 : E=0
    · have hzero : ∫ b,W b ∂P=0 := hWmean.trans hE0
      have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hW0) hWi).mp hzero
      have h := ae_iff.mp (hae.mono fun b hb=>show b∉large from by simp [large,←mul_assoc,show 4*π*(Fintype.card T:ℝ)=4*E by unfold E;ring,hE0,hsumR,show (∑ t,X t b)=W b from rfl,hb])
      rw [show P large=0 by simpa using h]
      exact zero_le
    · have hEpos := lt_of_le_of_ne hE (Ne.symm hE0)
      have hh := mul_meas_ge_le_integral_of_nonneg (μ:=P) (Filter.Eventually.of_forall hW0) hWi (4*E)
      have hreal : (P {b | 4*E ≤ W b}).toReal  ≤  1/4 := by
        change 4*E*(P {b | 4*E ≤ W b}).toReal ≤ _ at hh
        rw [hWmean] at hh
        have hh' : 4*E*(P {b | 4*E ≤ W b}).toReal ≤ E := hh
        apply (le_of_mul_le_mul_left _ (show 0<4*E by positivity))
        nlinarith
      have hbound : P {b | 4*E ≤ W b}  ≤  ENNReal.ofReal (1/4) :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp (by simpa using hreal)
      apply (measure_mono ?_).trans hbound
      intro b hb
      change 4*π*(Fintype.card T:ℝ)<(sel b).card at hb
      rw [hsumR] at hb
      change 4*E ≤ W b
      unfold E W
      linarith
  let slabBad := fun s : S=>{b : T → Bool | 2*Real.exp 1*lam s ≤ ((sel b).filter (fun t=>slab t=s)).card}
  have hslab (s:S) : P (slabBad s)  ≤  ENNReal.ofReal ((1/2:ℝ)^(2*Real.exp 1*lam s)) := by
    let e := Fintype.equivFin T
    let Y := fun t : T=>fun b : Bool=> if slab t=s ∧ b=true then (1:ℝ) else 0
    let Z := fun i : Fin (Fintype.card T)=>fun b : T → Bool=>Y (e.symm i) (b (e.symm i))
    have hY (t:T) : Measurable (Y t) := by unfold Y; fun_prop
    have hZm (i:Fin (Fintype.card T)) : Measurable (Z i) := (hY _).comp (measurable_pi_apply _)
    have hZind : iIndepFun Z P := (iIndepFun_pi (μ:=fun _ : T=>μ) (X:=Y) (fun t=>(hY t).aemeasurable)).precomp e.symm.injective
    have hZ01 (i:Fin (Fintype.card T)) (b:T → Bool) : 0 ≤ Z i b ∧ Z i b ≤ 1 := by unfold Z Y; split_ifs <;> norm_num
    have hZi (i:Fin (Fintype.card T)) : ∫ b,Z i b ∂P = if slab (e.symm i)=s then π else 0 := by
      have h := measurePreserving_eval (μ:=fun _ : T=>μ) (e.symm i)
      have hm : P.map (Function.eval (e.symm i))=μ := h.map_eq
      have hi : (∫ b, Y (e.symm i) b ∂(P.map (Function.eval (e.symm i)))) = ∫ b,Z i b ∂P := integral_map h.measurable.aemeasurable (hY _).aestronglyMeasurable
      rw [←hi,hm,integral_bernoulliMeasure]
      by_cases h : slab (e.symm i)=s <;> simp [Y,h,p]
    have hmean : ∑ i,∫ b,Z i b ∂P ≤ lam s := by
      simp_rw [hZi]
      rw [e.symm.sum_comp (fun t=>if slab t=s then π else 0)]
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact hlam s
    have hZsum (b:T → Bool) : ∑ i,Z i b = (((sel b).filter (fun t=>slab t=s)).card:ℝ) := by
      change ∑ i,Y (e.symm i) (b (e.symm i)) = _
      rw [e.symm.sum_comp (fun t=>Y t (b t))]
      simp only [Z,Equiv.symm_apply_apply,Y,sel,Finset.filter_filter]
      simp [Finset.sum_ite,and_comm]
    have htail := row_sum_tail_proof P Z hZm hZ01 hZind hmean (by linarith [mul_pos (Real.exp_pos 1) (hlam0 s)] : Real.exp 1*lam s ≤ 2*Real.exp 1*lam s)
    have heq : (Real.exp 1*lam s)/(2*Real.exp 1*lam s)=1/2 := by field_simp [ne_of_gt (hlam0 s)]
    rw [heq] at htail
    have he : slabBad s = {b | 2*Real.exp 1*lam s ≤ ∑ i,Z i b} := by ext b; simp [slabBad,hZsum]
    rw [he]
    exact htail
  let bad := (⋃ r,miss (A r) ∪ miss (B r)) ∪ large ∪ (⋃ s,slabBad s)
  have hbad : P bad < 1 := by
    have hh : P bad  ≤  ENNReal.ofReal (2*(Fintype.card R:ℝ)*Real.exp (-(c₂*L2))+1/4+∑ s,(1/2:ℝ)^(2*Real.exp 1*lam s)) := by
      calc
        _  ≤  P (⋃ r,miss (A r) ∪ miss (B r)) + P large + P (⋃ s,slabBad s) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        _  ≤  (∑ r : R, (ENNReal.ofReal (Real.exp (-(c₂*L2))) + ENNReal.ofReal (Real.exp (-(c₂*L2))))) + ENNReal.ofReal (1/4) + ∑ s, ENNReal.ofReal ((1/2:ℝ)^(2*Real.exp 1*lam s)) := by
          gcongr
          · apply (measure_iUnion_fintype_le P _).trans
            exact Finset.sum_le_sum (fun r _=>(measure_union_le _ _).trans (add_le_add (hmiss _ (hA r)) (hmiss _ (hB r))))
          · exact (measure_iUnion_fintype_le P _).trans (Finset.sum_le_sum fun s _=>hslab s)
        _ = _ := by
          have h1 : (∑ r : R, (ENNReal.ofReal (Real.exp (-(c₂*L2))) + ENNReal.ofReal (Real.exp (-(c₂*L2))))) =
              ENNReal.ofReal (2*(Fintype.card R:ℝ)*Real.exp (-(c₂*L2))) := by
            calc
              _ = (Fintype.card R:ℝ≥0∞)*(ENNReal.ofReal (Real.exp (-(c₂*L2)))+ENNReal.ofReal (Real.exp (-(c₂*L2)))) := by
                simp [Finset.sum_const,nsmul_eq_mul,mul_add]
              _ = ENNReal.ofReal ((Fintype.card R:ℝ)*(Real.exp (-(c₂*L2))+Real.exp (-(c₂*L2)))) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_add (by positivity) (by positivity)]
              _ = _ := by congr 1; ring
          rw [h1,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),
            ←ENNReal.ofReal_add (by positivity) (by norm_num),←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hh.trans_lt (by simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0<(1:ℝ)) |>.2 hfail)
  obtain ⟨b,hb⟩ : ∃ b,b∉bad := by
    by_contra! H
    have he : bad=Set.univ := eq_univ_of_forall H
    rw [he,measure_univ] at hbad
    exact lt_irrefl _ hbad
  refine ⟨sel b,?_,?_,?_⟩
  · intro r
    have h : b∉miss (A r) ∪ miss (B r) := fun hr=>hb (Or.inl (Or.inl (mem_iUnion.mpr ⟨r,hr⟩)))
    simpa [miss] using h
  · exact le_of_not_gt (fun h=>hb (Or.inl (Or.inr h)))
  · intro s
    exact lt_of_not_ge (fun h=>hb (Or.inr (mem_iUnion.mpr ⟨s,h⟩)))

end ChaosF.Proofs
