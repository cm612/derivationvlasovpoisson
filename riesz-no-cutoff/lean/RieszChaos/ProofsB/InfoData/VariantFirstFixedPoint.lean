module
public import RieszChaos.ProofsB.InfoData.VariantFirstPicardData
public import RieszChaos.ProofsB.InfoData.PerturbParamPicard

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped NNReal Topology Interval ContDiff

set_option maxHeartbeats 2500000 in
/-- Actual variant Picard convergence and fixed point on one common
positive time window, with the inverse approximants retained for
the later uniform higher derivative analysis. -/
theorem w1_variant_first_fixed_point (A B : ℝ) (hA : 0≤A) (hB : 0≤B) :
    ∃ T R K : ℝ,0<T ∧ 0≤R ∧ 0≤K ∧
    ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ fin : Phase→ℝ,ContDiff ℝ 1 fin→
        (∀ z,‖fin z‖≤A*w1PhaseWeight z)→
        (∀ z,‖fderiv ℝ fin z‖≤B*w1PhaseWeight z)→
        ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase)
          (F : ℕ→ℝ→Phase→ℝ) (φn : ℕ→ℝ→ℝ→Phase→Phase),
          (∀ t z,f t z=fin (φ 0 (clampLE T t) z)) ∧
          IsTimeDepFlow (vlasovField (variantRieszField α ρ χ f)) φ ∧
          (∀ s t,MeasurePreserving (φ s t) volume volume) ∧
          Continuous (fun p : ℝ×ℝ×Phase=>φ p.1 p.2.1 p.2.2) ∧
          Continuous (fun p : ℝ×Phase=>f p.1 p.2) ∧
          (∀ t z,‖f t z‖≤2*A*w1PhaseWeight z) ∧
          (∀ t x,‖variantRieszField α ρ χ f t x‖≤R) ∧
          (∀ t,LipschitzWith K.toNNReal (variantRieszField α ρ χ f t)) ∧
          F 0=(fun _=>fin) ∧
          (∀ n,F (n+1)=fun t z=>fin (φn n 0 (clampLE T t) z)) ∧
          (∀ n,W1VariantFirstClass T (2*A) (4*B) (F n)) ∧
          (∀ n,IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (F n))) (φn n)) ∧
          (∀ n t x,‖variantRieszField α ρ χ (F n) t x‖≤R) ∧
          (∀ n t x,‖fderiv ℝ (variantRieszField α ρ χ (F n) t) x‖≤K) ∧
          (∀ n t z,‖φn (n+1) 0 (clampLE T t) z-φn n 0 (clampLE T t) z‖≤2*T*(2*R*(1/2:ℝ)^n)) ∧
          TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2)
            (fun p=>φ 0 (clampLE T p.1) p.2) atTop := by
  obtain ⟨T,R,K,Λ,hT,hR,hK,hΛ,hRT,hKT,hTΛ,H⟩ := w1_variant_first_picard_data A B hA hB
  obtain ⟨C,hC,Hc⟩ := w1_variant_first_class_field
  obtain ⟨Cdiff,hCdiff,Hdiff⟩ := w1_variant_weighted_field_difference
  refine ⟨T,R,K,hT,hR,hK,?_⟩
  intro α ρ χ hχ hα hρ fin hfin hfin0 hfin1
  obtain ⟨F,φn,hF0,hFs,hFcl,hφn,hmp,hφnc,hEbd,hDK,hweight,hrec⟩ :=
    H α ρ χ hχ hα hρ fin hfin hfin0 hfin1
  let E := fun n=>variantRieszField α ρ χ (F n)
  let K' : NNReal := ⟨K,hK⟩
  let Q : NNReal := max 1 K'
  have hQ : (Q:ℝ)≤1+K := by
    unfold Q
    rw [NNReal.coe_max,NNReal.coe_one]
    exact max_le (by linarith) (by change K≤1+K; linarith)
  have hExp (t : ℝ) (ht : |t|≤T) : Real.exp ((Q:ℝ)*|t|)≤2 := by
    rw [←Real.exp_log (by norm_num : 0<(2:ℝ))]
    exact Real.exp_le_exp.mpr ((mul_le_mul hQ ht (abs_nonneg _) (by linarith)).trans hKT)
  have hEc (n : ℕ) := (Hc α ρ χ hχ hα hρ T (2*A) (4*B) (by positivity) (by positivity) (F n) (hFcl n)).1
  have hEd (n : ℕ) := (Hc α ρ χ hχ hα hρ T (2*A) (4*B) (by positivity) (by positivity) (F n) (hFcl n)).2.1
  have hLip (n : ℕ) (t : ℝ) : LipschitzWith K' (E n t) :=
    lipschitzWith_of_nnNorm_fderiv_le (hEd n t) (fun x=>hDK n t x)
  let d := fun n : ℕ=>2*R*(1/2:ℝ)^n
  have hd (n : ℕ) : 0≤d n := by unfold d; positivity
  have hnflow (n : ℕ) (h : ∀ t x,‖E (n+1) t x-E n t x‖≤d n) (t : ℝ) (z : Phase) :
      ‖φn (n+1) 0 (clampLE T t) z-φn n 0 (clampLE T t) z‖≤2*T*d n := by
    have H := timedepFlow_sub_le (lipschitzWith_vlasovField (hLip (n+1))) (hφn (n+1)) (hφn n)
      (e:=fun _=>d n) continuous_const (s:=0) (t:=clampLE T t)
      (fun r _ y=>by rw [norm_vlasovField_sub]; exact h r y.1) z
    rw [zero_sub,abs_neg,intervalIntegral.integral_const,smul_eq_mul,abs_mul,zero_sub,abs_neg,abs_of_nonneg (hd n)] at H
    exact H.trans (mul_le_mul (hExp _ (abs_clampLE_le hT.le t).1)
      (mul_le_mul_of_nonneg_right (abs_clampLE_le hT.le t).1 (hd n))
      (mul_nonneg (abs_nonneg _) (hd n)) (by norm_num) |>.trans_eq (by ring))
  have hErec (n : ℕ) : ∀ t x,‖E (n+1) t x-E n t x‖≤d n := by
    induction n with
    | zero =>
      intro t x
      exact ((norm_sub_le (E 1 t x) (E 0 t x)).trans (add_le_add (hEbd 1 t x) (hEbd 0 t x))).trans_eq (by simp [d]; ring)
    | succ n ih =>
      have hδ : 2*T*d n≤1 := by
        unfold d
        calc
          _ = 4*R*T*(1/2:ℝ)^n := by ring
          _ ≤ 1*(1/2:ℝ)^n := mul_le_mul_of_nonneg_right hRT (by positivity)
          _ ≤ 1 := by rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)
      intro t x
      have H := hrec n (2*T*d n) (by positivity) hδ (hnflow n ih) t x
      exact H.trans (by
        have H' := mul_le_mul_of_nonneg_right hTΛ (hd n)
        unfold d at H' ⊢
        rw [pow_succ]
        nlinarith [H'])
  have hsum : Summable d := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (2*R)
  let Elim := fun t x=>E 0 t x+∑' n,(E (n+1) t x-E n t x)
  have hEconv : TendstoUniformly (fun n (p : ℝ×Pos)=>E n p.1 p.2)
      (Function.uncurry Elim) atTop := by
    have H := tendstoUniformly_tsum_nat hsum (fun n (p : ℝ×Pos)=>hErec n p.1 p.2)
    rw [Metric.tendstoUniformly_iff] at H ⊢
    intro ε hε
    filter_upwards [H ε hε] with n hn p
    have he : E n p.1 p.2=E 0 p.1 p.2+∑ k∈Finset.range n,(E (k+1) p.1 p.2-E k p.1 p.2) := by
      rw [Finset.sum_range_sub (fun k=>E k p.1 p.2) n]; abel
    rw [he]
    dsimp [Function.uncurry,Elim]
    rw [dist_add_left]
    exact hn p
  have hElimc : Continuous (Function.uncurry Elim) :=
    hEconv.continuous (Frequently.of_forall fun n=>hEc n)
  have hElimb (t : ℝ) (x : Pos) : ‖Elim t x‖≤R := by
    apply le_of_tendsto (((hEconv.tendsto_at (t,x))).norm)
    exact Eventually.of_forall fun n=>hEbd n t x
  have hElimLip (t : ℝ) : LipschitzWith K' (Elim t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := ((hEconv.tendsto_at (t,x)).dist (hEconv.tendsto_at (t,y)))
    apply le_of_tendsto H
    exact Eventually.of_forall (fun n=>(hLip n t).dist_le_mul x y)
  have hlimc : Continuous (Function.uncurry (vlasovField Elim)) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hElimc.comp (continuous_fst.prodMk continuous_snd.fst))
  obtain ⟨φ,hφ⟩ := exists_flow_of_lipschitz_timedep hlimc (lipschitzWith_vlasovField hElimLip)
  have hφc := hφ.continuous_joint (lipschitzWith_vlasovField hElimLip)
  have hφconv : TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2)
      (fun p=>φ 0 (clampLE T p.1) p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hε' : 0<ε/(2*T+1) := div_pos hε (by positivity)
    filter_upwards [Metric.tendstoUniformly_iff.mp hEconv _ hε'] with n hn p
    have H := timedepFlow_sub_le (lipschitzWith_vlasovField (hLip n)) (hφn n) hφ
      (e:=fun _=>ε/(2*T+1)) continuous_const (s:=0) (t:=clampLE T p.1)
      (fun r _ y=>by rw [norm_vlasovField_sub,norm_sub_rev]; exact (by simpa [dist_eq_norm] using (hn (r,y.1)).le)) p.2
    rw [zero_sub,abs_neg,intervalIntegral.integral_const,smul_eq_mul,abs_mul,zero_sub,abs_neg,abs_of_pos hε'] at H
    rw [dist_eq_norm,norm_sub_rev]
    refine lt_of_le_of_lt (H.trans (mul_le_mul (hExp _ (abs_clampLE_le hT.le p.1).1)
      (mul_le_mul_of_nonneg_right (abs_clampLE_le hT.le p.1).1 hε'.le)
      (mul_nonneg (abs_nonneg _) hε'.le) (by norm_num))) ?_
    calc
      2*(T*(ε/(2*T+1))) = (ε*(2*T))/(2*T+1) := by ring
      _ < ε := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  let f := fun t z=>fin (φ 0 (clampLE T t) z)
  have hfc : Continuous (fun p : ℝ×Phase=>f p.1 p.2) :=
    hfin.continuous.comp (hφc.comp (continuous_const.prodMk (((continuous_clampLE T).comp continuous_fst).prodMk continuous_snd)))
  have hwtc : Continuous w1PhaseWeight := by
    unfold w1PhaseWeight
    exact (w1_jb_smooth.continuous.pow _).inv₀ (fun z=>pow_ne_zero _ (japaneseBracket_pos z).ne')
  have hwt (t : ℝ) (z : Phase) : w1PhaseWeight (φ 0 (clampLE T t) z)≤2*w1PhaseWeight z := by
    apply le_of_tendsto (hwtc.continuousAt.tendsto.comp (hφconv.tendsto_at (t,z)))
    exact Eventually.of_forall fun n=>hweight n t z
  have hfb (t : ℝ) (z : Phase) : ‖f t z‖≤2*A*w1PhaseWeight z :=
    (hfin0 _).trans ((mul_le_mul_of_nonneg_left (hwt t z) hA).trans_eq (by ring))
  have hactual (t : ℝ) (x : Pos) : variantRieszField α ρ χ f t x=Elim t x := by
    let D := Cdiff*(B*3^10*2)
    have hD : 0≤D := by unfold D; positivity
    have Hn : Tendsto (fun n=>E (n+1) t x) atTop (𝓝 (variantRieszField α ρ χ f t x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let ε' := min 1 (ε/(D+1))
      have he' : 0<ε' := lt_min one_pos (div_pos hε (by positivity))
      obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hφconv ε' he')
      refine ⟨N,?_⟩
      intro n hn
      have hnear (z : Phase) : ‖φn n 0 (clampLE T t) z-φ 0 (clampLE T t) z‖≤ε' := by
        rw [norm_sub_rev]
        simpa [dist_eq_norm] using (hN n hn (t,z)).le
      have hb (z : Phase) : ‖F (n+1) t z-f t z‖≤(B*3^10*2*ε')*w1PhaseWeight z := by
        rw [hFs n,Real.norm_eq_abs]
        exact w1_weighted_inverse_difference fin (hfin.differentiable one_ne_zero) B 2 ε' hB (by norm_num)
          he'.le (min_le_left _ _) hfin1 (φn n 0 (clampLE T t)) (φ 0 (clampLE T t)) (hweight n t) hnear z
      have H' := Hdiff α ρ χ hχ hα hρ (F (n+1) t) (f t) (2*A) (2*A)
        (B*3^10*2*ε') (by positivity) (by positivity) (by positivity)
        ((hFcl (n+1)).cont.comp (continuous_const.prodMk continuous_id))
        (hfc.comp (continuous_const.prodMk continuous_id)) ((hFcl (n+1)).zero_bound t) (hfb t) hb x
      change ‖E (n+1) t x-variantRieszField α ρ χ f t x‖<ε
      refine lt_of_le_of_lt (H'.trans_eq (show Cdiff*(B*3^10*2*ε')=D*ε' by unfold D; ring)) ?_
      have H'' := (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (ε/(D+1))) hD)
      refine H''.trans_lt ?_
      rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0<D+1)]
      nlinarith
    exact (tendsto_nhds_unique ((hEconv.tendsto_at (t,x)).comp (tendsto_add_atTop_nat 1)) Hn).symm
  have heq : variantRieszField α ρ χ f=Elim := funext fun t=>funext fun x=>hactual t x
  refine ⟨f,φ,F,φn,fun _ _=>rfl,heq.symm ▸ hφ,fun s t=>vlasovFlow_measurePreserving hElimc hElimLip hφ s t,
    hφc,hfc,hfb,?_,?_,hF0,hFs,hFcl,hφn,hEbd,hDK,fun n=>hnflow n (hErec n),hφconv⟩
  · intro t x; rw [heq]; exact hElimb t x
  · intro t; rw [heq]; have heK : K.toNNReal=K' := Real.toNNReal_of_nonneg hK; rw [heK]; exact hElimLip t

end RieszChaos.ProofsB
