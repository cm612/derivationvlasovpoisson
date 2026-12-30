module

public import RieszChaos.ProofsB.VarSup.PicardFirst

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open Set MeasureTheory Filter CoulombCutoff
open scoped NNReal Topology Interval ContDiff

set_option maxHeartbeats 350000 in
/-- Scaled-time version of the actual first Picard construction.
The initial weighted first derivative may grow linearly in `L`. The
time horizon is `τ / L`, with `τ` independent of `L` at the fixed exponent. -/
theorem uncut_first_picard_scaled {α : ℝ} (hα : 2 < α ∧ α < 3) (A B₀ : ℝ) (hA : 0≤A) (hB₀ : 0≤B₀) :
    ∃ τ R K₀ Λ₀ : ℝ,0<τ ∧ 0≤R ∧ 0≤K₀ ∧ 0≤Λ₀ ∧
    ∀ L : ℝ,1≤L→let T:=τ/L; let B:=B₀*L; let K:=K₀*L; let Λ:=Λ₀*L;
    0<T ∧ 0≤K ∧ 0≤Λ ∧ 4*R*T≤1 ∧ (1+K)*T≤Real.log 2 ∧ 2*T*Λ≤1/2 ∧
      ∀ fin : Phase→ℝ,ContDiff ℝ 1 fin→
        (∀ z,‖fin z‖≤A*PhaseWeight z)→
        (∀ z,‖fderiv ℝ fin z‖≤B*PhaseWeight z)→
        ∃ (F : ℕ→ℝ→Phase→ℝ) (φ : ℕ→ℝ→ℝ→Phase→Phase),
          F 0=(fun _=>fin) ∧
          (∀ n,F (n+1)=fun t z=>fin (φ n 0 (clampLE T t) z)) ∧
          (∀ n,FirstClass T (2*A) (4*B) (F n)) ∧
          (∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (F n))) (φ n)) ∧
          (∀ n s t,MeasurePreserving (φ n s t) volume volume) ∧
          (∀ n,Continuous (fun p : ℝ×ℝ×Phase=>φ n p.1 p.2.1 p.2.2)) ∧
          (∀ n t x,‖rieszField α (F n) t x‖≤R) ∧
          (∀ n t x,‖fderiv ℝ (rieszField α (F n) t) x‖≤K) ∧
          (∀ n t z,PhaseWeight (φ n 0 (clampLE T t) z)≤2*PhaseWeight z) ∧
          ∀ n δ,0≤δ→δ≤1→(∀ t z,‖φ (n+1) 0 (clampLE T t) z-φ n 0 (clampLE T t) z‖≤δ)→
            ∀ t x,‖rieszField α (F (n+2)) t x-rieszField α (F (n+1)) t x‖≤Λ*δ := by
  classical
  obtain ⟨C,hC,H⟩ := uncut_first_class_field hα
  obtain ⟨Cdiff,hCdiff,Hdiff⟩ := uncut_weighted_field_difference hα
  let R := C*(2*A)
  let K₀ := C*(4*B₀)
  let Λ₀ := Cdiff*(B₀*3^10*2)
  have hR : 0≤R := by unfold R; positivity
  have hK₀ : 0≤K₀ := by unfold K₀; positivity
  have hΛ₀ : 0≤Λ₀ := by unfold Λ₀; positivity
  let τ := min (1/(40*(10+R))) (min (Real.log 2/(1+K₀)) (min (1/(4*(R+1))) (1/(4*(Λ₀+1)))))
  have hτ : 0<τ := by
    unfold τ
    exact lt_min (by positivity) (lt_min (div_pos (Real.log_pos (by norm_num)) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hτsmall : τ*(10+R)≤1/40 := by
    have H := (le_div_iff₀ (show 0<40*(10+R) by positivity)).mp (min_le_left _ _ : τ≤_)
    nlinarith
  have hτ1 : τ≤1 := by nlinarith [mul_nonneg hτ.le hR]
  have hτ4 : 4*R*τ≤1 := by
    have H := (le_div_iff₀ (show 0<4*(R+1) by positivity)).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : τ≤_)
    nlinarith
  have hτK : (1+K₀)*τ≤Real.log 2 := by
    have H := (le_div_iff₀ (show 0<1+K₀ by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _) : τ≤_)
    linarith
  have hτΛ : 2*τ*Λ₀≤1/2 := by
    have H := (le_div_iff₀ (show 0<4*(Λ₀+1) by positivity)).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) : τ≤_)
    nlinarith
  refine ⟨τ,R,K₀,Λ₀,hτ,hR,hK₀,hΛ₀,?_⟩
  intro L hL
  let T := τ/L
  let B := B₀*L
  let K := K₀*L
  let Λ := Λ₀*L
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hT : 0<T := div_pos hτ hL0
  have hTT : T≤τ := div_le_self hτ.le hL
  have hB : 0≤B := by unfold B; positivity
  have hK : 0≤K := by unfold K; positivity
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hKeq : K=C*(4*B) := by unfold K K₀ B; ring
  have hΛeq : Λ=Cdiff*(B*3^10*2) := by unfold Λ Λ₀ B; ring
  have hTsmall : T*(10+R)≤1/40 :=
    (mul_le_mul_of_nonneg_right hTT (by positivity)).trans hτsmall
  have hT1 : T≤1 := hTT.trans hτ1
  have hT4 : 4*R*T≤1 := (mul_le_mul_of_nonneg_left hTT (by positivity)).trans hτ4
  have hRT : R*T≤1 := by linarith [mul_nonneg hR hT.le]
  have hKT : (1+K)*T≤Real.log 2 := by
    calc
      _≤((1+K₀)*L)*T := mul_le_mul_of_nonneg_right (by unfold K; nlinarith [hL]) hT.le
      _=(1+K₀)*τ := by unfold T; field_simp
      _≤_ := hτK
  have hTΛ : 2*T*Λ≤1/2 := by
    rw [show 2*T*Λ=2*τ*Λ₀ by unfold T Λ; field_simp]
    exact hτΛ
  refine ⟨hT,hK,hΛ,hT4,hKT,hTΛ,?_⟩
  intro fin hfin hfin0 hfin1
  have hstep (f : ℝ→Phase→ℝ) (hf : FirstClass T (2*A) (4*B) f) :
      let E := rieszField α f
      Continuous (Function.uncurry E) ∧ (∀ t,Differentiable ℝ (E t)) ∧
      Continuous (fun p : ℝ×Pos=>fderiv ℝ (E p.1) p.2) ∧
      (∀ t x,‖E t x‖≤R) ∧ ∀ t x,‖fderiv ℝ (E t) x‖≤K := by
    simpa only [←hKeq] using H T (2*A) (4*B) (by positivity) (by positivity) f hf
  have hex : ∀ f : ℝ→Phase→ℝ,∃ φ : ℝ→ℝ→Phase→Phase,
      FirstClass T (2*A) (4*B) f →
      IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ ∧
      (∀ s t,MeasurePreserving (φ s t) volume volume) ∧
      (Continuous (fun p : ℝ×ℝ×Phase=>φ p.1 p.2.1 p.2.2)) ∧
      FirstClass T (2*A) (4*B) (fun t z=>fin (φ 0 (clampLE T t) z)) := by
    intro f
    by_cases hf : FirstClass T (2*A) (4*B) f
    · obtain ⟨hc,hd,hDc,h0,h1⟩ := hstep f hf
      obtain ⟨φ,h⟩ := uncut_first_class_transport hT.le hT1 hR hK hA hB hRT hTsmall hKT
        fin hfin hfin0 hfin1 (rieszField α f) hc hd hDc h0 h1
      exact ⟨φ,fun _=>h⟩
    · exact ⟨fun _ _ z=>z,fun h=>False.elim (hf h)⟩
  choose φOf hφOf using hex
  let F : ℕ→ℝ→Phase→ℝ := fun n=>Nat.rec (fun _=>fin) (fun _ f t z=>fin (φOf f 0 (clampLE T t) z)) n
  let φ := fun n=>φOf (F n)
  have hF0 : F 0=(fun _=>fin) := rfl
  have hFs (n : ℕ) : F (n+1)=fun t z=>fin (φ n 0 (clampLE T t) z) := rfl
  have hFcl : ∀ n,FirstClass T (2*A) (4*B) (F n) := by
    intro n
    induction n with
    | zero =>
      rw [hF0]
      refine ⟨fun _=>rfl,hfin.continuous.comp continuous_snd,fun _=>hfin.differentiable one_ne_zero,
        (hfin.continuous_fderiv (by norm_num)).comp continuous_snd,?_,?_⟩
      · intro t z
        exact (hfin0 z).trans (mul_le_mul_of_nonneg_right (by linarith) (phase_weight_slow.1 z))
      · intro t z
        exact (hfin1 z).trans (mul_le_mul_of_nonneg_right (by linarith) (phase_weight_slow.1 z))
    | succ n ih =>
      rw [hFs]
      exact (hφOf (F n) ih).2.2.2
  have hφ (n : ℕ) := hφOf (F n) (hFcl n)
  have hfB (n : ℕ) := (hstep (F n) (hFcl n)).2.2.2.1
  have hfD (n : ℕ) := (hstep (F n) (hFcl n)).2.2.2.2
  have hwt (n : ℕ) (t : ℝ) (z : Phase) : PhaseWeight (φ n 0 (clampLE T t) z)≤2*PhaseWeight z :=
    small_inverse_weight hT.le hT1 hR hRT hTsmall (rieszField α (F n)) (φ n)
      (fun r _=>hfB n r) (hφ n).1 (clampLE T t) (abs_le.mp (abs_clampLE_le hT.le t).1) z
  refine ⟨F,φ,hF0,hFs,hFcl,fun n=>(hφ n).1,fun n=>(hφ n).2.1,fun n=>(hφ n).2.2.1,
    hfB,hfD,hwt,?_⟩
  intro n δ hδ0 hδ hnear t x
  have hb (z : Phase) : ‖F (n+2) t z-F (n+1) t z‖≤(B*3^10*2*δ)*PhaseWeight z := by
    rw [hFs (n+1),hFs n,Real.norm_eq_abs]
    exact weighted_inverse_difference fin (hfin.differentiable one_ne_zero) B 2 δ hB (by norm_num) hδ0 hδ
      hfin1 (φ (n+1) 0 (clampLE T t)) (φ n 0 (clampLE T t)) (hwt (n+1) t) (hnear t) z
  have H' := Hdiff (F (n+2) t) (F (n+1) t) (2*A) (2*A)
    (B*3^10*2*δ) (by positivity) (by positivity) (by positivity)
    ((hFcl (n+2)).cont.comp (continuous_const.prodMk continuous_id))
    ((hFcl (n+1)).cont.comp (continuous_const.prodMk continuous_id))
    ((hFcl (n+2)).zero_bound t) ((hFcl (n+1)).zero_bound t) hb x
  change ‖rieszField α (fun _=>F (n+2) t) 0 x-
    rieszField α (fun _=>F (n+1) t) 0 x‖≤Λ*δ
  exact H'.trans_eq (by rw [hΛeq]; ring)

set_option maxHeartbeats 350000 in
/-- Convergence of prescribed actual Picard iterates at any common
short time satisfying the invariant-ball and contraction bounds. -/
theorem uncut_fixed_point_of_data {α : ℝ} (hα : 2 < α ∧ α < 3) {T R K Λ A B : ℝ}
    (hT : 0<T) (hR : 0≤R) (hK : 0≤K) (_hΛ : 0≤Λ) (hA : 0≤A) (hB : 0≤B)
    (hRT : 4*R*T≤1) (hKT : (1+K)*T≤Real.log 2) (hTΛ : 2*T*Λ≤1/2)
    (fin : Phase→ℝ) (hfin : ContDiff ℝ 1 fin)
    (hfin0 : ∀ z,‖fin z‖≤A*PhaseWeight z)
    (hfin1 : ∀ z,‖fderiv ℝ fin z‖≤B*PhaseWeight z)
    (F : ℕ→ℝ→Phase→ℝ) (φn : ℕ→ℝ→ℝ→Phase→Phase)
    (_hF0 : F 0=(fun _=>fin))
    (hFs : ∀ n,F (n+1)=fun t z=>fin (φn n 0 (clampLE T t) z))
    (hFcl : ∀ n,FirstClass T (2*A) (4*B) (F n))
    (hφn : ∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (F n))) (φn n))
    (hEbd : ∀ n t x,‖rieszField α (F n) t x‖≤R)
    (hDK : ∀ n t x,‖fderiv ℝ (rieszField α (F n) t) x‖≤K)
    (hweight : ∀ n t z,PhaseWeight (φn n 0 (clampLE T t) z)≤2*PhaseWeight z)
    (hrec : ∀ n δ,0≤δ→δ≤1→(∀ t z,‖φn (n+1) 0 (clampLE T t) z-φn n 0 (clampLE T t) z‖≤δ)→
      ∀ t x,‖rieszField α (F (n+2)) t x-rieszField α (F (n+1)) t x‖≤Λ*δ) :
    ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase),
      (∀ t z,f t z=fin (φ 0 (clampLE T t) z)) ∧
      IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ ∧
      (∀ s t,MeasurePreserving (φ s t) volume volume) ∧
      Continuous (fun p : ℝ×ℝ×Phase=>φ p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : ℝ×Phase=>f p.1 p.2) ∧
      (∀ t z,‖f t z‖≤2*A*PhaseWeight z) ∧
      (∀ t x,‖rieszField α f t x‖≤R) ∧
      (∀ t,LipschitzWith K.toNNReal (rieszField α f t)) ∧
      (∀ n t z,‖φn (n+1) 0 (clampLE T t) z-φn n 0 (clampLE T t) z‖≤2*T*(2*R*(1/2:ℝ)^n)) ∧
      TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2)
        (fun p=>φ 0 (clampLE T p.1) p.2) atTop := by
  obtain ⟨C,hC,Hc⟩ := uncut_first_class_field hα
  obtain ⟨Cdiff,hCdiff,Hdiff⟩ := uncut_weighted_field_difference hα
  let E := fun n=>rieszField α (F n)
  let K' : NNReal := ⟨K,hK⟩
  let Q : NNReal := max 1 K'
  have hQ : (Q:ℝ)≤1+K := by
    unfold Q
    rw [NNReal.coe_max,NNReal.coe_one]
    exact max_le (by linarith) (by change K≤1+K; linarith)
  have hExp (t : ℝ) (ht : |t|≤T) : Real.exp ((Q:ℝ)*|t|)≤2 := by
    rw [←Real.exp_log (by norm_num : 0<(2:ℝ))]
    exact Real.exp_le_exp.mpr ((mul_le_mul hQ ht (abs_nonneg _) (by linarith)).trans hKT)
  have hEc (n : ℕ) := (Hc T (2*A) (4*B) (by positivity) (by positivity) (F n) (hFcl n)).1
  have hEd (n : ℕ) := (Hc T (2*A) (4*B) (by positivity) (by positivity) (F n) (hFcl n)).2.1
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
  have hlimc : Continuous (Function.uncurry (CoulombCutoff.vlasovField Elim)) := by
    unfold Function.uncurry CoulombCutoff.vlasovField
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
  have hwtc : Continuous PhaseWeight := by
    unfold PhaseWeight
    exact (jb_smooth.continuous.pow _).inv₀ (fun z=>pow_ne_zero _ (japaneseBracket_pos z).ne')
  have hwt (t : ℝ) (z : Phase) : PhaseWeight (φ 0 (clampLE T t) z)≤2*PhaseWeight z := by
    apply le_of_tendsto (hwtc.continuousAt.tendsto.comp (hφconv.tendsto_at (t,z)))
    exact Eventually.of_forall fun n=>hweight n t z
  have hfb (t : ℝ) (z : Phase) : ‖f t z‖≤2*A*PhaseWeight z :=
    (hfin0 _).trans ((mul_le_mul_of_nonneg_left (hwt t z) hA).trans_eq (by ring))
  have hactual (t : ℝ) (x : Pos) : rieszField α f t x=Elim t x := by
    let D := Cdiff*(B*3^10*2)
    have hD : 0≤D := by unfold D; positivity
    have Hn : Tendsto (fun n=>E (n+1) t x) atTop (𝓝 (rieszField α f t x)) := by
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
      have hb (z : Phase) : ‖F (n+1) t z-f t z‖≤(B*3^10*2*ε')*PhaseWeight z := by
        rw [hFs n,Real.norm_eq_abs]
        exact weighted_inverse_difference fin (hfin.differentiable one_ne_zero) B 2 ε' hB (by norm_num)
          he'.le (min_le_left _ _) hfin1 (φn n 0 (clampLE T t)) (φ 0 (clampLE T t)) (hweight n t) hnear z
      have H' := Hdiff (F (n+1) t) (f t) (2*A) (2*A)
        (B*3^10*2*ε') (by positivity) (by positivity) (by positivity)
        ((hFcl (n+1)).cont.comp (continuous_const.prodMk continuous_id))
        (hfc.comp (continuous_const.prodMk continuous_id)) ((hFcl (n+1)).zero_bound t) (hfb t) hb x
      change ‖E (n+1) t x-rieszField α f t x‖<ε
      refine lt_of_le_of_lt (H'.trans_eq (show Cdiff*(B*3^10*2*ε')=D*ε' by unfold D; ring)) ?_
      have H'' := (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (ε/(D+1))) hD)
      refine H''.trans_lt ?_
      rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0<D+1)]
      nlinarith
    exact (tendsto_nhds_unique ((hEconv.tendsto_at (t,x)).comp (tendsto_add_atTop_nat 1)) Hn).symm
  have heq : rieszField α f=Elim := funext fun t=>funext fun x=>hactual t x
  refine ⟨f,φ,fun _ _=>rfl,heq.symm ▸ hφ,fun s t=>vlasovFlow_measurePreserving hElimc hElimLip hφ s t,
    hφc,hfc,hfb,?_,?_,fun n=>hnflow n (hErec n),hφconv⟩
  · intro t x; rw [heq]; exact hElimb t x
  · intro t; rw [heq]; have heK : K.toNNReal=K' := Real.toNNReal_of_nonneg hK; rw [heK]; exact hElimLip t

end RieszChaos.ProofsB.VarSupPicard
