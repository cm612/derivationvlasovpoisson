module
public import RieszChaos.ProofsB.InfoData.VariantFirstPicardData

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff NNReal

/-- Scaled-time version of the actual first Picard construction.
The initial weighted first derivative may grow linearly in L; the
time horizon is exactly tau/L with tau independent of L and kernel. -/
theorem w1_variant_first_picard_scaled (A B₀ : ℝ) (hA : 0≤A) (hB₀ : 0≤B₀) :
    ∃ τ R K₀ Λ₀ : ℝ,0<τ ∧ 0≤R ∧ 0≤K₀ ∧ 0≤Λ₀ ∧
    ∀ L : ℝ,1≤L→let T:=τ/L; let B:=B₀*L; let K:=K₀*L; let Λ:=Λ₀*L;
    0<T ∧ 0≤K ∧ 0≤Λ ∧ 4*R*T≤1 ∧ (1+K)*T≤Real.log 2 ∧ 2*T*Λ≤1/2 ∧
    ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ fin : Phase→ℝ,ContDiff ℝ 1 fin→
        (∀ z,‖fin z‖≤A*w1PhaseWeight z)→
        (∀ z,‖fderiv ℝ fin z‖≤B*w1PhaseWeight z)→
        ∃ (F : ℕ→ℝ→Phase→ℝ) (φ : ℕ→ℝ→ℝ→Phase→Phase),
          F 0=(fun _=>fin) ∧
          (∀ n,F (n+1)=fun t z=>fin (φ n 0 (clampLE T t) z)) ∧
          (∀ n,W1VariantFirstClass T (2*A) (4*B) (F n)) ∧
          (∀ n,IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (F n))) (φ n)) ∧
          (∀ n s t,MeasurePreserving (φ n s t) volume volume) ∧
          (∀ n,Continuous (fun p : ℝ×ℝ×Phase=>φ n p.1 p.2.1 p.2.2)) ∧
          (∀ n t x,‖variantRieszField α ρ χ (F n) t x‖≤R) ∧
          (∀ n t x,‖fderiv ℝ (variantRieszField α ρ χ (F n) t) x‖≤K) ∧
          (∀ n t z,w1PhaseWeight (φ n 0 (clampLE T t) z)≤2*w1PhaseWeight z) ∧
          ∀ n δ,0≤δ→δ≤1→(∀ t z,‖φ (n+1) 0 (clampLE T t) z-φ n 0 (clampLE T t) z‖≤δ)→
            ∀ t x,‖variantRieszField α ρ χ (F (n+2)) t x-variantRieszField α ρ χ (F (n+1)) t x‖≤Λ*δ := by
  classical
  obtain ⟨C,hC,H⟩ := w1_variant_first_class_field
  obtain ⟨Cdiff,hCdiff,Hdiff⟩ := w1_variant_weighted_field_difference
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
  intro α ρ χ hχ hα hρ fin hfin hfin0 hfin1
  have hstep (f : ℝ→Phase→ℝ) (hf : W1VariantFirstClass T (2*A) (4*B) f) :
      let E := variantRieszField α ρ χ f
      Continuous (Function.uncurry E) ∧ (∀ t,Differentiable ℝ (E t)) ∧
      Continuous (fun p : ℝ×Pos=>fderiv ℝ (E p.1) p.2) ∧
      (∀ t x,‖E t x‖≤R) ∧ ∀ t x,‖fderiv ℝ (E t) x‖≤K := by
    simpa only [←hKeq] using H α ρ χ hχ hα hρ T (2*A) (4*B) (by positivity) (by positivity) f hf
  have hex : ∀ f : ℝ→Phase→ℝ,∃ φ : ℝ→ℝ→Phase→Phase,
      W1VariantFirstClass T (2*A) (4*B) f →
      IsTimeDepFlow (vlasovField (variantRieszField α ρ χ f)) φ ∧
      (∀ s t,MeasurePreserving (φ s t) volume volume) ∧
      (Continuous (fun p : ℝ×ℝ×Phase=>φ p.1 p.2.1 p.2.2)) ∧
      W1VariantFirstClass T (2*A) (4*B) (fun t z=>fin (φ 0 (clampLE T t) z)) := by
    intro f
    by_cases hf : W1VariantFirstClass T (2*A) (4*B) f
    · obtain ⟨hc,hd,hDc,h0,h1⟩ := hstep f hf
      obtain ⟨φ,h⟩ := w1_variant_first_class_transport hT.le hT1 hR hK hA hB hRT hTsmall hKT
        fin hfin hfin0 hfin1 (variantRieszField α ρ χ f) hc hd hDc h0 h1
      exact ⟨φ,fun _=>h⟩
    · exact ⟨fun _ _ z=>z,fun h=>False.elim (hf h)⟩
  choose φOf hφOf using hex
  let F : ℕ→ℝ→Phase→ℝ := fun n=>Nat.rec (fun _=>fin) (fun _ f t z=>fin (φOf f 0 (clampLE T t) z)) n
  let φ := fun n=>φOf (F n)
  have hF0 : F 0=(fun _=>fin) := rfl
  have hFs (n : ℕ) : F (n+1)=fun t z=>fin (φ n 0 (clampLE T t) z) := rfl
  have hFcl : ∀ n,W1VariantFirstClass T (2*A) (4*B) (F n) := by
    intro n
    induction n with
    | zero =>
      rw [hF0]
      refine ⟨fun _=>rfl,hfin.continuous.comp continuous_snd,fun _=>hfin.differentiable one_ne_zero,
        (hfin.continuous_fderiv (by norm_num)).comp continuous_snd,?_,?_⟩
      · intro t z
        exact (hfin0 z).trans (mul_le_mul_of_nonneg_right (by linarith) (w1_phase_weight_slow.1 z))
      · intro t z
        exact (hfin1 z).trans (mul_le_mul_of_nonneg_right (by linarith) (w1_phase_weight_slow.1 z))
    | succ n ih =>
      rw [hFs]
      exact (hφOf (F n) ih).2.2.2
  have hφ (n : ℕ) := hφOf (F n) (hFcl n)
  have hfB (n : ℕ) := (hstep (F n) (hFcl n)).2.2.2.1
  have hfD (n : ℕ) := (hstep (F n) (hFcl n)).2.2.2.2
  have hwt (n : ℕ) (t : ℝ) (z : Phase) : w1PhaseWeight (φ n 0 (clampLE T t) z)≤2*w1PhaseWeight z :=
    w1_small_inverse_weight hT.le hT1 hR hRT hTsmall (variantRieszField α ρ χ (F n)) (φ n)
      (fun r _=>hfB n r) (hφ n).1 (clampLE T t) (abs_le.mp (abs_clampLE_le hT.le t).1) z
  refine ⟨F,φ,hF0,hFs,hFcl,fun n=>(hφ n).1,fun n=>(hφ n).2.1,fun n=>(hφ n).2.2.1,
    hfB,hfD,hwt,?_⟩
  intro n δ hδ0 hδ hnear t x
  have hb (z : Phase) : ‖F (n+2) t z-F (n+1) t z‖≤(B*3^10*2*δ)*w1PhaseWeight z := by
    rw [hFs (n+1),hFs n,Real.norm_eq_abs]
    exact w1_weighted_inverse_difference fin (hfin.differentiable one_ne_zero) B 2 δ hB (by norm_num) hδ0 hδ
      hfin1 (φ (n+1) 0 (clampLE T t)) (φ n 0 (clampLE T t)) (hwt (n+1) t) (hnear t) z
  have H' := Hdiff α ρ χ hχ hα hρ (F (n+2) t) (F (n+1) t) (2*A) (2*A)
    (B*3^10*2*δ) (by positivity) (by positivity) (by positivity)
    ((hFcl (n+2)).cont.comp (continuous_const.prodMk continuous_id))
    ((hFcl (n+1)).cont.comp (continuous_const.prodMk continuous_id))
    ((hFcl (n+2)).zero_bound t) ((hFcl (n+1)).zero_bound t) hb x
  change ‖variantRieszField α ρ χ (fun _=>F (n+2) t) 0 x-
    variantRieszField α ρ χ (fun _=>F (n+1) t) 0 x‖≤Λ*δ
  exact H'.trans_eq (by rw [hΛeq]; ring)

end RieszChaos.ProofsB
