module

public import RieszChaos.ProofsB.VarSup.PicardLimit
public import RieszChaos.ProofsB.VarSup.PicardLinear

/-! # Pass joint phase derivatives to the limit

Adapted from the InfoData estimates for VariantTimedDerivativeLimit, VariantTimedJetLimit, VariantTransportJets.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set Metric Filter
open scoped Topology

theorem timed_derivative_limit {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ→I→E→F) (g : I→E→F) {H : ℝ} (hH : 0≤H)
    (hD : ∀ n t x,DifferentiableAt ℝ (f n t) x)
    (hL : ∀ n t x y,‖fderiv ℝ (f n t) y-fderiv ℝ (f n t) x‖≤H*‖y-x‖)
    (hconv : TendstoUniformly (fun n (q : I×E)=>f n q.1 q.2) (fun q=>g q.1 q.2) atTop) :
    (∀ t,Differentiable ℝ (g t)) ∧
    TendstoUniformly (fun n (q : I×E)=>fderiv ℝ (f n q.1) q.2)
      (fun q=>fderiv ℝ (g q.1) q.2) atTop := by
  have hC (ε : ℝ) (hε : 0<ε) : ∃ n₀ : ℕ,∀ n≥n₀,∀ m≥n₀,∀ t x,
      ‖fderiv ℝ (f n t) x-fderiv ℝ (f m t) x‖≤ε := by
    let r := ε/(4*(1+H))
    have hr : 0<r := by unfold r; positivity
    have hrH : 2*H*r≤ε/2 := by
      unfold r
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (show 0<4*(1+H) by positivity)).mpr
      nlinarith [mul_nonneg hH hε.le]
    have he : 0<ε*r/8 := by positivity
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hconv (ε*r/8) he)
    refine ⟨n₀,?_⟩
    intro n hn m hm t x
    let q := f n t-f m t
    have hd (y : E) (hy : y∈closedBall x r) : DifferentiableAt ℝ q y :=
      (hD n t y).sub (hD m t y)
    have hval (y : E) (hy : y∈closedBall x r) : ‖q y‖≤ε*r/4 := by
      have hn' := hn₀ n hn (t,y)
      have hm' := hn₀ m hm (t,y)
      rw [dist_comm,dist_eq_norm] at hn' hm'
      have hh := norm_sub_le (f n t y-g t y) (f m t y-g t y)
      rw [sub_sub_sub_cancel_right] at hh
      change ‖f n t y-f m t y‖≤_
      linarith
    have hgrad (y : E) (hy : y∈closedBall x r) :
        ‖fderiv ℝ q y-fderiv ℝ q x‖≤(2*H)*‖y-x‖ := by
      dsimp [q]
      rw [fderiv_sub (hD n t y) (hD m t y),fderiv_sub (hD n t x) (hD m t x)]
      have heq : fderiv ℝ (f n t) y-fderiv ℝ (f m t) y-
        (fderiv ℝ (f n t) x-fderiv ℝ (f m t) x)=
        (fderiv ℝ (f n t) y-fderiv ℝ (f n t) x)-(fderiv ℝ (f m t) y-fderiv ℝ (f m t) x) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hL n t x y,hL m t x y])
    have Hq := derivative_interpolation hr (by positivity : 0≤ε*r/4) (by positivity : 0≤2*H) hd hval hgrad
    have heq : fderiv ℝ q x=fderiv ℝ (f n t) x-fderiv ℝ (f m t) x :=
      fderiv_sub (hD n t x) (hD m t x)
    rw [heq] at Hq
    refine Hq.trans ?_
    have he' : 2*(ε*r/4)/r=ε/2 := by field_simp [hr.ne']; ring
    rw [he']
    linarith
  classical
  have hc (t : I) (x : E) : CauchySeq (fun n=>fderiv ℝ (f n t) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [dist_eq_norm]
    exact (hN n hn m hm t x).trans_lt (by linarith)
  choose D hDl using fun t x=>cauchySeq_tendsto_of_complete (hc t x)
  have hunif : TendstoUniformly (fun n (q : I×E)=>fderiv ℝ (f n q.1) q.2) (fun q=>D q.1 q.2) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn q
    have hh : ‖fderiv ℝ (f n q.1) q.2-D q.1 q.2‖≤ε/2 := by
      apply le_of_tendsto ((tendsto_const_nhds.sub (hDl q.1 q.2)).norm)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact hN n hn m hm q.1 q.2
    rw [dist_comm,dist_eq_norm]
    exact hh.trans_lt (by linarith)
  have hdg (t : I) (x : E) : HasFDerivAt (g t) (D t x) x := by
    have hslice : TendstoUniformlyOn (fun n=>fderiv ℝ (f n t)) (D t) atTop univ := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn x _
      exact hn (t,x)
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_univ hslice (fun n y _=>(hD n t y).hasFDerivAt)
      (fun y _=>hconv.tendsto_at (t,y)) (mem_univ x)
  refine ⟨fun t x=>(hdg t x).differentiableAt,?_⟩
  have he : (fun q : I×E=>D q.1 q.2)=(fun q=>fderiv ℝ (g q.1) q.2) :=
    funext fun q=>(hdg q.1 q.2).fderiv.symm
  rwa [he] at hunif

end

section
open Set Filter Metric
open scoped Topology ContDiff

theorem timed_finite_jet_limit {I E F : Type*} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (f : ℕ→I→E→F) (g : I→E→F)
    (K : ℝ) (hK : 1≤K)
    (hreg : ∀ n t,ContDiff ℝ (m+1:ℕ) (f n t))
    (hc : ∀ n j,j≤m+1→Continuous (fun q : I×E=>iteratedFDeriv ℝ j (f n q.1) q.2))
    (hb : ∀ j : ℕ,1≤j→j≤m+1→∀ n t x,‖iteratedFDeriv ℝ j (f n t) x‖≤K^j)
    (hconv : TendstoUniformly (fun n (q : I×E)=>f n q.1 q.2) (fun q=>g q.1 q.2) atTop) :
    (∀ t,ContDiff ℝ m (g t)) ∧
    (∀ j≤m,Continuous (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2)) ∧
    (∀ j : ℕ,1≤j→j≤m→∀ t x,‖iteratedFDeriv ℝ j (g t) x‖≤K^j) ∧
    ∀ j≤m,TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ j (f n q.1) q.2)
      (fun q=>iteratedFDeriv ℝ j (g q.1) q.2) atTop := by
  have hstep (k : ℕ) (hk : k<m)
      (hconv' : TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ k (f n q.1) q.2)
        (fun q=>iteratedFDeriv ℝ k (g q.1) q.2) atTop) :
      (∀ t,Differentiable ℝ (iteratedFDeriv ℝ k (g t))) ∧
      TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ (k+1) (f n q.1) q.2)
        (fun q=>iteratedFDeriv ℝ (k+1) (g q.1) q.2) atTop := by
    have hD (n : ℕ) (t : I) (x : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f n t)) x :=
      (hreg n t).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast (show k<m+1 by omega))
    have hD' (n : ℕ) (t : I) (x : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ (k+1) (f n t)) x :=
      (hreg n t).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast (show k+1<m+1 by omega))
    have hL (n : ℕ) (t : I) (x y : E) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k (f n t)) y-fderiv ℝ (iteratedFDeriv ℝ k (f n t)) x‖≤K^(k+2)*‖y-x‖ := by
      simp only [fderiv_iteratedFDeriv,Function.comp_apply,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _=>hD' n t z)
        (fun z _=>by rw [norm_fderiv_iteratedFDeriv]; exact hb (k+2) (by omega) (by omega) n t z) (mem_univ _) (mem_univ _)
    obtain ⟨hd,hlim⟩ := timed_derivative_limit (fun n t=>iteratedFDeriv ℝ k (f n t))
      (fun t=>iteratedFDeriv ℝ k (g t)) (pow_nonneg (by linarith) _) hD hL hconv'
    refine ⟨hd,?_⟩
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε] with n hn q
    have hh := hn q
    simpa only [fderiv_iteratedFDeriv,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh
  have hconvj : ∀ j≤m,TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ j (f n q.1) q.2)
      (fun q=>iteratedFDeriv ℝ j (g q.1) q.2) atTop := by
    intro j
    induction j with
    | zero =>
      intro _
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with n hn q
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hn q
    | succ j ih =>
      intro hj
      exact (hstep j (by omega) (ih (by omega))).2
  have hCj (j : ℕ) (hj : j≤m) : Continuous (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2) :=
    (hconvj j hj).continuous (Frequently.of_forall fun n=>hc n j (by omega))
  refine ⟨?_,hCj,?_,hconvj⟩
  · intro t
    apply contDiffOn_univ.mp
    refine (contDiffOn_nat_iff_continuousOn_differentiableOn uniqueDiffOn_univ).2 ⟨?_,?_⟩
    · intro j hj
      exact ((hCj j hj).comp (continuous_const.prodMk continuous_id)).continuousOn.congr
        (fun x _=>congrFun iteratedFDerivWithin_univ x)
    · intro j hj
      exact ((hstep j hj (hconvj j hj.le)).1 t).differentiableOn.congr
        (fun x _=>congrFun iteratedFDerivWithin_univ x)
  · intro j hj hjm t x
    apply le_of_tendsto (((hconvj j hjm).tendsto_at (t,x)).norm)
    exact Eventually.of_forall fun n=>hb j hj (by omega) n t x

end

section
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

theorem uncut_transport_jets (M : ℕ) (g : Phase→ℝ) (hreg : ContDiff ℝ M g)
    (ψ : ℝ→Phase→Phase) (hψ : ∀ t,ContDiff ℝ M (ψ t))
    (hc : ∀ j≤M,Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (ψ p.1) p.2))
    (D B : ℝ) (hD : 1≤D) (hB : 1≤B)
    (hb : ∀ j : ℕ,1≤j→j≤M→∀ t z,‖iteratedFDeriv ℝ j (ψ t) z‖≤D^j)
    (hcmp : ∀ t z,japaneseBracket z≤B*japaneseBracket (ψ t z)) :
    (∀ t,ContDiff ℝ M (g ∘ ψ t)) ∧
    (∀ j≤M,Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (g ∘ ψ p.1) p.2)) ∧
    ∀ j≤M,∀ k : ℕ,∀ A : ℝ,0≤A→
      (∀ i≤j,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ i g z‖≤A)→
      ∀ t z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (g ∘ ψ t) z‖≤B^k*((j.factorial:ℝ)*A*D^j) := by
  refine ⟨fun t=>hreg.comp (hψ t),?_,?_⟩
  · intro j hj
    have H := timed_comp_jet M (univ : Set Phase) (univ : Set Phase) isOpen_univ isOpen_univ
      ψ (fun _=>g) (fun _=>mapsTo_univ _ _) (fun t=>(hψ t).contDiffOn) (fun _=>hreg.contDiffOn)
      (fun i hi=>(hc i hi).continuousOn)
      (fun i hi=>((hreg.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp continuous_snd).continuousOn)
    simpa only [univ_prod_univ,continuousOn_univ] using H.2 j hj
  · intro j hj k A hA hA' t z
    have hcomp := norm_iteratedFDeriv_comp_le hreg (hψ t) (by exact_mod_cast hj) z
      (C:=A/(japaneseBracket (ψ t z))^k) (D:=D)
      (fun i hi=>by
        apply (le_div_iff₀ (pow_pos (japaneseBracket_pos _) k)).2
        rw [mul_comm]; exact hA' i hi _)
      (fun i hi1 hi=>hb i hi1 (hi.trans hj) t z)
    have hW : japaneseBracket z^k≤B^k*(japaneseBracket (ψ t z))^k := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos z).le (hcmp t z) _
    calc
      _≤japaneseBracket z^k*((j.factorial:ℝ)*(A/(japaneseBracket (ψ t z))^k)*D^j) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg (japaneseBracket_pos z).le k)
      _≤B^k*(japaneseBracket (ψ t z))^k*((j.factorial:ℝ)*(A/(japaneseBracket (ψ t z))^k)*D^j) :=
        mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hA (pow_nonneg (japaneseBracket_pos _).le k))) (pow_nonneg (zero_le_one.trans hD) j))
      _=_ := by field_simp [(japaneseBracket_pos (ψ t z)).ne']

end

end RieszChaos.ProofsB.VarSupPicard
