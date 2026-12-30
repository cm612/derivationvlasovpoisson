module

public import RieszChaos.ProofsB.VarSup.PicardLog
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Convergence of the Picard derivatives on open subsets

Adapted from the InfoData estimates for PerturbDerivativeInterpolation, PerturbUniformDerivativeLimit, PerturbJetLimit, PerturbThirdJetLimit, PerturbActualPicardLimit, PerturbRescaledJetExtract.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set Metric
open scoped ContDiff

theorem derivative_interpolation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E→F} {x : E} {r ε H : ℝ} (hr : 0<r) (hε : 0≤ε) (hH : 0≤H)
    (hd : ∀ y∈closedBall x r,DifferentiableAt ℝ g y)
    (hvalue : ∀ y∈closedBall x r,‖g y‖≤ε)
    (hgrad : ∀ y∈closedBall x r,‖fderiv ℝ g y-fderiv ℝ g x‖≤H*‖y-x‖) :
    ‖fderiv ℝ g x‖≤2*ε/r+H*r := by
  have hx : x∈closedBall x r := mem_closedBall_self hr.le
  let q := fun y=>g y-fderiv ℝ g x y
  have hq (y : E) (hy : y∈closedBall x r) :
      HasFDerivAt q (fderiv ℝ g y-fderiv ℝ g x) y :=
    (hd y hy).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt
  have hqb (y : E) (hy : y∈closedBall x r) : ‖fderiv ℝ q y‖≤H*r := by
    rw [(hq y hy).fderiv]
    exact (hgrad y hy).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy) hH)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v=>?_
  by_cases hv : v=0
  · subst v; simp
  have hvp : 0<‖v‖ := norm_pos_iff.mpr hv
  let w := (r/‖v‖) • v
  have hw : ‖w‖=r := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hvp),div_mul_cancel₀ _ hvp.ne']
  have hxw : x+w∈closedBall x r := by simp [Metric.mem_closedBall,dist_eq_norm,hw]
  have hrem : ‖g (x+w)-g x-fderiv ℝ g x w‖≤H*r*r := by
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy=>(hq y hy).differentiableAt) hqb hx hxw
    have he : q (x+w)-q x=g (x+w)-g x-fderiv ℝ g x w := by
      unfold q
      rw [map_add]
      abel
    rw [he,add_sub_cancel_left,hw] at h
    exact h
  have hsmall : ‖fderiv ℝ g x w‖≤2*ε+H*r*r := by
    have hdiff := norm_sub_le (g (x+w)) (g x)
    have h := norm_sub_le (g (x+w)-g x) (g (x+w)-g x-fderiv ℝ g x w)
    rw [sub_sub_cancel] at h
    linarith [hvalue _ hxw,hvalue x hx,hrem]
  unfold w at hsmall
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hvp)] at hsmall
  calc
    _ = ((r/‖v‖)*‖fderiv ℝ g x v‖)*(‖v‖/r) := by field_simp
    _ ≤ (2*ε+H*r*r)*(‖v‖/r) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by field_simp

end

section
open Set Metric Filter
open scoped Topology

theorem derivative_cauchy_on_buffered {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ→E→F) (g : E→F) (s u : Set E)
    {R H : ℝ} (hR : 0<R) (hH : 0≤H)
    (hbuf : ∀ x∈u,closedBall x R⊆s)
    (hD : ∀ n x,x∈s→DifferentiableAt ℝ (f n) x)
    (hL : ∀ n x y,x∈s→y∈s→‖fderiv ℝ (f n) y-fderiv ℝ (f n) x‖≤H*‖y-x‖)
    (hconv : TendstoUniformlyOn f g atTop s) :
    ∀ ε>0,∃ n₀ : ℕ,∀ n≥n₀,∀ m≥n₀,∀ x∈u,
      ‖fderiv ℝ (f n) x-fderiv ℝ (f m) x‖≤ε := by
  intro ε hε
  let r := min R (ε/(4*(1+H)))
  have hr : 0<r := lt_min hR (by positivity)
  have hrR : r≤R := min_le_left _ _
  have hrH : 2*H*r≤ε/2 := by
    have hh : r≤ε/(4*(1+H)) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0<4*(1+H) by positivity)).mp hh
    nlinarith [hr.le]
  have he : 0<ε*r/8 := by positivity
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hconv (ε*r/8) he)
  refine ⟨n₀,?_⟩
  intro n hn m hm x hx
  have hs : closedBall x r⊆s := (closedBall_subset_closedBall hrR).trans (hbuf x hx)
  have hxs : x∈s := hs (mem_closedBall_self hr.le)
  let q := f n-f m
  have hd (y : E) (hy : y∈closedBall x r) : DifferentiableAt ℝ q y :=
    (hD n y (hs hy)).sub (hD m y (hs hy))
  have hval (y : E) (hy : y∈closedBall x r) : ‖q y‖≤ε*r/4 := by
    have hn' := hn₀ n hn y (hs hy)
    have hm' := hn₀ m hm y (hs hy)
    rw [dist_comm,dist_eq_norm] at hn' hm'
    have hh := norm_sub_le (f n y-g y) (f m y-g y)
    rw [sub_sub_sub_cancel_right] at hh
    change ‖f n y-f m y‖≤_
    linarith
  have hgrad (y : E) (hy : y∈closedBall x r) :
      ‖fderiv ℝ q y-fderiv ℝ q x‖≤(2*H)*‖y-x‖ := by
    dsimp [q]
    rw [fderiv_sub (hD n y (hs hy)) (hD m y (hs hy)),fderiv_sub (hD n x hxs) (hD m x hxs)]
    have heq : fderiv ℝ (f n) y-fderiv ℝ (f m) y-
      (fderiv ℝ (f n) x-fderiv ℝ (f m) x)=
      (fderiv ℝ (f n) y-fderiv ℝ (f n) x)-(fderiv ℝ (f m) y-fderiv ℝ (f m) x) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hL n x y hxs (hs hy),hL m x y hxs (hs hy)])
  have Hq := derivative_interpolation hr (by positivity : 0≤ε*r/4) (by positivity : 0≤2*H)
    hd hval hgrad
  have heq : fderiv ℝ q x=fderiv ℝ (f n) x-fderiv ℝ (f m) x :=
    fderiv_sub (hD n x hxs) (hD m x hxs)
  rw [heq] at Hq
  refine Hq.trans ?_
  have he' : 2*(ε*r/4)/r=ε/2 := by field_simp [hr.ne']; ring
  rw [he']
  linarith

theorem derivative_limit_on_buffered {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ→E→F) (g : E→F) (s u : Set E) (hu : IsOpen u)
    {R H : ℝ} (hR : 0<R) (hH : 0≤H)
    (hbuf : ∀ x∈u,closedBall x R⊆s)
    (hD : ∀ n x,x∈s→DifferentiableAt ℝ (f n) x)
    (hL : ∀ n x y,x∈s→y∈s→‖fderiv ℝ (f n) y-fderiv ℝ (f n) x‖≤H*‖y-x‖)
    (hconv : TendstoUniformlyOn f g atTop s) :
    (∀ x∈u,DifferentiableAt ℝ g x) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) (fderiv ℝ g) atTop u := by
  have hC := derivative_cauchy_on_buffered f g s u hR hH hbuf hD hL hconv
  have hs : u⊆s := fun x hx=>hbuf x hx (mem_closedBall_self hR.le)
  classical
  have hc (x : E) (hx : x∈u) : CauchySeq (fun n=>fderiv ℝ (f n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [dist_eq_norm]
    exact (hN n hn m hm x hx).trans_lt (by linarith)
  choose G hG using fun x : u=>cauchySeq_tendsto_of_complete (hc x x.property)
  let d := fun x : E=>if hx : x∈u then G ⟨x,hx⟩ else 0
  have hlim (x : E) (hx : x∈u) : Tendsto (fun n=>fderiv ℝ (f n) x) atTop (𝓝 (d x)) := by
    simpa [d,hx] using hG ⟨x,hx⟩
  have hunif : TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) d atTop u := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hh : ‖fderiv ℝ (f n) x-d x‖≤ε/2 := by
      apply le_of_tendsto ((tendsto_const_nhds.sub (hlim x hx)).norm)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact hN n hn m hm x hx
    rw [dist_comm,dist_eq_norm]
    exact hh.trans_lt (by linarith)
  have hd (x : E) (hx : x∈u) : HasFDerivAt g (d x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hu hunif (fun n y hy=>(hD n y (hs hy)).hasFDerivAt)
      (fun y hy=>hconv.tendsto_at (hs hy)) hx
  refine ⟨fun x hx=>(hd x hx).differentiableAt,?_⟩
  exact hunif.congr_right (fun x hx=>(hd x hx).fderiv.symm)

end

section
open Set Metric Filter
open scoped Topology ContDiff

theorem iterated_jet_limit_step {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (f : ℕ→E→F) (g : E→F) (s u : Set E) (hs : IsOpen s) (hc : Convex ℝ s)
    (hu : IsOpen u) {R H : ℝ} (hR : 0<R) (hH : 0≤H)
    (hbuf : ∀ x∈u,closedBall x R⊆s)
    (hreg : ∀ n,ContDiffOn ℝ ((k+2:ℕ):ℕ∞) (f n) s)
    (hbd : ∀ n x,x∈s→‖iteratedFDeriv ℝ (k+2) (f n) x‖≤H)
    (hconv : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (f n))
      (iteratedFDeriv ℝ k g) atTop s) :
    (∀ x∈u,DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x) ∧
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ (k+1) (f n))
        (iteratedFDeriv ℝ (k+1) g) atTop u := by
  have hD (n : ℕ) (x : E) (hx : x∈s) : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f n)) x :=
    (((hreg n).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast (show k<k+2 by omega)))
  have hD' (n : ℕ) (x : E) (hx : x∈s) : DifferentiableAt ℝ (iteratedFDeriv ℝ (k+1) (f n)) x :=
    (((hreg n).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast (show k+1<k+2 by omega)))
  have hL (n : ℕ) (x y : E) (hx : x∈s) (hy : y∈s) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k (f n)) y-fderiv ℝ (iteratedFDeriv ℝ k (f n)) x‖≤H*‖y-x‖ := by
    simp only [fderiv_iteratedFDeriv,Function.comp_apply,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map]
    exact hc.norm_image_sub_le_of_norm_fderiv_le (hD' n) (fun z hz=>by rw [norm_fderiv_iteratedFDeriv]; exact hbd n z hz) hx hy
  obtain ⟨hd,hlim⟩ := derivative_limit_on_buffered
    (fun n=>iteratedFDeriv ℝ k (f n)) (iteratedFDeriv ℝ k g) s u hu hR hH hbuf hD hL hconv
  refine ⟨hd,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn x hx
  have hh := hn x hx
  simpa only [fderiv_iteratedFDeriv,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh

end

section
open Set Metric Filter
open scoped Topology ContDiff

theorem third_jet_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ→E→F) (g : E→F) (s : ℕ→Set E) (hs : Antitone s)
    (ho : ∀ j,IsOpen (s j)) (hc : ∀ j,Convex ℝ (s j))
    (R : ℝ) (hR : 0<R) (hbuf : ∀ j x,x∈s (j+1)→closedBall x R⊆s j)
    (K : ℝ) (hK : 1≤K)
    (hreg : ∀ n,ContDiffOn ℝ 4 (f n) (s 0))
    (hbd : ∀ j : ℕ,1≤j→j≤4→∀ n x,x∈s 0→‖iteratedFDeriv ℝ j (f n) x‖≤K^j)
    (hconv : TendstoUniformlyOn f g atTop (s 0)) :
    ContDiffOn ℝ 3 g (s 3) ∧
      ∀ j : ℕ,1≤j→j≤3→∀ x∈s 3,‖iteratedFDeriv ℝ j g x‖≤K^j := by
  have hconv₀ : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 0 (f n)) (iteratedFDeriv ℝ 0 g) atTop (s 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with n hn x hx
    have hh := hn x hx
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh
  have hconvj : ∀ j : ℕ,j≤3→TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n)) (iteratedFDeriv ℝ j g) atTop (s j) := by
    intro j
    induction j with
    | zero => intro _; exact hconv₀
    | succ j ih =>
      intro hj
      have hreg' (n : ℕ) : ContDiffOn ℝ ((j+2:ℕ):ℕ∞) (f n) (s j) :=
        ((hreg n).mono (hs (Nat.zero_le j))).of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show j+2≤4 by omega)))
      exact (iterated_jet_limit_step j f g (s j) (s (j+1)) (ho j) (hc j) (ho (j+1))
        hR (pow_nonneg (by linarith) _) (hbuf j) hreg'
        (fun n x hx=>hbd (j+2) (by omega) (by omega) n x (hs (Nat.zero_le j) hx)) (ih (by omega))).2
  have hDj (j : ℕ) (hj : j<3) : ∀ x∈s 3,DifferentiableAt ℝ (iteratedFDeriv ℝ j g) x := by
    have hreg' (n : ℕ) : ContDiffOn ℝ ((j+2:ℕ):ℕ∞) (f n) (s j) :=
      ((hreg n).mono (hs (Nat.zero_le j))).of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show j+2≤4 by omega)))
    have hd := (iterated_jet_limit_step j f g (s j) (s (j+1)) (ho j) (hc j) (ho (j+1))
      hR (pow_nonneg (by linarith) _) (hbuf j) hreg'
      (fun n x hx=>hbd (j+2) (by omega) (by omega) n x (hs (Nat.zero_le j) hx))
      (hconvj j (by omega))).1
    exact fun x hx=>hd x (hs (show j+1≤3 by omega) hx)
  have hconv3 (j : ℕ) (hj : j≤3) : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n))
      (iteratedFDeriv ℝ j g) atTop (s 3) := (hconvj j hj).mono (hs hj)
  have hCj (j : ℕ) (hj : j≤3) : ContinuousOn (iteratedFDeriv ℝ j g) (s 3) := by
    apply (hconv3 j hj).continuousOn
    refine Frequently.of_forall fun n=>?_
    have hreg' := (hreg n).mono (hs (show 0≤3 by omega))
    exact (hreg'.continuousOn_iteratedFDerivWithin (by exact_mod_cast (show j≤4 by omega))
      (ho 3).uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen j (ho 3)).symm
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn (ho 3).uniqueDiffOn).2 ⟨?_,?_⟩,?_⟩
  · intro j hj
    exact (hCj j hj).congr (iteratedFDerivWithin_of_isOpen j (ho 3))
  · intro j hj
    have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ j g) (s 3) := fun x hx=>(hDj j hj x hx).differentiableWithinAt
    exact hd.congr (iteratedFDerivWithin_of_isOpen j (ho 3))
  · intro j hj hj3 x hx
    apply le_of_tendsto (((hconv3 j hj3).tendsto_at hx).norm)
    exact Eventually.of_forall fun n=>hbd j hj (by omega) n x (hs (show 0≤3 by omega) hx)

end

section
open Set Metric Filter
open scoped Topology ContDiff

theorem actual_picard_limit (ell : ℕ) (a δ K : ℝ) (ha : 0<a) (hK : 1≤K)
    (φn : ParameterSpace ell→ℕ→ℝ→ℝ→Phase→Phase)
    (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
    (hconv : TendstoUniformly (fun n (p : (ReserveBox a ell 0)×ℝ×Phase)=>
          φn p.1 n 0 (CoulombCutoff.clampLE δ p.2.1) p.2.2)
          (fun p=>φ p.1 0 (CoulombCutoff.clampLE δ p.2.1) p.2.2) atTop)
    (hreg : ∀ n t z,ContDiffOn ℝ 4 (fun η=>φn η n 0 (CoulombCutoff.clampLE δ t) z) (ReserveBox a ell 0))
    (hbd : ∀ j : ℕ,1≤j→j≤4→∀ n t z η,η∈ReserveBox a ell 0→
      ‖iteratedFDeriv ℝ j (fun ξ=>φn ξ n 0 (CoulombCutoff.clampLE δ t) z) η‖≤K^j) :
    ∀ t z,(ContDiffOn ℝ 3 (fun η=>φ η 0 (CoulombCutoff.clampLE δ t) z) (doubledParameterBox a ell)) ∧
      ∀ j : ℕ,1≤j→j≤3→∀ η∈doubledParameterBox a ell,
        ‖iteratedFDerivWithin ℝ j (fun ξ=>φ ξ 0 (CoulombCutoff.clampLE δ t) z)
          (doubledParameterBox a ell) η‖≤K^j := by
  intro t z
  have hconv' : TendstoUniformlyOn (fun n η=>φn η n 0 (CoulombCutoff.clampLE δ t) z)
      (fun η=>φ η 0 (CoulombCutoff.clampLE δ t) z) atTop (ReserveBox a ell 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with n hn η hη
    exact hn (⟨η,hη⟩,t,z)
  obtain ⟨hc,hb⟩ := third_jet_limit (fun n η=>φn η n 0 (CoulombCutoff.clampLE δ t) z)
    (fun η=>φ η 0 (CoulombCutoff.clampLE δ t) z) (ReserveBox a ell)
    (reserve_antitone ha ell) (reserve_open a ell) (reserve_convex a ell) a ha
    (fun j x hx=>reserve_buffer ha ell j x hx) K hK (fun n=>hreg n t z)
    (fun j hj hj4 n x hx=>hbd j hj hj4 n t z x hx) hconv'
  have hsub := doubled_subset_reserve ha ell
  refine ⟨hc.mono hsub,?_⟩
  intro j hj hj3 η hη
  have hD := (hc.contDiffAt ((reserve_open a ell 3).mem_nhds (hsub hη)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (doubled_uniqueDiff ha ell) (hD.of_le (by exact_mod_cast hj3)) hη]
  exact hb j hj hj3 η (hsub hη)

end

section
open Set Finset
open scoped ContDiff

theorem rescaled_jet_extract (m ell : ℕ) (hm : 1≤m) (a K : ℝ) (hK : 1≤K)
    (g : ParameterSpace ell×Phase→ParameterSpace ell×Phase)
    (hg : ContDiffOn ℝ 4 g ((jointParamScale m ell) ⁻¹' ReserveBox a ell 0))
    (hb : ∀ j : ℕ,1≤j→j≤4→∀ q∈((jointParamScale m ell) ⁻¹' ReserveBox a ell 0),
      ‖iteratedFDeriv ℝ j g q‖≤K^j) :
    ∀ z,(ContDiffOn ℝ 4 (fun η : ParameterSpace ell=>(g (((m:ℝ)^9) • η,z)).2) (ReserveBox a ell 0)) ∧
      ∀ j : ℕ,1≤j→j≤4→∀ η∈ReserveBox a ell 0,‖iteratedFDeriv ℝ j
        (fun ξ : ParameterSpace ell=>(g (((m:ℝ)^9) • ξ,z)).2) η‖≤(K*(m:ℝ)^9)^j := by
  let P := ParameterSpace ell
  let V := P×Phase
  let S := jointParamScale m ell
  let U := S ⁻¹' ReserveBox a ell 0
  let R := ReserveBox a ell 0
  let c := (m:ℝ)^9
  have hc : 0<c := pow_pos (by exact_mod_cast (show 0<m by omega)) _
  have hU : IsOpen U := (reserve_open a ell 0).preimage S.continuous
  have hR : IsOpen R := reserve_open a ell 0
  intro z
  let L : P→L[ℝ] V := c • ContinuousLinearMap.inl ℝ P Phase
  let b : V := (0,z)
  let M : V→L[ℝ] Phase := ContinuousLinearMap.snd ℝ P Phase
  let f := fun q : V=>g (b+q)
  have hLq (q : P) : L q=(c • q,(0:Phase)) := by
    simp only [L]
    change c • (q,(0:Phase))=(c • q,0)
    rw [Prod.smul_def,smul_zero]
  have hL : ‖L‖≤c := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro q
    rw [hLq]
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  have he (q : P) : b+L q=(c • q,z) := by
    rw [hLq]
    change ((0:P),z)+(c • q,(0:Phase))=_
    simp
  have hSL (q : P) : S (b+L q)=q := by
    rw [he]
    change c⁻¹ • (c • q)=q
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hpre : L ⁻¹' ((fun q : V=>b+q) ⁻¹' U)=R := by
    ext q
    change S (b+L q)∈R ↔ q∈R
    rw [hSL]
  let U' := (fun q : V=>b+q) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hf : ContDiffOn ℝ 4 f U' := hg.comp (contDiff_const.add contDiff_id).contDiffOn
    (mapsTo_preimage _ _)
  have hcomp : ContDiffOn ℝ 4 (f ∘ L) R := hf.comp L.contDiff.contDiffOn (hpre ▸ mapsTo_preimage L U')
  have heq : (fun η : P=>(g (c • η,z)).2)=M ∘ (f ∘ L) := by funext q; change _=(g (b+L q)).2; rw [he]
  refine ⟨heq.symm ▸ M.contDiff.comp_contDiffOn hcomp,?_⟩
  intro j hj hj4 η hη
  have hη' : L η∈U' := by rw [←Set.mem_preimage,hpre]; exact hη
  have hη'' : b+L η∈U := hη'
  rw [heq,M.iteratedFDeriv_comp_left (hcomp.contDiffAt (hR.mem_nhds hη)) (by exact_mod_cast hj4)]
  rw [←iteratedFDerivWithin_of_isOpen j hR hη,←hpre,
    L.iteratedFDerivWithin_comp_right hf hU'.uniqueDiffOn (hpre ▸ hR.uniqueDiffOn) hη' (by exact_mod_cast hj4),
    iteratedFDerivWithin_of_isOpen j hU' hη']
  unfold f
  rw [iteratedFDeriv_comp_add_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin, mul_pow]
  exact mul_le_mul (hb j hj hj4 _ hη'') (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity)

end

end RieszChaos.ProofsB.VarSupPicard
