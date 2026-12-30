module

public import RieszChaos.ProofsB.VarSup.PicardDensity
public import CoulombCutoff.Infra.VP.Characteristics
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Uniform composition and projection of timed derivatives

Adapted from the InfoData estimates for PerturbTimedCompositionJet, PerturbTimedLinearJets, PerturbUniformBracket, PerturbParamPicard.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

theorem linear_positive_jet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E→L[ℝ] F) (j : ℕ) (hj : 1≤j) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y=>L y) x‖≤‖L‖ := by
  rcases eq_or_lt_of_le hj with rfl|hlt
  · rw [norm_iteratedFDeriv_one,L.fderiv]
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    subst j
    rw [iteratedFDeriv_succ_eq_comp_right,show fderiv ℝ (fun y=>L y)=fun _=>L from funext fun _=>L.fderiv]
    simp only [Function.comp_apply,iteratedFDeriv_const_of_ne (by omega : r≠0),LinearIsometryEquiv.norm_map,Pi.zero_apply]
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro v
    simp
    positivity


section
open Set Finset
open scoped ContDiff

theorem timed_comp_jet {I E F G : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (r : ℕ) (s : Set E) (u : Set F)
    (hs : IsOpen s) (hu : IsOpen u) (f : I→E→F) (g : I→F→G)
    (hmap : ∀ t,MapsTo (f t) s u)
    (hf : ∀ t,ContDiffOn ℝ r (f t) s) (hg : ∀ t,ContDiffOn ℝ r (g t) u)
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ s))
    (hgc : ∀ j≤r,ContinuousOn (fun q : I×F=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ u)) :
    (∀ t,ContDiffOn ℝ r (g t ∘ f t) s) ∧
    ∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (g q.1 ∘ f q.1) q.2) (univ×ˢ s) := by
  classical
  refine ⟨fun t=>(hg t).comp (hf t) (hmap t),?_⟩
  have hfc0 : ContinuousOn (fun q : I×E=>f q.1 q.2) (univ×ˢ s) := by
    have h := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hfc 0 (Nat.zero_le _))
    exact h.congr fun q hq=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
  intro j hj
  have H (p : OrderedFinpartition j) :
      ContinuousOn (fun q : I×E=>p.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ p.length (g q.1) (f q.1 q.2))
        (fun i=>iteratedFDeriv ℝ (p.partSize i) (f q.1) q.2)) (univ×ˢ s) := by
    have ho : ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ p.length (g q.1) (f q.1 q.2)) (univ×ˢ s) :=
      (hgc p.length (p.length_le.trans hj)).comp (continuous_fst.continuousOn.prodMk hfc0)
        (fun q hq=>⟨hq.1,hmap q.1 hq.2⟩)
    have hi : ContinuousOn (fun q : I×E=>fun i : Fin p.length=>iteratedFDeriv ℝ (p.partSize i) (f q.1) q.2) (univ×ˢ s) :=
      continuousOn_pi.mpr (fun i=>hfc (p.partSize i) ((p.partSize_le i).trans hj))
    have hL := (p.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp_continuousOn ho
    simpa only [Function.comp_apply,OrderedFinpartition.compAlongOrderedFinpartitionL_apply] using hL.eval hi
  have hc : ContinuousOn (fun q : I×E=>∑ p : OrderedFinpartition j,p.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ p.length (g q.1) (f q.1 q.2))
      (fun i=>iteratedFDeriv ℝ (p.partSize i) (f q.1) q.2)) (univ×ˢ s) :=
    continuousOn_finsetSum _ (fun p _=>H p)
  refine hc.congr ?_
  intro q hq
  dsimp only
  rw [iteratedFDeriv_comp ((hg q.1).contDiffAt (hu.mem_nhds (hmap q.1 hq.2)))
    ((hf q.1).contDiffAt (hs.mem_nhds hq.2)) (by exact_mod_cast hj)]
  rfl

end

section
open Set
open scoped ContDiff

theorem timed_linear_jets {I E F G H : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : ℕ) (u : Set F) (hu : IsOpen u) (f : I→F→G)
    (hf : ∀ t,ContDiffOn ℝ r (f t) u)
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×F=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ u))
    (L : E→L[ℝ] F) (M : G→L[ℝ] H) (hL : ‖L‖≤1) (hM : ‖M‖≤1) :
    let s := L ⁻¹' u
    let g := fun t x=>M (f t (L x))
    (∀ t,ContDiffOn ℝ r (g t) s) ∧
    (∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ s)) ∧
    ∀ j≤r,∀ t x,x∈s→‖iteratedFDeriv ℝ j (g t) x‖≤‖iteratedFDeriv ℝ j (f t) (L x)‖ := by
  dsimp only
  let s := L ⁻¹' u
  let g := fun t x=>M (f t (L x))
  have hs : IsOpen s := hu.preimage L.continuous
  have hc (t : I) : ContDiffOn ℝ r (f t ∘ L) s :=
    (hf t).comp L.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hg (t : I) : ContDiffOn ℝ r (g t) s := M.contDiff.comp_contDiffOn (hc t)
  have he (j : ℕ) (hj : j≤r) (t : I) (x : E) (hx : x∈s) :
      iteratedFDeriv ℝ j (g t) x=M.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ j (f t) (L x)).compContinuousLinearMap (fun _ : Fin j=>L)) := by
    change iteratedFDeriv ℝ j (M ∘ (f t ∘ L)) x=_
    rw [M.iteratedFDeriv_comp_left ((hc t).contDiffAt (hs.mem_nhds hx)) (by exact_mod_cast hj)]
    rw [←iteratedFDerivWithin_of_isOpen j hs hx,L.iteratedFDerivWithin_comp_right
      (hf t) hu.uniqueDiffOn hs.uniqueDiffOn hx (by exact_mod_cast hj),iteratedFDerivWithin_of_isOpen j hu hx]
  refine ⟨hg,?_,?_⟩
  · intro j hj
    have hcomp : ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (f q.1) (L q.2)) (univ×ˢ s) :=
      (hfc j hj).comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
        (fun q hq=>⟨hq.1,hq.2⟩)
    have hcomp' := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j=>L)).continuous.comp_continuousOn hcomp
    have hcomp'' := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j=>E) G H) M).continuous.comp_continuousOn hcomp'
    exact hcomp''.congr (fun q hq=>he j hj q.1 q.2 hq.2)
  · intro j hj t x hx
    rw [he j hj t x hx]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hM).trans ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

theorem timed_add_linear_jets {I E F : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (s : Set E) (hs : IsOpen s) (f : I→E→F)
    (hf : ∀ t,ContDiffOn ℝ r (f t) s)
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ s))
    (B : E→L[ℝ] F) (hB : ‖B‖≤1) :
    let g := fun t x=> B x+f t x
    (∀ t,ContDiffOn ℝ r (g t) s) ∧
    (∀ j≤r,ContinuousOn (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ s)) ∧
    ∀ j≤r,1≤j→∀ t x,x∈s→‖iteratedFDeriv ℝ j (g t) x‖≤1+‖iteratedFDeriv ℝ j (f t) x‖ := by
  dsimp only
  have he (j : ℕ) (hj : j≤r) (t : I) (x : E) (hx : x∈s) :
      iteratedFDeriv ℝ j (fun x=>B x+f t x) x=
        iteratedFDeriv ℝ j (fun x=>B x) x+iteratedFDeriv ℝ j (f t) x :=
    iteratedFDeriv_add_apply B.contDiff.contDiffAt ((hf t).of_le (by exact_mod_cast hj) |>.contDiffAt (hs.mem_nhds hx))
  refine ⟨fun t=>B.contDiff.contDiffOn.add (hf t),?_,?_⟩
  · intro j hj
    have hC : Continuous (fun q : I×E=>iteratedFDeriv ℝ j (fun x=>B x) q.2) :=
      (B.contDiff.continuous_iteratedFDeriv (show (j:ℕ∞ω)≤∞ by simp)).comp continuous_snd
    exact (hC.continuousOn.add (hfc j hj)).congr (fun q hq=>he j hj q.1 q.2 hq.2)
  · intro j hj hj1 t x hx
    rw [he j hj t x hx]
    exact (norm_add_le _ _).trans (add_le_add ((linear_positive_jet B j hj1 x).trans hB) le_rfl)

end

section
open Set CoulombCutoff

theorem uniform_inverse_bracket {T C : ℝ} (hT : 0≤T) (hC : 0≤C) :
    ∃ B : ℝ,1≤B ∧ ∀ (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase),
      (∀ t∈Icc (-T) T,∀ x,‖E t x‖≤C) →
      IsTimeDepFlow (CoulombCutoff.vlasovField E) φ →
      ∀ t∈Icc (-T) T,∀ z,japaneseBracket z≤B*japaneseBracket (φ 0 t z) := by
  let D := 2+2*T+2*T*C+4*T^2*C
  have hD : 0≤D := by unfold D; positivity
  refine ⟨1+2*D,by linarith,?_⟩
  intro E φ hE hφ t ht z
  let y := φ 0 t z
  have hy : 1≤japaneseBracket y := (le_max_left _ _).trans (jb_norm_comparison y).1
  have hy' : ‖y‖≤japaneseBracket y := (le_max_right _ _).trans (jb_norm_comparison y).1
  have h0 : (0:ℝ)∈Icc (-T) T := ⟨by linarith,hT⟩
  have H := norm_le_vlasovRadius (γ:=fun r=>φ r t z) (g:=fun r=>E r (φ r t z).1)
    hT hC (fun r _=>hφ.deriv t z r) (fun r hr=>hE r hr _) h0 ht (le_rfl : ‖y‖≤‖y‖)
  rw [hφ.self] at H
  have hb : vlasovRadius T C ‖y‖≤D*japaneseBracket y := by
    unfold vlasovRadius D
    nlinarith [mul_le_mul_of_nonneg_left hy' (show 0≤2*T by positivity),
      mul_le_mul_of_nonneg_left hy (show 0≤2*T*C by positivity),
      mul_le_mul_of_nonneg_left hy (show 0≤4*T^2*C by positivity)]
  calc
    japaneseBracket z≤1+2*‖z‖ := (jb_norm_comparison z).2
    _≤1+2*(D*japaneseBracket y) := by linarith [H.trans hb]
    _≤(1+2*D)*japaneseBracket y := by nlinarith

end

section
open Set MeasureTheory Filter CoulombCutoff
open scoped Topology

theorem uniform_from_summable_increments {E : Type*} {F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F] (f : ℕ→E→F) (g : E→F) (u : ℕ→ℝ)
    (hu : Summable u) (hb : ∀ n x,‖f (n+1) x-f n x‖≤u n)
    (hlim : ∀ x,Tendsto (fun n=>f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop := by
  let G := fun x=>f 0 x+∑' n,(f (n+1) x-f n x)
  have hG : TendstoUniformly f G atTop := by
    have h := tendstoUniformly_tsum_nat hu hb
    rw [Metric.tendstoUniformly_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with N hN x
    have e : f N x = f 0 x+∑ n∈Finset.range N,(f (n+1) x-f n x) := by
      rw [Finset.sum_range_sub (fun n=>f n x) N]; abel
    rw [e]
    dsimp [G]
    rw [dist_add_left]
    exact hN x
  have he : G=g := funext fun x=>tendsto_nhds_unique (hG.tendsto_at x) (hlim x)
  rwa [he] at hG

end

end RieszChaos.ProofsB.VarSupPicard
