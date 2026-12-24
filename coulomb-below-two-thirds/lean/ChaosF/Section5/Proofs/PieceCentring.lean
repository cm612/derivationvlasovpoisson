module
public import ChaosF.Section5.Proofs.VisitWeightMain
public import RepulsiveChaos.Likelihood.PrimitiveProof

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter RepulsiveChaos
open scoped ENNReal

/-- Jointly continuous clamped weighted lag integrand on the whole
phase-pair/time product, using the actual reference flow on the slab. -/
lemma piece_lag_integrand_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 ≤ τ)
    (ht : t ∈ paddedWindow T pad) (hwin : ∀ u ∈ Icc 0 τ,t+u ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKc : Continuous K) (hKodd : ∀ x,K (-x) = -K x)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x,‖K x‖ ≤ M)
    (w : ℝ → ℝ) (hw : Continuous w) :
    Continuous (fun p : (Phase×Phase)×ℝ =>
      w (tpClamp τ p.2) * centredScore f K (t+tpClamp τ p.2)
        (φ (t+tpClamp τ p.2) t p.1.1) (φ (t+tpClamp τ p.2) t p.1.2)) := by
  have hcl : ∀ u,t+tpClamp τ u ∈ paddedWindow T pad :=
    fun u => hwin _ (tpClamp_mem hτ u)
  have hphi1 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp τ q.2) t q.1.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp τ q.2, t, q.1.1))
      hφ.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk (continuous_fst.comp continuous_fst))).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hphi2 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp τ q.2) t q.1.2) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp τ q.2, t, q.1.2))
      hφ.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_fst))).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hJ : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      centredScore f K (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1.1)
        (φ (t + tpClamp τ q.2) t q.1.2)) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredScore f K r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ =>
        (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t q.1.1, φ (t + tpClamp τ q.2) t q.1.2))
      (tp_centredScore_jointCont hf hKc hKodd hM hM0)
      (ContinuousOn.prodMk
        (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd))).continuousOn)
        (ContinuousOn.prodMk hphi1 hphi2))
      (fun q _ => ⟨hcl q.2, Set.mem_univ _, Set.mem_univ _⟩)
  have hFc : Continuous (fun q : (Phase × Phase) × ℝ => w (tpClamp τ q.2) *
      centredScore f K (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1.1)
        (φ (t + tpClamp τ q.2) t q.1.2)) := by
    have h := ((hw.comp ((tpClamp_continuous τ).comp continuous_snd)).continuousOn).mul hJ
    exact continuousOn_univ.mp h
  exact hFc

/-- Bounded score gives a uniform pointwise bound for centring; this is
used only as an integrable domination, not as a sharp shell estimate. -/
lemma piece_centred_bounded {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x,K (-x) = -K x)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x,‖K x‖ ≤ M)
    (x y : Phase) : ‖centredScore f K s x y‖ ≤ 4*C*M := by
  have hC := hf.C_pos.le
  have hx := (score_E_bounds hf hs x).1
  have hy := (score_E_bounds hf hs y).1
  have hpair : ‖pairScore f K s x y‖ ≤ 2*C*M := by
    unfold pairScore
    apply (norm_inner_le_norm _ _).trans
    have hdiff : ‖score f s x-score f s y‖ ≤ 2*C := (norm_sub_le _ _).trans (by linarith)
    exact mul_le_mul hdiff (hM _) (norm_nonneg _) (by positivity)
  have h1 : ‖inner ℝ (score f s x) (forceMean K f s x.1)‖ ≤ C*M :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hx (forceMean_norm_le hf hs K M hM _) (norm_nonneg _) hC)
  have h2 : ‖inner ℝ (score f s y) (forceMean K f s y.1)‖ ≤ C*M :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hy (forceMean_norm_le hf hs K M hM _) (norm_nonneg _) hC)
  rw [centred_eq hf hs K hKm hKodd M hM]
  calc
    _ ≤ ‖pairScore f K s x y-inner ℝ (score f s x) (forceMean K f s x.1)‖+
        ‖inner ℝ (score f s y) (forceMean K f s y.1)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [norm_sub_le (pairScore f K s x y) (inner ℝ (score f s x) (forceMean K f s x.1))]

/-- Measurability, symmetry and exact centring on an arbitrary subinterval
of the averaging slab, for bounded continuous odd kernels and weights. -/
theorem piece_lag_centring {E : Env} {pad C c t τ : ℝ} (hE : E.Good pad C c)
    (ht : t ∈ Icc 0 E.T) (hτ : 0 ≤ τ) (hτpad : τ ≤ pad/2)
    (K : Pos → Pos) (hKc : Continuous K) (hKodd : ∀ x,K (-x) = -K x)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x,‖K x‖ ≤ M)
    (v₀ v : ℝ) (hv₀ : 0 ≤ v₀) (hv : v₀ ≤ v) (hvτ : v ≤ τ)
    (w : ℝ → ℝ) (hw : Continuous w) (W : ℝ) (hW : 0 ≤ W)
    (hWb : ∀ u ∈ Icc 0 τ, ‖w u‖ ≤ W) (q : ℝ) :
    let P := fun z z' : Phase => q*∫ u in v₀..v,
      w u*centredScore E.f K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')
    Measurable (Function.uncurry P) ∧ (∀ z z', P z z'=P z' z) ∧
      ∀ z, (∫ z',P z z' ∂markLaw E.f t)=0 := by
  have hpad := hE.data.pad_pos
  have htW : t ∈ paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hwin (u : ℝ) (hu : u ∈ Icc 0 τ) : t+u ∈ paddedWindow E.T pad :=
    ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  let J := Icc v₀ v
  let ν := volume.restrict J
  let μ := markLaw E.f t
  letI : IsFiniteMeasure ν := visit_restrict_finite v₀ v
  letI : IsProbabilityMeasure μ := (markLaw_facts hE.data.toRepulsive t htW).1
  let G := fun p : (Phase×Phase)×ℝ =>
    w (tpClamp τ p.2)*centredScore E.f K (t+tpClamp τ p.2)
      (E.φ (t+tpClamp τ p.2) t p.1.1) (E.φ (t+tpClamp τ p.2) t p.1.2)
  have hGc : Continuous G := piece_lag_integrand_cont hE.data.toRepulsive hE.flow hτ htW hwin K hKc hKodd M hM0 hM w hw
  let P₀ := fun z z' : Phase => q*∫ u,G ((z,z'),u) ∂ν
  have hP : Measurable (Function.uncurry P₀) :=
    measurable_const.mul (hGc.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  have he (z z' : Phase) : q*∫ u in v₀..v,
      w u*centredScore E.f K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z') = P₀ z z' := by
    rw [intervalIntegral.integral_of_le hv,← integral_Icc_eq_integral_Ioc]
    unfold P₀ ν
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hu' : u ∈ Icc 0 τ := ⟨hv₀.trans hu.1,hu.2.trans hvτ⟩
    simp only [G,tpClamp_of_mem hu']
  have hfun : (fun z z' : Phase => q*∫ u in v₀..v,
      w u*centredScore E.f K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')) = P₀ := by
    funext z z'; exact he z z'
  dsimp only
  rw [hfun]
  refine ⟨hP,?_,?_⟩
  · intro z z'
    rw [he,he]
    unfold P₀
    congr 1
    apply integral_congr_ae
    filter_upwards [] with u
    dsimp only [G]
    rw [tp_centredScore_symm hE.data.toRepulsive hKodd (hwin _ (tpClamp_mem hτ u))]
  · intro z
    let g := fun z' u => G ((z,z'),u)
    have hgm : Measurable (Function.uncurry g) :=
      hGc.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hgI : Integrable (Function.uncurry g) (μ.prod ν) := by
      refine (integrable_const (c:=W*(4*C*M)) (μ:=μ.prod ν)).mono' hgm.aestronglyMeasurable ?_
      filter_upwards [] with p
      have hu := tpClamp_mem hτ p.2
      unfold g Function.uncurry G
      rw [norm_mul]
      exact mul_le_mul (hWb _ hu) (piece_centred_bounded hE.data.toRepulsive (hwin _ hu) K hKc.measurable hKodd M hM0 hM _ _)
        (norm_nonneg _) hW
    have hz (u : ℝ) : ∫ z',g z' u ∂μ=0 := by
      let s := tpClamp τ u
      have hs := tpClamp_mem hτ u
      have hsW : t+s ∈ Icc (-pad/2) (E.T+pad/2) :=
        ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
      have htW' : t ∈ Ioo (-pad/2) (E.T+pad/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      obtain ⟨_,hmap⟩ := ChaosF.Proofs.sp_flow_push E.T pad C c E.f hE.data E.φ hE.flow hpad hE.data.T_pos (t+s) hsW t htW'
      change (markLaw E.f t).map (E.φ (t+s) t) = markLaw E.f (t+s) at hmap
      dsimp only [g,G]
      rw [integral_const_mul,tp_centred_transport_zero hE.data.toRepulsive hKc hKodd hM0 hM hE.flow htW (hwin s hs) hmap, mul_zero]
    simp_rw [he]
    unfold P₀
    rw [integral_const_mul]
    change q*(∫ z',∫ u,g z' u ∂ν ∂μ)=0
    rw [integral_integral_swap hgI]
    simp only [hz,integral_zero,mul_zero]

/-- The frozen shell primitive's three exact zeroth-order structural facts. -/
theorem piece_centring_proof (T pad C c : ℝ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad C c → E.T=T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ K : Pos → Pos, Continuous K → (∀ x,K (-x) = -K x) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) → ∀ t ∈ Icc 0 T, ∀ v₀ v : ℝ,
      0 ≤ v₀ → v₀ ≤ v → v ≤ scTau N →
      let P := fun z z' : Phase => charge N*∫ u in v₀..v,
        (1-u/scTau N)*centredScore E.f K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')
      Measurable (Function.uncurry P) ∧ (∀ z z', P z z'=P z' z) ∧
        ∀ z, (∫ z',P z z' ∂markLaw E.f t)=0 := by
  by_cases hp : 0 < pad
  · obtain ⟨N₀,hN₀⟩ := visit_tau_small (pad/2) (by positivity)
    refine ⟨N₀,?_⟩
    intro E hE hT N hN h2 K hKc hKodd hKb t ht v₀ v hv₀ hv hvτ
    obtain ⟨M,hM0,hM⟩ := hKb
    have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    apply piece_lag_centring hE (by rwa [hT]) hτ.le (hN₀ N hN) K hKc hKodd M hM0 hM v₀ v hv₀ hv hvτ
      (fun u=>1-u/scTau N) (by fun_prop) 1 zero_le_one (fun u hu=>?_) (charge N)
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · linarith [div_nonneg hu.1 hτ.le]
    · exact sub_nonneg.mpr ((div_le_iff₀ hτ).mpr (by simpa using hu.2))
  · exact ⟨0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.Proofs
