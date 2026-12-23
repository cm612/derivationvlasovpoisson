module

public import CoulombCutoff.Long.S7Fluct.CorrectionInputs
public import CoulombCutoff.Short.S4Average.Centring

/-! # Differentiability of the fluctuation centring primitive

The two-body kernel need only be Lipschitz. The one-body projection is
differentiable even at configurations where the two-body kernel is not.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Dominated differentiation over a finite time interval, for a jointly
continuous, uniformly spatially Lipschitz integrand. -/
theorem fluct_time_integral_diff {F : ℝ → Phase → ℝ}
    (hF : Continuous (Function.uncurry F)) {l : ℝ} (hl : 0 < l)
    {M : NNReal} (hLip : ∀ s ∈ Ioc (0 : ℝ) l, LipschitzWith M (F s))
    (z : Phase) (hd : ∀ s ∈ Ioc (0 : ℝ) l, DifferentiableAt ℝ (F s) z) :
    DifferentiableAt ℝ (fun a => ∫ s in (0 : ℝ)..l, F s a) z := by
  have hcont (a : Phase) : Continuous (fun s => F s a) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hm : Measurable (fun s => fderiv ℝ (F s) z) :=
    (measurable_fderiv_with_param ℝ hF).comp (measurable_id.prodMk measurable_const)
  have hlip : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      LipschitzOnWith (Real.nnabs (M : ℝ)) (F s) univ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => by simpa only [Real.nnabs_coe] using (hLip s hs).lipschitzOnWith
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      HasFDerivAt (F s) (fderiv ℝ (F s) z) z := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => (hd s hs).hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict (Ioc (0 : ℝ) l)) (F := fun a s => F s a)
    (F' := fun s => fderiv ℝ (F s) z) (x₀ := z) (s := univ) (bound := fun _ => (M : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hcont a).aestronglyMeasurable)
    ((hcont z).integrableOn_Ioc) hm.aestronglyMeasurable hlip (integrable_const _) hdiff
  simpa only [intervalIntegral.integral_of_le hl.le] using key.2.differentiableAt

/-- The adjoint projection on the actual reference measure is differentiable
in its phase variable at every phase point. The bound on the test gradient is
not a bound on the absolute velocities. -/
theorem fluct_projSecond_diff {T Λ : ℝ} {b : ℝ → Phase → ℝ}
    (hb : AdjointC2b T Λ b)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) (T+1))
    (hd : Differentiable ℝ (vGrad b t))
    (g : ℝ → Phase → ℝ) (hprob : IsProbabilityMeasure (vlasovMeasure g t))
    {Q : Pos → Pos} {B : ℝ} {KQ : NNReal}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : LipschitzWith KQ Q) (a : Phase) :
    DifferentiableAt ℝ (projSecond (vlasovMeasure g t) (hQ (vGrad b t) Q)) a := by
  haveI := hprob
  have hac : vlasovMeasure g t ≪ volume := withDensity_absolutelyContinuous _ _
  exact projSecond_hQ_differentiableAt _ hac (hb.nonneg_of_mem ht) hd
    (hb.norm_vGrad_le_of_mem ht) (hb.norm_vGrad_sub_le_of_mem ht) hQb hQL a

/-- Differentiability of the centred-minus-uncentred fluctuation primitive.
The transported reference measure is used for time continuity: it allows the
projection to be written as an integral on the fixed probability at time t. -/
theorem fluct_centre_primitive_diff (e : PairEnv) {T Λ : ℝ}
    {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b)
    {t l : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hl : 0 < l) (hl1 : l < 1)
    {N : ℕ} {Q : Pos → Pos} {B : ℝ} {KQ Kφ : NNReal}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : LipschitzWith KQ Q)
    (hgc : Continuous (fun p : ℝ × Phase => e.g p.1 p.2))
    (hg0 : ∀ τ ∈ Icc (-1 : ℝ) (T+1), ∀ z, 0 ≤ e.g τ z)
    (hprob : ∀ τ ∈ Icc (-1 : ℝ) (T+1), IsProbabilityMeasure (vlasovMeasure e.g τ))
    (hψd : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ z : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,z))
    (hφc : Continuous (fun p : ℝ × Phase => e.φ (t+p.1) t p.2))
    (hφd : ∀ s ∈ Icc (0 : ℝ) l, Differentiable ℝ (e.φ (t+s) t))
    (hφlip : ∀ s ∈ Icc (0 : ℝ) l, LipschitzWith Kφ (e.φ (t+s) t))
    (hmap : ∀ s ∈ Icc (0 : ℝ) l,
      (vlasovMeasure e.g t).map (e.φ (t+s) t) = vlasovMeasure e.g (t+s))
    (z z' : Phase) :
    let c := fluctCtx e b
    DifferentiableAt ℝ (fun a => c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z') z := by
  let c := fluctCtx e b
  have hΛ := hb.nonneg_of_mem (s := t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hB := (norm_nonneg _).trans (hQb 0)
  have hQc := hQL.continuous
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : t+s ∈ Ioo (-1 : ℝ) (T+1) :=
    ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
  let μ := vlasovMeasure e.g t
  haveI : IsProbabilityMeasure μ := hprob t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let sc : ℝ → ℝ := fun s => max 0 (min l s)
  have hscc : Continuous sc := by dsimp [sc]; fun_prop
  have hscm (s : ℝ) : sc s ∈ Icc (0 : ℝ) l :=
    ⟨le_max_left _ _,max_le hl.le (min_le_left _ _)⟩
  have hscid (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : sc s = s := by
    dsimp [sc]; rw [min_eq_right hs.2,max_eq_right hs.1]
  let ψ : ℝ → Phase → Pos := fun s a => vGrad b (t+sc s) a
  have hψc : Continuous (Function.uncurry ψ) := by
    apply continuous_iff_continuousAt.2
    intro p
    exact ((hψd _ (hmem _ (hscm p.1)) p.2).continuousAt).comp
      (f := fun q : ℝ × Phase => (t+sc q.1,q.2))
      ((continuous_const.add (hscc.comp continuous_fst)).prodMk continuous_snd).continuousAt
  let Φ : ℝ → Phase → Phase := fun s a => e.φ (t+sc s) t a
  have hΦc : Continuous (Function.uncurry Φ) :=
    hφc.comp ((hscc.comp continuous_fst).prodMk continuous_snd)
  let H : ℝ × Phase → Phase → ℝ := fun p w => hQ (ψ p.1) Q (Φ p.1 p.2) (Φ p.1 w)
  have hHc : Continuous (Function.uncurry H) := by
    let F₁ : (ℝ × Phase) × Phase → Phase := fun p => Φ p.1.1 p.1.2
    let F₂ : (ℝ × Phase) × Phase → Phase := fun p => Φ p.1.1 p.2
    have h1 : Continuous F₁ := hΦc.comp continuous_fst
    have h2 : Continuous F₂ := hΦc.comp (continuous_fst.fst.prodMk continuous_snd)
    have h3 : Continuous (fun p : (ℝ × Phase) × Phase => ψ p.1.1 (F₁ p)) :=
      hψc.comp (continuous_fst.fst.prodMk h1)
    have h4 : Continuous (fun p : (ℝ × Phase) × Phase => ψ p.1.1 (F₂ p)) :=
      hψc.comp (continuous_fst.fst.prodMk h2)
    exact (h3.sub h4).inner (hQc.comp (h1.fst.sub h2.fst))
  have hHb (p : ℝ × Phase) (w : Phase) : |H p w| ≤ (Λ+Λ)*B :=
    abs_hQ_le _ _ (hb.norm_vGrad_le_of_mem (Ioo_subset_Icc_self (hmem _ (hscm p.1))))
      hQb _ _
  let F : ℝ → Phase → ℝ := fun s a => (1-s/l) * ∫ w, H (s,a) w ∂μ
  have hFc : Continuous (Function.uncurry F) := by
    have hh := continuous_integral_param μ H hHc hHb
    exact (by fun_prop : Continuous (fun p : ℝ × Phase => 1-p.1/l)).mul hh
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (a : Phase) :
      F s a = (1-s/l) * projSecond (vlasovMeasure e.g (t+s)) (hQ (vGrad b (t+s)) Q)
        (e.φ (t+s) t a) := by
    have hφs : Continuous (e.φ (t+s) t) := hφc.comp (continuous_const.prodMk continuous_id)
    unfold F projSecond
    rw [← hmap s hs,integral_map hφs.measurable.aemeasurable]
    · simp only [H,ψ,Φ,hscid s hs,μ]
    · exact (((continuous_const.sub (continuous_vGrad_of_contDiff_two
        (hb.contDiff _ (Ioo_subset_Icc_self (hmem s hs))))).inner
        (hQc.comp (continuous_const.sub continuous_fst)))).aestronglyMeasurable
  have hd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) l) : DifferentiableAt ℝ (F s) z := by
    have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le,hs.2⟩
    have hdψ : Differentiable ℝ (vGrad b (t+s)) := fun a =>
      (hψd _ (hmem s hs') a).comp a ((differentiableAt_const _).prodMk differentiableAt_id)
    have hh := fluct_projSecond_diff hb (Ioo_subset_Icc_self (hmem s hs')) hdψ
      e.g (hprob _ (Ioo_subset_Icc_self (hmem s hs'))) hQb hQL (e.φ (t+s) t z)
    rw [show F s = fun a => (1-s/l) * projSecond (vlasovMeasure e.g (t+s))
      (hQ (vGrad b (t+s)) Q) (e.φ (t+s) t a) from funext (heq s hs')]
    exact (hh.comp z (hφd s hs' z)).const_mul _
  let M : ℝ := (Λ*B+2*Λ*(KQ : ℝ))*(Kφ : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hLip (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) l) : LipschitzWith (Real.nnabs M) (F s) := by
    have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le,hs.2⟩
    have hτ := Ioo_subset_Icc_self (hmem s hs')
    have hψb := hb.norm_vGrad_le_of_mem hτ
    have hψL := hb.norm_vGrad_sub_le_of_mem hτ
    have hQl (a a' : Pos) : ‖Q a-Q a'‖ ≤ (KQ : ℝ)*‖a-a'‖ := by
      rw [← dist_eq_norm,← dist_eq_norm]; exact hQL.dist_le_mul _ _
    have hQd := hQ_dist_le hΛ KQ.2 hψb hψL hQb hQl
    refine LipschitzWith.of_dist_le_mul fun a a' => ?_
    rw [Real.dist_eq,dist_eq_norm,Real.coe_nnabs,abs_of_nonneg hM]
    have hhd (w : Phase) : |H (s,a) w - H (s,a') w| ≤ M*‖a-a'‖ := by
      simp only [H,ψ,Φ,hscid s hs']
      have hh := hQd (e.φ (t+s) t a) (e.φ (t+s) t w)
        (e.φ (t+s) t a') (e.φ (t+s) t w)
      rw [sub_self,norm_zero,add_zero] at hh
      have hφ := (hφlip s hs').dist_le_mul a a'
      rw [dist_eq_norm,dist_eq_norm] at hφ
      have hC : 0 ≤ Λ*B+2*Λ*(KQ : ℝ) := by positivity
      exact hh.trans ((mul_le_mul_of_nonneg_left hφ hC).trans_eq (by dsimp [M]; ring))
    have hi (a : Phase) : Integrable (H (s,a)) μ :=
      Integrable.of_bound (hHc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        ((Λ+Λ)*B) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHb _ _)
    have hiD : |(∫ w,H (s,a) w ∂μ)-(∫ w,H (s,a') w ∂μ)| ≤ M*‖a-a'‖ := by
      rw [← integral_sub (hi a) (hi a')]
      have hh := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun w => H (s,a) w-H (s,a') w)
        (C := M*‖a-a'‖) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hhd w)
      rw [Real.norm_eq_abs] at hh
      simpa [measureReal_def] using hh
    have hcoef : |1-s/l| ≤ 1 := by
      rw [abs_le]
      have := (div_le_one hl).2 hs.2
      have := div_nonneg hs.1.le hl.le
      constructor <;> linarith
    unfold F
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul hcoef hiD (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hFd := fluct_time_integral_diff hFc hl hLip z hd
  have hpc (a : Phase) : Continuous (fun s => c.pathAt t s a) :=
    hφc.comp (continuous_id.prodMk continuous_const)
  have hψjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ a : Phase,
      ContinuousAt (fun p : ℝ × Phase => c.ψ p.1 p.2) (τ,a) :=
    fun τ hτ a => (hψd τ hτ a).continuousAt
  have iU (a : Phase) := capAux_intervalIntegrable_Ukernel (c := c) hpc hgc hg0 hprob hψjoint
    (fun τ hτ => hb.norm_vGrad_le_of_mem hτ) ht hl.le hl1 hQc hQb a z'
  have iG (a : Phase) : IntervalIntegrable (fun s => hQ (c.ψ (t+s)) Q (c.pathAt t s a)
      (c.pathAt t s z')) volume 0 l := by
    have hc (w : Phase) : ContinuousOn (fun s => c.ψ (t+s) (c.pathAt t s w)) (Icc 0 l) := by
      intro s hs
      exact ((hψjoint _ (hmem s hs) _).comp
        (f := fun s : ℝ => (t+s,c.pathAt t s w))
        ((continuous_const.add continuous_id).prodMk (hpc w)).continuousAt).continuousWithinAt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl.le]
    exact ((hc a).sub (hc z')).inner
      (hQc.comp ((continuous_fst.comp (hpc a)).sub (continuous_fst.comp (hpc z')))).continuousOn
  let P : Phase → ℝ := fun a => c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z'
  have hPeq (a : Phase) : P a = P z - (N : ℝ)⁻¹ *
      ((∫ s in (0 : ℝ)..l,F s a) - ∫ s in (0 : ℝ)..l,F s z) := by
    have hW : ContinuousOn (fun s : ℝ => 1-s/l) (uIcc 0 l) := by fun_prop
    have iU' (a : Phase) := (iU a).continuousOn_mul hW
    have iG' (a : Phase) := (iG a).continuousOn_mul hW
    have hFint (a : Phase) : IntervalIntegrable (fun s => F s a) volume 0 l :=
      (hFc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    unfold P AvgCtx.primPQ AvgCtx.primPUncQ
    rw [← mul_sub,← mul_sub,← intervalIntegral.integral_sub (iU' a) (iG' a),
      ← intervalIntegral.integral_sub (iU' z) (iG' z),
      ← intervalIntegral.integral_sub (hFint a) (hFint z)]
    have hEq : (∫ s in (0 : ℝ)..l,
          ((1-s/l)*c.Ukernel Q (t+s) (c.pathAt t s a) (c.pathAt t s z') -
          (1-s/l)*hQ (c.ψ (t+s)) Q (c.pathAt t s a) (c.pathAt t s z'))) -
        (∫ s in (0 : ℝ)..l,
          ((1-s/l)*c.Ukernel Q (t+s) (c.pathAt t s z) (c.pathAt t s z') -
          (1-s/l)*hQ (c.ψ (t+s)) Q (c.pathAt t s z) (c.pathAt t s z'))) =
        -(∫ s in (0 : ℝ)..l,F s a-F s z) := by
      rw [← intervalIntegral.integral_sub ((iU' a).sub (iG' a)) ((iU' z).sub (iG' z)),
        ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hl.le] at hs
      dsimp only
      rw [heq s hs a,heq s hs z,← mul_sub,← mul_sub,← mul_sub]
      change (1-s/l)*((UQ (vlasovMeasure e.g (t+s)) (vGrad b (t+s)) Q
          (c.pathAt t s a) (c.pathAt t s z') - hQ (vGrad b (t+s)) Q (c.pathAt t s a) (c.pathAt t s z')) -
          (UQ (vlasovMeasure e.g (t+s)) (vGrad b (t+s)) Q (c.pathAt t s z) (c.pathAt t s z') -
          hQ (vGrad b (t+s)) Q (c.pathAt t s z) (c.pathAt t s z'))) = _
      rw [UQ_sub_hQ_sub_first]
      simp only [c,fluctCtx,AvgCtx.pathAt,PairEnv.ctx]
      ring
    linarith only [congrArg (fun x : ℝ => (N : ℝ)⁻¹*x) hEq]
  change DifferentiableAt ℝ P z
  rw [show P = fun a => P z - (N : ℝ)⁻¹ *
    ((∫ s in (0 : ℝ)..l,F s a) - ∫ s in (0 : ℝ)..l,F s z) from funext hPeq]
  exact (differentiableAt_const _).sub ((hFd.sub_const _).const_mul _)

/-- Both gradient-centre estimates, specialised to a shell of the actual
long cutoff. In particular, differentiability of the centred-minus-uncentred
part does not use the score-specific leaf in Cap.lean. -/
theorem fluct_cap_centre_grad {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (Λ : ℝ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
      ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
      ∀ k : ℕ, k ≤ shellCountLong β κ N → ∀ z z' : Phase,
      let e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩
      let a := fluctCtx e b
      let Q := e.shellKernelLong N k
      DifferentiableAt ℝ (fun w => a.primPQ Q N l t w z' - a.primPUncQ Q N l t w z') z ∧
      ‖gradX (a.primPQ Q N l t) z z' - gradX (a.primPUncQ Q N l t) z z'‖ +
      ‖gradV (a.primPQ Q N l t) z z' - gradV (a.primPUncQ Q N l t) z z'‖ ≤
        C*l*shellScaleLong β N k/N := by
  obtain ⟨L,K,hL0,hK0,Cs,henv⟩ := capEnv_facts hD
  obtain ⟨Cp,hCp0,hCp⟩ := capAux_projSecond_lip (K := K) hD.datum.n_gt
  obtain ⟨LQ,hLQ0,hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄,hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1/(96*(L+1))) (by positivity)
  let AQ := 4*(|C₀|+1)
  have hAQ0 : 0 ≤ AQ := by dsimp [AQ]; positivity
  refine ⟨8*Cp* |Λ| * AQ,max N₄ 2,by positivity,?_⟩
  intro f φ N Kε hS hN b hb hbC t ht l hl k hk z z'
  obtain ⟨hsh,hgb,hgd,hgC2,hgpos,hprob,-,-,hgc⟩ := henv f φ N Kε .score hS.toObs
  set e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩ with he
  let a := fluctCtx e b
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0,hlτ,_⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hk' : (L+1)*3*l ≤ 1/32 := by
    have hh : l ≤ 1/(96*(L+1)) := hlτ.trans (hN₄ N ((le_max_left _ _).trans hN))
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  have hl1 : l < 1 := by nlinarith [mul_nonneg hL0 hl0.le]
  have hLl : L*l ≤ 1/2 := by nlinarith
  have hLl2 : L*l^2 ≤ 1/4 := by
    have hh : L*l^2 = (L*l)*l := by ring
    rw [hh]; nlinarith
  have hsmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : t+s ∈ Icc (-1 : ℝ) (T+1) :=
    ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
  have hψd : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ w : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,w) :=
    fun τ hτ w => vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC hτ w
  have hψjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ w : Phase,
      ContinuousAt (fun p : ℝ × Phase => a.ψ p.1 p.2) (τ,w) :=
    fun τ hτ w => (hψd τ hτ w).continuousAt
  have hΛ := hbC.nonneg_of_mem (hsmem 0 ⟨le_rfl,hl0.le⟩)
  set r := shellScaleLong β N k with hr
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  let Q := e.shellKernelLong N k
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖Q x‖ ≤ AQ/r^2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2*r
    · exact (hQk x).1 hx
    · change ‖e.shellKernelLong N k x‖ ≤ _
      rw [(hQk x).2 (not_le.1 hx),norm_zero]; positivity
  have hQ0 : ∀ x, 2*r < ‖x‖ → Q x = 0 := fun x hx => (hQk x).2 hx
  have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k
    (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk)
  have hQL : LipschitzWith (Real.toNNReal (LQ/r^3)) Q := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
    exact hQl x y
  have hφc : Continuous (fun p : ℝ × Phase => e.φ (t+p.1) t p.2) :=
    (IsVlasovCharacteristic.continuous_aux hS.sol hS.char).comp
      ((continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hφd : ∀ s ∈ Icc (0 : ℝ) l, Differentiable ℝ (e.φ (t+s) t) := by
    intro s hs
    exact ((IsVlasovCharacteristic.contDiff_one_initial_aux hS.sol hS.char (t+s)).differentiable
      (by norm_num)).comp ((differentiable_const (c := t)).prodMk differentiable_id)
  have hpath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (w w' : Phase) :
      ‖a.pathAt t s w-a.pathAt t s w'‖ ≤ 4*‖w-w'‖ := by
    obtain ⟨h1,h2⟩ := pathAt_sub_le_gen (c := e.sctx) hsh.char hL0 hl0.le hLl hLl2
      (fun s hs x y => hsh.lip _ (hsmem s hs) x y) w w' hs
    have hX : ‖w.1-w'.1‖ ≤ ‖w-w'‖ := le_max_left _ _
    have hV : ‖w.2-w'.2‖ ≤ ‖w-w'‖ := le_max_right _ _
    have hVV : l*‖w.2-w'.2‖ ≤ ‖w-w'‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hl1.le).trans hV
    rw [norm_prod_le_iff,Prod.fst_sub,Prod.snd_sub]
    constructor <;> change _ ≤ 4*‖w-w'‖
    · exact h1.trans (by linarith)
    · exact h2.trans (by linarith [norm_nonneg (w-w')])
  have hφlip : ∀ s ∈ Icc (0 : ℝ) l, LipschitzWith 4 (e.φ (t+s) t) := by
    intro s hs
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hpath s hs w w'
  have hmap : ∀ s ∈ Icc (0 : ℝ) l,
      (vlasovMeasure e.g t).map (e.φ (t+s) t) = vlasovMeasure e.g (t+s) := by
    intro s hs
    exact AvgCtx.map_pathAt_ref hsh e.g (initialReference ϕ Cg W fin N)
      (fun _ _ => rfl) (hsmem 0 ⟨le_rfl,hl0.le⟩ |> fun h => by simpa using h) (hsmem s hs)
  have hd := fluct_centre_primitive_diff e hbC ht hl0 hl1 (N := N) hQb hQL hgc
    (fun τ hτ w => (hgpos τ hτ w).le) hprob hψd hφc hφd hφlip hmap z z'
  refine ⟨hd,?_⟩
  have hpc (w : Phase) : Continuous (fun s => a.pathAt t s w) :=
    hφc.comp (continuous_id.prodMk continuous_const)
  have iU (w : Phase) := capAux_intervalIntegrable_Ukernel (c := a) hpc hgc
    (fun τ hτ w => (hgpos τ hτ w).le) hprob hψjoint
    (fun τ hτ => hbC.norm_vGrad_le_of_mem hτ) ht hl0.le hl1 hQL.continuous hQb w z'
  have iG (w : Phase) : IntervalIntegrable (fun s => hQ (a.ψ (t+s)) Q (a.pathAt t s w)
      (a.pathAt t s z')) volume 0 l := by
    have hc (v : Phase) : ContinuousOn (fun s => a.ψ (t+s) (a.pathAt t s v)) (Icc 0 l) :=
      cap_continuousOn_psi_path (c := {e.sctx with ψ := vGrad b})
        hsh.char hψjoint ht hl1 v
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl0.le]
    exact ((hc w).sub (hc z')).inner
      (hQL.continuous.comp ((continuous_fst.comp (hpc w)).sub (continuous_fst.comp (hpc z')))).continuousOn
  have hLipD (w : Phase) :
      |(a.primPQ Q N l t w z' - a.primPUncQ Q N l t w z') -
      (a.primPQ Q N l t z z' - a.primPUncQ Q N l t z z')| ≤
      (4*Cp*Λ*AQ*r*l/N)*‖w-z‖ := by
    have h := capCentreDiff_gen (c := a) hN1 hl0 (iU w) (iG w) (iU z) (iG z)
      (δ := Cp*Λ*AQ*r*(4*‖w-z‖)) (fun s hs => by
        rw [uIoc_of_le hl0.le] at hs
        have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le,hs.2⟩
        have hm := hsmem s hs'
        have hh := hCp e.g (t+s) (hgb _ hm) (hgd _ hm)
          ((hgC2 _ hm).differentiable (by norm_num)) (fun v => (hgpos _ hm v).le)
          (hprob _ hm) (vGrad b (t+s)) Λ (continuous_vGrad_of_contDiff_two (hbC.contDiff _ hm))
          (hbC.norm_vGrad_le_of_mem hm) (hbC.norm_vGrad_sub_le_of_mem hm)
          Q AQ r hr0 hAQ0 hQL.continuous hQb hQ0 (a.pathAt t s w) (a.pathAt t s z)
        exact hh.trans (mul_le_mul_of_nonneg_left (hpath s hs' w z) (by positivity)))
    exact h.trans_eq (by ring)
  have hM : 0 ≤ 4*Cp*Λ*AQ*r*l/N := by positivity
  have hx : DifferentiableAt ℝ (fun x : Pos =>
      a.primPQ Q N l t (x,z.2) z' - a.primPUncQ Q N l t (x,z.2) z') z.1 :=
    hd.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have hv : DifferentiableAt ℝ (fun v : Pos =>
      a.primPQ Q N l t (z.1,v) z' - a.primPUncQ Q N l t (z.1,v) z') z.2 :=
    hd.comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  have gx : ‖gradX (a.primPQ Q N l t) z z' - gradX (a.primPUncQ Q N l t) z z'‖ ≤
      4*Cp*Λ*AQ*r*l/N := by
    unfold gradX
    refine cap_gradient_sub_norm_le hM hx (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have hn : ‖((x,z.2) : Phase)-z‖ = ‖x-z.1‖ := by
      rw [show ((x,z.2) : Phase)-z = (x-z.1,0) from Prod.ext rfl (sub_self _),
        Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    simpa only [hn] using hLipD (x,z.2)
  have gv : ‖gradV (a.primPQ Q N l t) z z' - gradV (a.primPUncQ Q N l t) z z'‖ ≤
      4*Cp*Λ*AQ*r*l/N := by
    unfold gradV
    refine cap_gradient_sub_norm_le hM hv (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    have hn : ‖((z.1,v) : Phase)-z‖ = ‖v-z.2‖ := by
      rw [show ((z.1,v) : Phase)-z = (0,v-z.2) from Prod.ext (sub_self _) rfl,
        Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    simpa only [hn] using hLipD (z.1,v)
  exact (add_le_add gx gv).trans_eq (by rw [abs_of_nonneg hΛ]; ring)

/-- The fluctuation analogue of the full shell Cap estimate. Since the
adjoint derivative is bounded independently of N, no subpower loss is
necessary in these six clauses. -/
def FluctCapStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ,
  ∀ fin ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Λ : ℝ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
    ∀ k : ℕ, k ≤ shellCountLong β κ N → ∀ z z' : Phase,
      let e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩
      let a := fluctCtx e b
      let Q := e.shellKernelLong N k
      let r := shellScaleLong β N k
      ((∀ s ∈ Icc (0 : ℝ) l, 2*r < ‖a.relPos t s z z'‖) →
        a.primPUncQ Q N l t z z' = 0 ∧ a.primBUncQ Q N l t z z' = 0) ∧
      (|a.primPUncQ Q N l t z z'| + l* |a.primBUncQ Q N l t z z'| ≤
        C/(N*r*angleBr (z.2-z'.2))) ∧
      (‖gradX (a.primPUncQ Q N l t) z z'‖ + l⁻¹*‖gradV (a.primPUncQ Q N l t) z z'‖ ≤ C/(N*r^2)) ∧
      (r ≤ 2*l → ‖gradX (a.primPUncQ Q N l t) z z'‖ + l⁻¹*‖gradV (a.primPUncQ Q N l t) z z'‖ ≤
        C/(N*r^2*angleBr (z.2-z'.2))) ∧
      (|a.primPQ Q N l t z z' - a.primPUncQ Q N l t z z'| +
        l* |a.primBQ Q N l t z z' - a.primBUncQ Q N l t z z'| ≤ C*l*r/N) ∧
      (‖gradX (a.primPQ Q N l t) z z' - gradX (a.primPUncQ Q N l t) z z'‖ +
        ‖gradV (a.primPQ Q N l t) z z' - gradV (a.primPUncQ Q N l t) z z'‖ ≤ C*l*r/N)

theorem fluct_cap_bound : FluctCapStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ
  obtain ⟨L,K,hL0,hK0,Cs,henv⟩ := capEnv_facts hD
  obtain ⟨LQ,hLQ0,hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨C₁,hC₁,hcentre⟩ := fluct_shell_primitive_centre (K := K) hD.datum.n_gt
  obtain ⟨C₂,N₂,hC₂,hgrad⟩ := fluct_cap_centre_grad hD Λ
  obtain ⟨N₄,hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1/(96*(L+1))) (by positivity)
  let AQ := 4*(|C₀|+1)
  have hAQ0 : 0 ≤ AQ := by dsimp [AQ]; positivity
  let CP := 20*AQ* |Λ| *(16*(L+1)+2)^2
  let CG := 16*(24*(L+1)+2)^2*(AQ+LQ)* |Λ|
  let CC := C₁* |Λ| *AQ
  let C := CP+CG+CC+C₂
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCG : 0 ≤ CG := by dsimp [CG]; positivity
  have hCC : 0 ≤ CC := by dsimp [CC]; positivity
  refine ⟨C,max N₂ (max N₄ 2),by dsimp [C]; positivity,?_⟩
  intro f φ N Kε hS hN b hb hbC t ht l hl k hk z z'
  obtain ⟨hsh,hgb,_,_,hgpos,hprob,-,-,hgc⟩ := henv f φ N Kε .score hS.toObs
  set e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩ with he
  let a := fluctCtx e b
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans ((le_max_right _ _).trans hN); omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0,hlτ,_⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hτδ := hN₄ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hk' : (L+1)*3*l ≤ 1/32 := by
    have hh := hlτ.trans hτδ
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  have hl1 : l < 1 := by nlinarith [mul_nonneg hL0 hl0.le]
  have hsmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : t+s ∈ Icc (-1 : ℝ) (T+1) :=
    ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
  have hψc : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ w : Phase,
      ContinuousAt (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,w) :=
    fun τ hτ w => (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC hτ w).continuousAt
  have hΛ := hbC.nonneg_of_mem (hsmem 0 ⟨le_rfl,hl0.le⟩)
  let r := shellScaleLong β N k
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  have hr4 : r ≤ 4*tauLong β κ N := shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk
  have hr1 : r ≤ 1 := by
    have hh : 4*(1/(96*(L+1))) ≤ 1 := by rw [mul_one_div,div_le_one (by positivity)]; nlinarith
    linarith
  let Q := e.shellKernelLong N k
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖Q x‖ ≤ AQ/r^2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2*r
    · exact (hQk x).1 hx
    · change ‖e.shellKernelLong N k x‖ ≤ _
      rw [(hQk x).2 (not_le.1 hx),norm_zero]; positivity
  have hQ0 : ∀ x, 2*r < ‖x‖ → Q x = 0 := fun x hx => (hQk x).2 hx
  have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k hr4
  have hQc : Continuous Q := cap_continuous_of_lip (by positivity) hQl
  have hodd (x : Pos) : Q (-x) = -Q x := by
    simp only [Q,PairEnv.shellKernelLong,PairEnv.Ktau,PairEnv.Kcut,kernelCut,norm_neg,he,hS.kernel.odd,smul_neg]
  obtain ⟨hp,hg,hg'⟩ := fluct_shell_two_body e hbC hsh.char hN1 ht hL0 hl0 hk'
    (fun s hs x y => hsh.lip _ (hsmem s hs) x y) hψc hr0 hr1 hAQ0 hLQ0 hQc hQb hQ0 hQl z z'
  have hc := hcentre e T Λ b hbC t ht l hl0 hl1 N hN1 hgb
    (fun τ hτ w => (hgpos τ hτ w).le) hprob hgc hsh.char hψc Q AQ r hr0 hAQ0 hQc hQb hQ0 hodd z z'
  have hd := (hgrad f φ N Kε hS ((le_max_left _ _).trans hN) b hb hbC t ht l hl k hk z z').2
  have hP_C : CP ≤ C := by dsimp [C]; linarith
  have hG_C : CG ≤ C := by dsimp [C]; linarith
  have hC_C : CC ≤ C := by dsimp [C]; linarith
  have hD_C : C₂ ≤ C := by dsimp [C]; linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hfar
    have hz : ∀ s ∈ uIcc (0 : ℝ) l, hQ (a.ψ (t+s)) Q (a.pathAt t s z) (a.pathAt t s z') = 0 := by
      intro s hs
      rw [uIcc_of_le hl0.le] at hs
      show inner ℝ _ (Q (a.relPos t s z z')) = 0
      rw [hQ0 _ (hfar s hs),inner_zero_right]
    constructor
    · unfold AvgCtx.primPUncQ
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => by
        change (1-s/l)*hQ (a.ψ (t+s)) Q (a.pathAt t s z) (a.pathAt t s z') = 0
        rw [hz s hs,mul_zero])]
      simp
    · unfold AvgCtx.primBUncQ
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hz]; simp
  · exact hp.trans (div_le_div_of_nonneg_right (by simpa [CP,abs_of_nonneg hΛ] using hP_C)
      (mul_nonneg (mul_nonneg hNpos.le hr0.le) (zero_le_one.trans (one_le_angleBr _))))
  · exact hg.trans (div_le_div_of_nonneg_right (by simpa [CG,abs_of_nonneg hΛ] using hG_C) (by positivity))
  · intro hh
    exact (hg' hh).trans (div_le_div_of_nonneg_right (by simpa [CG,abs_of_nonneg hΛ] using hG_C)
      (mul_nonneg (mul_nonneg hNpos.le (sq_nonneg r)) (zero_le_one.trans (one_le_angleBr _))))
  · exact hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa [CC,abs_of_nonneg hΛ] using hC_C) hl0.le) hr0.le) hNpos.le)
  · exact hd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_C hl0.le) hr0.le) hNpos.le)

end CoulombCutoff
