module

public import RieszChaos.ProofsB.Cut.SubMixturePrimitive
public import RieszChaos.ProofsB.Cut.MixJetCanonicalCenter

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 620000 in
theorem cut_sub_mix_shell_center_at (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 2 ≤ N)
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ profileTimeInterval D.T) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) t) (shellSymmetrisedKernel D.α D.χ r (D.F N) t) := by
  have hN' : 1 ≤ N := by omega
  obtain ⟨L,hL,HL⟩ := cut_mix_canonical_score_jet D hm ha 3 one_pos
  have h := HL N hN t ht
  rw [ha N] at h
  have hS (z : Phase) : ‖velocityScore (D.F N) t z‖ ≤ L*(N:ℝ)^(1:ℝ) := by
    simpa only [norm_iteratedFDeriv_zero] using h.2 0 (by omega) z
  obtain ⟨B,hB,HB⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨A,hA,hc,hpos,hJ,_⟩ := cut_mix_slice_ratios D hm N hN' t ht
  have hD (z : Phase) : ‖fderiv ℝ (D.F N t) z‖ ≤ (A*B)*japaneseBracket z^(-(8:ℝ)) := by
    refine (hJ z).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (HB N t ht z).2 hA
  exact cut_mix_shell_center D hm hN' ht hr hc hpos (mul_nonneg hA hB) hD h.1.continuous hS

set_option maxHeartbeats 680000 in
theorem cut_sub_hint_center_generic {T h s : ℝ} (hT : 0 < T) (hh : 0 < h)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {q : ℝ → Phase → Phase → ℝ}
    (hpres : ∀ t ∈ profileTimeInterval T, MeasurePreserving (Φ t s)
      (vlasovMeasure f s) (vlasovMeasure f t))
    (hcent : ∀ t ∈ profileTimeInterval T, IsSeparatelyCentred (vlasovMeasure f t) (q t))
    (hm : ∀ t ∈ profileTimeInterval T, Measurable (Function.uncurry (q t)))
    (hsym : ∀ t ∈ profileTimeInterval T, ∀ z w, q t z w = q t w z)
    (hfub : ∀ z : Phase, Integrable
      (fun p : Phase × ℝ =>
        q (micClamp T (s+p.2)) (Φ (micClamp T (s+p.2)) s z) (Φ (micClamp T (s+p.2)) s p.1))
      ((vlasovMeasure f s).prod (volume.restrict (Ioc 0 h)))) :
    IsSeparatelyCentred (vlasovMeasure f s) (fun z w => ∫ u in (0:ℝ)..h,
      q (micClamp T (s+u)) (Φ (micClamp T (s+u)) s z) (Φ (micClamp T (s+u)) s w)) := by
  let μ := vlasovMeasure f s
  let p (z w : Phase) := ∫ u in (0:ℝ)..h,
    q (micClamp T (s+u)) (Φ (micClamp T (s+u)) s z) (Φ (micClamp T (s+u)) s w)
  have hrow (z : Phase) : ∫ w,p z w ∂μ = 0 := by
    have hz (u : ℝ) : ∫ w,q (micClamp T (s+u)) (Φ (micClamp T (s+u)) s z)
        (Φ (micClamp T (s+u)) s w) ∂μ = 0 := by
      let t := micClamp T (s+u)
      have ht := micClamp_mem hT (s+u)
      let G := q t (Φ t s z)
      have hG : Measurable G := (hm t ht).comp (measurable_const.prodMk measurable_id)
      change ∫ w,G (Φ t s w) ∂μ = 0
      have hmap : (∫ w,G (Φ t s w) ∂μ) = ∫ w,G w ∂vlasovMeasure f t := by
        rw [← (hpres t ht).map_eq]
        exact (integral_map (hpres t ht).measurable.aemeasurable hG.aestronglyMeasurable).symm
      rw [hmap]
      exact (hcent t ht).1 (Φ t s z)
    unfold p
    simp only [intervalIntegral.integral_of_le hh.le]
    rw [integral_integral_swap (hfub z)]
    simp only [hz,integral_zero]
  refine ⟨hrow,fun w => ?_⟩
  have he (z : Phase) : p z w = p w z := by
    unfold p
    apply intervalIntegral.integral_congr
    intro u _
    exact hsym _ (micClamp_mem hT _) _ _
  change ∫ z,p z w ∂μ = 0
  simpa only [he] using hrow w

end RieszChaos.ProofsB
