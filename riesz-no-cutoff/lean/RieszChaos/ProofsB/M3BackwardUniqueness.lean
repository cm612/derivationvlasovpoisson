module

public import RieszChaos.ProofsB.M3BackwardIntegral
public import RieszChaos.ProofsB.M3AdjointDeriv

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3_backwardLp_deriv
    [IsFiniteMeasure (vlasovMeasure f 0)] [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (ha : IsBackwardTest 2 T f D.Φ a)
    (hA : ∀ r ∈ profileTimeInterval T, IsCbOneBound (a r) A)
    {s0 : ℝ} (hs0 : s0 ∈ profileTimeInterval T) :
    HasDerivWithinAt (fun r : ℝ => m3_backwardLp (μ := vlasovMeasure f 0) hA r)
      (m3_backwardB D hA s0) (profileTimeInterval T) s0 := by
  let μ : Measure Phase := vlasovMeasure f 0
  have ha_cont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    ha.contDiffOn.continuousOn
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  let proj : ℝ → ℝ := fun r => (Set.projIcc (0 : ℝ) (T + 1) hab r : ℝ)
  have hproj_cont : Continuous proj :=
    continuous_subtypeVal.comp continuous_projIcc
  let bExt : ℝ → Lp ℝ 2 (vlasovMeasure f 0) :=
    fun r => m3_backwardB D hA (proj r)
  have hbcont : ContinuousOn (fun r : ℝ => m3_backwardB D hA r)
      (profileTimeInterval T) :=
    m3_backwardB_continuousOn D hA ha_cont
  have hbExt_cont : Continuous bExt := by
    have h := hbcont.comp_continuous hproj_cont
      (fun r => (Set.projIcc (0 : ℝ) (T + 1) hab r).2)
    simpa [bExt, proj, Function.comp_def] using h
  let F : ℝ → Lp ℝ 2 (vlasovMeasure f 0) := fun u =>
    m3_backwardLp (μ := μ) hA s0 + ∫ r in s0..u, bExt r
  have hint_eq : ∀ u ∈ profileTimeInterval T,
      ∫ r in s0..u, m3_backwardB D hA r =
        m3_backwardLp (μ := μ) hA u - m3_backwardLp (μ := μ) hA s0 := by
    intro u hu
    rcases le_total s0 u with hle | hle
    · exact (m3_backwardLp_integral_eq hbase D ha hA hs0 hu hle).symm
    · have h' := m3_backwardLp_integral_eq hbase D ha hA hu hs0 hle
      rw [intervalIntegral.integral_symm u s0, ← h']
      abel
  have hF_eq : ∀ u ∈ profileTimeInterval T,
      F u = m3_backwardLp (μ := μ) hA u := by
    intro u hu
    have hbeq : ∫ r in s0..u, bExt r =
        ∫ r in s0..u, m3_backwardB D hA r := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      have hrUI : r ∈ profileTimeInterval T :=
        Set.uIcc_subset_Icc hs0 hu hr
      simp [bExt, proj, Set.projIcc_of_mem hab hrUI]
    have hintu := hint_eq u hu
    simp only [F]
    rw [hbeq, hintu]
    abel
  have hprim : HasDerivAt (fun u : ℝ => ∫ r in s0..u, bExt r) (bExt s0) s0 := by
    have hint : IntervalIntegrable bExt volume s0 s0 :=
      hbExt_cont.intervalIntegrable s0 s0
    have hmeas : StronglyMeasurableAtFilter bExt (𝓝 s0) volume :=
      hbExt_cont.stronglyMeasurableAtFilter volume (𝓝 s0)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hbExt_cont.continuousAt
  have hFderiv : HasDerivAt F (m3_backwardB D hA s0) s0 := by
    have h0 : HasDerivAt F (bExt s0) s0 := by
      simpa [F] using hprim.const_add (m3_backwardLp (μ := μ) hA s0)
    have hb0 : bExt s0 = m3_backwardB D hA s0 := by
      simp [bExt, proj, Set.projIcc_of_mem hab hs0]
    simpa [hb0] using h0
  have h := hFderiv.hasDerivWithinAt.congr
    (fun u hu => (hF_eq u hu).symm) (hF_eq s0 hs0).symm
  exact h

lemma m3_backwardLp_eq_adjoint
    [IsFiniteMeasure (vlasovMeasure f 0)] [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (ha : IsBackwardTest 2 T f D.Φ a)
    (hA : ∀ r ∈ profileTimeInterval T, IsCbOneBound (a r) A)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    {φ : Phase → ℝ} (hφs : IsSmoothBounded φ) (hτeq : a τ = φ) :
    m3_backwardLp (μ := vlasovMeasure f 0) hA 0 =
      ((D.Ufam τ 0)†) (smoothBoundedLp (vlasovMeasure f 0) φ hφs) := by
  let μ : Measure Phase := vlasovMeasure f 0
  let φLp : Lp ℝ 2 μ := smoothBoundedLp (μ := μ) φ hφs
  let w : ℝ → Lp ℝ 2 μ := fun r => ((D.Ufam τ r)†) φLp
  let d : ℝ → Lp ℝ 2 μ := fun r => m3_backwardLp (μ := μ) hA r - w r
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have h_aeq : m3_backwardLp (μ := μ) hA τ = φLp := by
    apply Lp.ext
    have hφmem : MemLp φ 2 μ := hφs.memLp (μ := μ)
    filter_upwards [m3_backwardLp_coeFn (μ := μ) hA hτ,
      hφmem.coeFn_toLp] with z hz hφz
    rw [hz, hτeq]
    exact hφz.symm
  have hwτ : w τ = φLp := by
    simp only [w]
    have hU : D.Ufam τ τ = 1 := D.propagator.identity τ hτ
    rw [hU]
    simp
  have hdτ : d τ = 0 := by
    simp only [d]
    rw [h_aeq, hwτ, sub_self]
  have hd_at : ∀ r ∈ profileTimeInterval T,
      HasDerivWithinAt d (((D.Tfam r)†) (d r)) (profileTimeInterval T) r := by
    intro r hr
    have h1 := m3_backwardLp_deriv hbase D ha hA hr
    have h2 := m3_hasDerivWithinAt_Ufam_adjoint hbase D φLp hτ hr
    have hsub := h1.sub h2
    have hsub' : HasDerivWithinAt d
        (m3_backwardB D hA r - ((D.Tfam r)†) (w r)) (profileTimeInterval T) r := by
      refine hsub.congr ?_ ?_
      · intro x _
        simp only [d, w, Pi.sub_apply]
      · simp only [d, w, Pi.sub_apply]
    have hder : m3_backwardB D hA r - ((D.Tfam r)†) (w r) =
        ((D.Tfam r)†) (d r) := by
      simp only [d, m3_backwardB, w, map_sub]
    simpa [hder] using hsub'
  have hd_cont : ContinuousOn d (profileTimeInterval T) :=
    fun r hr => (hd_at r hr).continuousWithinAt
  obtain ⟨M, hM0, hM⟩ := m3_Tfam_adjoint_bound D
  let g : ℝ → Lp ℝ 2 μ := fun s => d (τ - s)
  let fprime : ℝ → Lp ℝ 2 μ := fun s =>
    (-1 : ℝ) • (((D.Tfam (τ - s))†) (g s))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) τ) := by
    refine hd_cont.comp ((continuous_const.sub continuous_id).continuousOn) ?_
    intro s hs
    rcases hs with ⟨hs0, hsτ⟩
    exact ⟨by linarith, by linarith [hτ.2]⟩
  have hderiv_affine : ∀ s : ℝ, HasDerivAt (fun t : ℝ => τ - t) (-1) s := by
    intro s
    have hsub := (hasDerivAt_const (x := s) (c := τ)).sub (hasDerivAt_id (x := s))
    have hfun : ((fun _ : ℝ => τ) - id) = fun t : ℝ => τ - t := by
      funext t
      simp [Pi.sub_apply]
    have hderiv : (0 : ℝ) - 1 = (-1 : ℝ) := by norm_num
    simpa [hfun, hderiv] using hsub
  have hg_deriv_Ico : ∀ s ∈ Set.Ico (0 : ℝ) τ,
      HasDerivWithinAt g (fprime s) (Set.Ici s) s := by
    intro s hs
    by_cases hszero : s = 0
    · subst s
      have hτpos : 0 < τ := hs.2
      have hL0 : HasDerivAt (fun t : ℝ => τ - t) (-1) 0 := hderiv_affine 0
      have hLU : HasDerivWithinAt (fun t : ℝ => τ - t) (-1)
          (Set.Icc (0 : ℝ) τ) 0 :=
        hL0.hasDerivWithinAt.mono (Set.subset_univ _)
      have hmap : MapsTo (fun t : ℝ => τ - t) (Set.Icc (0 : ℝ) τ)
          (profileTimeInterval T) := by
        intro t ht
        rcases ht with ⟨ht0, htτ⟩
        exact ⟨by linarith, by linarith [hτ.2]⟩
      have hcomp : HasDerivWithinAt (d ∘ (fun t : ℝ => τ - t))
          ((-1 : ℝ) • (((D.Tfam τ)†) (d τ))) (Set.Icc (0 : ℝ) τ) 0 :=
        HasDerivWithinAt.scomp_of_eq (x := (0 : ℝ)) (h := fun t : ℝ => τ - t)
          (hd_at τ hτ) hLU hmap (by norm_num : τ = (fun t : ℝ => τ - t) 0)
      have hmemIcc : Set.Icc (0 : ℝ) τ ∈ 𝓝[Set.Ici (0 : ℝ)] 0 :=
        Icc_mem_nhdsGE_of_mem (show (0 : ℝ) ∈ Set.Ico 0 τ from ⟨le_rfl, hτpos⟩)
      have hres := hcomp.mono_of_mem_nhdsWithin hmemIcc
      simpa [g, fprime, Function.comp_def] using hres
    · have hs0pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hszero)
      have hts0 : 0 < τ - s := by linarith [hs.2]
      have htsT : τ - s < T + 1 := by linarith [hs.1, hτ.2]
      have htsUI : τ - s ∈ profileTimeInterval T := ⟨le_of_lt hts0, le_of_lt htsT⟩
      have hmem : profileTimeInterval T ∈ 𝓝 (τ - s) := by
        simpa [profileTimeInterval] using Icc_mem_nhds hts0 htsT
      have hdAt : HasDerivAt d (((D.Tfam (τ - s))†) (d (τ - s))) (τ - s) :=
        (hd_at (τ - s) htsUI).hasDerivAt hmem
      have hcomp := HasDerivAt.scomp (x := s) hdAt (hderiv_affine s)
      have hcomp' : HasDerivAt g (fprime s) s := by
        simpa [g, fprime, Function.comp_def] using hcomp
      exact hcomp'.hasDerivWithinAt.mono (Set.subset_univ _)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) τ, ‖fprime s‖ ≤ M * ‖g s‖ := by
    intro s hs
    by_cases hszero : s = 0
    · subst s
      have hg0' : g 0 = 0 := by simpa [g] using hdτ
      simp [fprime, hg0']
    · have hs0pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hszero)
      have hts0 : 0 < τ - s := by linarith [hs.2]
      have htsT : τ - s < T + 1 := by linarith [hs.1, hτ.2]
      have htsUI : τ - s ∈ profileTimeInterval T := ⟨le_of_lt hts0, le_of_lt htsT⟩
      have h := hM (τ - s) htsUI (g s)
      have hnorm : ‖(-1 : ℝ) • (((D.Tfam (τ - s))†) (g s))‖ =
          ‖((D.Tfam (τ - s))†) (g s)‖ := by
        rw [norm_smul]
        norm_num
      simp only [fprime, hnorm]
      exact h
  have hg0 : g 0 = 0 := by
    simp only [g, sub_zero]
    exact hdτ
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := g) (f' := fprime) (K := M) (a := 0) (b := τ)
    hg_cont hg_deriv_Ico hg0 hbound
  have hgτ : g τ = 0 := hzero τ ⟨hτ.1, le_rfl⟩
  have hd0 : d 0 = 0 := by
    simpa [g] using hgτ
  have hfin : m3_backwardLp (μ := μ) hA 0 = ((D.Ufam τ 0)†) φLp := by
    have := sub_eq_zero.mp hd0
    simpa [d, w] using this
  simpa [φLp] using hfin

end RieszChaos.ProofsB
