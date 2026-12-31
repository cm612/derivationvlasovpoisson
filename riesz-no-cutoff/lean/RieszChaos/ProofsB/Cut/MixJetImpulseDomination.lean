module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusVariation
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetVisit
public import RieszChaos.ProofsB.Mid.MidShiftedImpulseDomination

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal

set_option maxHeartbeats 650000 in
private theorem cut_mix_annulus_center_bound (D : CutTrial)
    {N : ℕ} (hN : 1 ≤ N) {B c nu d : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (hdα : D.α ≤ 2 - d) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (h2B : 2 * B ≤ 1)
    {r s : ℝ} (hr : r ∈ profileTimeInterval D.T) (hs : s ∈ profileTimeInterval D.T)
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hvisit : ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure (D.F N) s).real {z : Phase |
        ‖position (D.flow.Φ r s z) - position (D.flow.Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3)
    (z : Phase) :
    ‖centring D.α (D.F N) D.χ B c nu D.flow.Φ r s z‖ ≤ Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) := by
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s hs
  have hα := D.hα.pos
  have hχ := D.hχ
  let μ := vlasovMeasure (D.F N) s
  let E : ℕ → Set Phase := fun j => {w | ‖relPos D.flow.Φ r s z w‖ ≤ shellA B j}
  have hEmeas : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_relPos_row D.frame hr hs z (shellA B j)
  have hμE : ∀ j, μ.real (E j) ≤ Cv * (shellA B j) ^ (3 : ℕ) := by
    intro j
    have h := hvisit (shellA B j) (shellA_pos hB j) z
    have hset : E j = {w : Phase |
        ‖position (D.flow.Φ r s w) - position (D.flow.Φ r s z)‖ ≤ shellA B j} := by
      ext w
      simp only [E, Set.mem_ofPred_eq, relPos, norm_sub_rev]
    rw [hset]
    exact h
  have hraw_int : Integrable (fun w => rawKernel D.α D.χ B c nu D.flow.Φ r s z w) μ :=
    (integrable_const (c^(-D.α))).mono'
      ((measurable_rawKernel_fixed D.frame hr hs hχ hB hc hnu).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (norm_rawKernel_le_cpow hα hχ hB hc hnu hcB D.flow.Φ r s z))
  have hsum_int := integrable_shell_sum (μ := μ) (B := B) (d := d)
    (J := shellJ B c) (E := E) hB hEmeas
  have hnorm_le : ∀ w, ‖rawKernel D.α D.χ B c nu D.flow.Φ r s z w‖ ≤
      ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) w := by
    intro w
    have h := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hdα hα h2B D.flow.Φ r s z w
    refine h.trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [indicator_relPos_pair_left D.flow.Φ r s z (shellA B j) w]
  calc ‖centring D.α (D.F N) D.χ B c nu D.flow.Φ r s z‖
      ≤ ∫ w, ‖rawKernel D.α D.χ B c nu D.flow.Φ r s z w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) w) ∂μ :=
        integral_mono hraw_int.norm hsum_int hnorm_le
    _ ≤ Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) :=
        integral_shell_sum_le hB hd0 hdhalf hCv hEmeas hμE

set_option maxHeartbeats 750000 in
theorem cut_mix_shifted_impulse_domination (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) :
    ∃ K C : ℝ,0≤K ∧ 0≤C ∧ ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤1→
      ∀ x y v w δ : Pos,∀ c B ν d : ℝ,0<c→c≤B→0<ν→4*B≤1→0≤d→d<1/2→D.α≤2-d→
      K*L^3*‖δ‖≤c/2→
      ∀ φ : ℝ→ℝ,(∀ u∈Icc 0 L,|φ u|≤1)→
      ‖∫ u in (0:ℝ)..L,φ u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s (x,v) (y,w)‖ ≤
        midEnlargedImpulse D.α D.flow.Φ s L B c (x,v+δ) (y,w+δ)+C*L*(shellJ B c : ℝ)*B^(1+d) := by
  obtain ⟨K,hK,H⟩ := cut_mix_shifted_shell_domination D.hα hα2 (cut_path_trial D).field_boundedLipschitz D.frame
  obtain ⟨Cv,hCv,hV⟩ := cut_mix_one_radius D hm
    (fun N hN => cut_mix_canonical_measure_preserving D hm N hN)
  have hball N (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
      (r : ℝ) (hr : r ∈ profileTimeInterval D.T) (a : ℝ) (ha : 0 < a) (p : Phase) :
      (vlasovMeasure (D.F N) s).real
        {z : Phase | ‖position (D.flow.Φ r s z)-position (D.flow.Φ r s p)‖≤a} ≤ Cv*a^3 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hV N hN s hs r hr (position (D.flow.Φ r s p)) a ha)
  refine ⟨K,16*Cv,hK,by positivity,?_⟩
  intro N hN s hs L hL hL1 x y v w δ c B ν d hc hcB hν hB4 hd hd2 hdα hsmall φ hφ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let p : Phase := (x,v+δ)
  let z : Phase := (y,w+δ)
  let J := Finset.range (shellJ B c)
  let Ccent := Cv*16*(shellJ B c : ℝ)*B^(1+d)
  let a (j : ℕ) := 2*shellA B j
  let E (j : ℕ) (u : ℝ) := {z : Phase | ‖relPos D.flow.Φ (s+u) s z p‖≤a j}
  let b (j : ℕ) (u : ℝ) := (E j u).indicator (fun _=>(a j)^(-D.α)) z
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have hb (j : ℕ) : Integrable (b j) τ := by
    let E' := {q : ℝ×Phase | ‖relPos D.flow.Φ (s+clamp01 L q.1) s q.2 p‖≤a j}
    have hE' : MeasurableSet E' := measurableSet_visit_clamped_joint D.frame hs hL.le hL1 p (a j)
    have hm : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
    let F (u : ℝ) := (E'.indicator (fun _=>(a j)^(-D.α))) (u,z)
    have hFm : Measurable F := (measurable_const.indicator hE').comp hm
    have hFI : Integrable F τ := (integrable_const ((a j)^(-D.α))).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun u=>by
        by_cases hu : (u,z)∈E'
        · simp [F,hu,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ha j).le _)]
        · simp [F,hu,Real.rpow_nonneg (ha j).le])
    refine hFI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [F,E',b,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  let G (u : ℝ) := (4:ℝ)^D.α*(∑ j∈J,b j u)+Ccent
  have hGI : Integrable G τ := ((integrable_finsetSum J (fun j _=>hb j)).const_mul _).add (integrable_const _)
  have hpoint : ∀ᵐ u ∂τ,‖φ u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s (x,v) (y,w)‖≤G u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u∈Icc 0 L := ⟨hu.1.le,hu.2⟩
    have hT : s+u∈profileTimeInterval D.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    have hraw := H s hs' L hL.le (by linarith [hs.2]) u hu' x y v w δ c B ν hc hcB hν hB4 D.χ D.hχ hsmall
    have hcen := cut_mix_annulus_center_bound D hN hB hc hν hcB hdα hd hd2 (by linarith)
      hT hs' hCv (hball N hN s hs' (s+u) hT) (x,v)
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφ u hu')).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add hraw hcen)
  rw [intervalIntegral.integral_of_le hL.le]
  change ‖∫ u,φ u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s (x,v) (y,w) ∂τ‖≤_
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hGI hpoint).trans_eq ?_)
  rw [show G=(fun u=>(4:ℝ)^D.α*(∑ j∈J,b j u)+Ccent) from rfl,
    integral_add ((integrable_finsetSum J (fun j _=>hb j)).const_mul _) (integrable_const _),
    integral_const_mul,integral_finsetSum _ (fun j _=>hb j),integral_const,smul_eq_mul]
  have hv : τ.real univ=L := by
    rw [measureReal_def]
    change ((volume.restrict (Ioc 0 L)) univ).toReal=L
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hL.le]
  rw [hv]
  have he (j : ℕ) : (∫ u,b j u ∂τ)=midBallImpulse D.α D.flow.Φ s L (a j) p z := by
    rw [midBallImpulse,intervalIntegral.integral_of_le hL.le]
  simp_rw [he]
  unfold midEnlargedImpulse J a Ccent p z
  ring

end RieszChaos.ProofsB
