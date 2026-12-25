module

public import RieszChaos.ProofsB.Mid.MidShiftedShellDomination
public import RieszChaos.ProofsB.N2.N2CentringBound

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000

/-- Actual centered A/LU, including the centering term, is bounded
by the physical enlarged-shell majorant evaluated at the jointly
shifted marks. Both unit and triangular weights are allowed. -/
theorem mid_shifted_impulse_domination {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ K C : ℝ,0≤K ∧ 0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ x y v w δ : Pos,∀ c B ν d : ℝ,0<c→c≤B→0<ν→4*B≤1→0≤d→d<1/2→α≤2-d→
      ∀ χ,SmoothCutoff χ→K*L^3*‖δ‖≤c/2→
      ∀ φ : ℝ→ℝ,(∀ u∈Icc 0 L,|φ u|≤1)→
      ‖∫ u in (0:ℝ)..L,φ u • centredKernel α f χ B c ν Φ (s+u) s (x,v) (y,w)‖ ≤
        midEnlargedImpulse α Φ s L B c (x,v+δ) (y,w+δ)+C*L*(shellJ B c : ℝ)*B^(1+d) := by
  obtain ⟨K,hK,H⟩ := mid_shifted_shell_domination hα hα2 hbase hframe
  obtain ⟨Cv,hCv,hV⟩ := measure_laterBall_le hbase hframe
  refine ⟨K,16*Cv,hK,by positivity,?_⟩
  intro s hs L hL hL1 x y v w δ c B ν d hc hcB hν hB4 hd hd2 hdα χ hχ hsmall φ hφ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let p : Phase := (x,v+δ)
  let z : Phase := (y,w+δ)
  let J := Finset.range (shellJ B c)
  let Ccent := Cv*16*(shellJ B c : ℝ)*B^(1+d)
  let a (j : ℕ) := 2*shellA B j
  let E (j : ℕ) (u : ℝ) := {z : Phase | ‖relPos Φ (s+u) s z p‖≤a j}
  let b (j : ℕ) (u : ℝ) := (E j u).indicator (fun _=>(a j)^(-α)) z
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have ha (j : ℕ) : 0<a j := by unfold a; positivity [shellA_pos hB j]
  have hb (j : ℕ) : Integrable (b j) τ := by
    let E' := {q : ℝ×Phase | ‖relPos Φ (s+clamp01 L q.1) s q.2 p‖≤a j}
    have hE' : MeasurableSet E' := measurableSet_visit_clamped_joint hframe hs hL.le hL1 p (a j)
    have hm : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
    let F (u : ℝ) := (E'.indicator (fun _=>(a j)^(-α))) (u,z)
    have hFm : Measurable F := (measurable_const.indicator hE').comp hm
    have hFI : Integrable F τ := (integrable_const ((a j)^(-α))).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun u=>by
        by_cases hu : (u,z)∈E'
        · simp [F,hu,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ha j).le _)]
        · simp [F,hu,Real.rpow_nonneg (ha j).le])
    refine hFI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [F,E',b,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  let G (u : ℝ) := (4:ℝ)^α*(∑ j∈J,b j u)+Ccent
  have hGI : Integrable G τ := ((integrable_finsetSum J (fun j _=>hb j)).const_mul _).add (integrable_const _)
  have hpoint : ∀ᵐ u ∂τ,‖φ u • centredKernel α f χ B c ν Φ (s+u) s (x,v) (y,w)‖≤G u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u∈Icc 0 L := ⟨hu.1.le,hu.2⟩
    have hT : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    have hraw := H s hs' L hL.le (by linarith [hs.2]) u hu' x y v w δ c B ν hc hcB hν hB4 χ hχ hsmall
    have hcen := norm_centring_le (by linarith [hα.1] : 0<α) hbase hframe hχ hB hc hν hcB hdα hd hd2 (by linarith) hT hs' hCv (hV s hs' (s+u) hT) (x,v)
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφ u hu')).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add hraw hcen)
  rw [intervalIntegral.integral_of_le hL.le]
  change ‖∫ u,φ u • centredKernel α f χ B c ν Φ (s+u) s (x,v) (y,w) ∂τ‖≤_
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hGI hpoint).trans_eq ?_)
  rw [show G=(fun u=>(4:ℝ)^α*(∑ j∈J,b j u)+Ccent) from rfl,
    integral_add ((integrable_finsetSum J (fun j _=>hb j)).const_mul _) (integrable_const _),
    integral_const_mul,integral_finsetSum _ (fun j _=>hb j),integral_const,smul_eq_mul]
  have hv : τ.real univ=L := by
    rw [measureReal_def]
    change ((volume.restrict (Ioc 0 L)) univ).toReal=L
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hL.le]
  rw [hv]
  have he (j : ℕ) : (∫ u,b j u ∂τ)=midBallImpulse α Φ s L (a j) p z := by
    rw [midBallImpulse,intervalIntegral.integral_of_le hL.le]
  simp_rw [he]
  unfold midEnlargedImpulse J a Ccent p z
  ring

end RieszChaos.ProofsB
