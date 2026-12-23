module

public import VPFPChaos.Stops.Reductions
import VPFPChaos.Hierarchy.FrameShift

/-! The full clock, its exit mass, and the relation with singular particle lifetimes. -/

@[expose] public section

namespace VPFPChaos.Stops

open CoulombCutoff VPFPChaos.Hierarchy VPFPChaos.Dynkin MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

variable {I : Interaction}

/-- The full stop, the minimum of the auxiliary exit and the exponential clock. -/
noncomputable def zetaFull (D : ExitData I) (q : Samp (UH D.N × ℝ) D.N) : ℝ≥0∞ :=
  min (D.z1 (q.1.1, q.2)) (⨅ (t : ℝ≥0) (_ : q.1.2 ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t (q.1.1, q.2)), (t : ℝ≥0∞))

private theorem clock_mono (D : ExitData I) (p : Samp (UH D.N) D.N) :
    Monotone fun t : ℝ≥0 => Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p := by
  intro s t hst
  simp only [Aint_eq_primitive]
  let g := clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := intervalIntegrable_of_bdd
    (clockG_measurable D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont p)
    (fun u => by rw [Real.norm_of_nonneg (clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)]
                 exact clockG_le D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u) a b
  have hnon := intervalIntegral.integral_nonneg (μ:=volume) (NNReal.coe_le_coe.mpr hst)
    (fun u _ => clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)
  change (∫ u in (0:ℝ)..(s:ℝ), g u) ≤ ∫ u in (0:ℝ)..(t:ℝ), g u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)]
  linarith

private theorem clock_before_iff (D : ExitData I) (p : Samp (UH D.N) D.N) (e : ℝ) (T : ℝ≥0) :
    ((T:ℝ≥0∞) < ⨅ (t : ℝ≥0) (_ : e ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p), (t : ℝ≥0∞)) ↔
      Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr T p < e := by
  let a := fun t : ℝ≥0 => Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p
  let S := {t : ℝ≥0 | e ≤ a t}
  have hc : Continuous a := by
    have h := (Aint_continuous_u D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont p).comp NNReal.continuous_coe
    simpa [a, Function.comp_def] using h
  constructor
  · intro h
    by_contra! he
    exact (not_le.mpr h) (iInf₂_le T he)
  · intro h
    by_cases hn : S.Nonempty
    · have hs : IsClosed S := isClosed_le continuous_const hc
      have hm := hs.csInf_mem hn ⟨0,fun t _ => by positivity⟩
      have hlt : T < sInf S := by
        by_contra! hle
        have he := clock_mono D p hle
        change e ≤ a (sInf S) at hm
        change a _ ≤ a _ at he
        linarith
      have heq : ((sInf S : ℝ≥0):ℝ≥0∞) = ⨅ (t : ℝ≥0) (_ : e ≤ a t), (t : ℝ≥0∞) := ENNReal.coe_sInf hn
      rw [← heq]
      exact ENNReal.coe_lt_coe.mpr hlt
    · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      have htop : (⨅ (t : ℝ≥0) (_ : e ≤ a t), (t : ℝ≥0∞)) = ⊤ := by
        simp only [iInf_eq_top]
        intro t ht
        have hm : t ∈ S := ht
        rw [he] at hm
        exact (Set.notMem_empty _ hm).elim
      rw [htop]
      exact ENNReal.coe_lt_top

/-- The mass lost by the surviving law is precisely the exit probability of the full stop. -/
theorem totalExit_eq (D : ExitData I) :
    D.totalExit = (Pr (N := D.N) (D.ν.prod (ProbabilityTheory.expMeasure 1)) D.W) {q | zetaFull D q ≤ (D.T : ℝ≥0∞)} := by
  classical
  let a := Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T
  let P' : Measure (Samp (UH D.N × ℝ) D.N) := Pr (D.ν.prod (expMeasure 1)) D.W
  let S : Set (Samp (UH D.N) D.N × ℝ) := {y | (D.T:ℝ≥0∞) < D.z1 y.1 ∧ a y.1 < y.2}
  letI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have ha : Measurable a := by
    have hstop := isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
    exact (Aint_adapted D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont D.hZ.adapted hstop D.T).mono (filt_le _) le_rfl
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const (D.measurable_z1.comp measurable_fst)).inter
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd)
  let Φe : Samp (UH D.N × ℝ) D.N ≃ᵐ Samp (UH D.N) D.N × ℝ :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl (UH D.N)).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hPP : MeasurePreserving Φe P' (D.P.prod (expMeasure 1)) := by
    have h1 := measurePreserving_prodAssoc D.ν (expMeasure 1) (Measure.pi fun _ : Fin D.N => D.W)
    have h2 : MeasurePreserving (Prod.map id Prod.swap)
        (D.ν.prod ((expMeasure 1).prod (Measure.pi fun _ : Fin D.N => D.W)))
        (D.ν.prod ((Measure.pi fun _ : Fin D.N => D.W).prod (expMeasure 1))) :=
      (MeasurePreserving.id D.ν).prod Measure.measurePreserving_swap
    have h3 := (measurePreserving_prodAssoc D.ν (Measure.pi fun _ : Fin D.N => D.W) (expMeasure 1)).symm
    exact h3.comp (h2.comp h1)
  have hs : {q | (D.T:ℝ≥0∞) < zetaFull D q} = Φe ⁻¹' S := by
    ext q
    change (D.T:ℝ≥0∞) < zetaFull D q ↔ (D.T:ℝ≥0∞) < D.z1 (q.1.1,q.2) ∧ a (q.1.1,q.2) < q.1.2
    rw [zetaFull,lt_min_iff,clock_before_iff]
  have hmass : P' {q | (D.T:ℝ≥0∞) < zetaFull D q} = D.mu (le_refl D.N) D.T univ := by
    rw [hs,hPP.measure_preimage_equiv S,Measure.prod_apply hSm]
    have hE := E_eq_mu D (le_refl D.N) D.T (h:=fun _ => 1) measurable_const
    simp only [lintegral_const,one_mul] at hE
    rw [hE]
    unfold ExitData.E
    refine lintegral_congr fun p => ?_
    by_cases hp : (D.T:ℝ≥0∞) < D.z1 p
    · have hf : Prod.mk p ⁻¹' S = Ioi (a p) := by ext e; simp [S,hp]
      rw [hf,if_pos hp,mul_one,ExitData.surv]
      have h := expMeasure_real_Ioi (Aint_nonneg' D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.T p)
      rw [measureReal_def] at h
      rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hf : Prod.mk p ⁻¹' S = ∅ := by ext e; simp [S,hp]
      rw [hf,measure_empty,if_neg hp]
  have hcompl : {q | zetaFull D q ≤ (D.T:ℝ≥0∞)} = {q | (D.T:ℝ≥0∞) < zetaFull D q}ᶜ := by ext q; simp
  unfold ExitData.totalExit
  change _ = P' _
  rw [hcompl,measure_compl (hs ▸ (hSm.preimage Φe.measurable)) (measure_ne_top P' _),hmass]
  simp [P',Pr,Measure.prod_apply,measure_univ]

/-- The first stop never lies beyond the lifetime. -/
theorem z1_le_lifetime (D : ExitData I) : ∀ᵐ p ∂D.P, D.z1 p ≤ lifetime I p.2 p.1.1 := by
  by_cases hN : 2 ≤ D.N
  · have hr := rStarE_pos D.N hN I.ε
    filter_upwards [regProcess_eq_solOf I D.hK (by linarith : 0 < rStarE D.N I.ε/2) D.hW D.hZ] with p hp
    by_contra! h
    have hfin : lifetime I p.2 p.1.1 ≠ ⊤ := ne_top_of_lt h
    let t := (lifetime I p.2 p.1.1).toNNReal
    have he : (t:ℝ≥0∞) = lifetime I p.2 p.1.1 := ENNReal.coe_toNNReal hfin
    have hsep : ∀ u ≤ t, IsSep I (rStarE D.N I.ε/2) (D.Zr u p) := by
      intro u hu
      have hlt := (ENNReal.coe_le_coe.mpr hu).trans_lt (he.symm ▸ h)
      have hg := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p u hlt
      exact (isSep_iff_perDist I _ _).mpr fun i j hij => (show rStarE D.N I.ε/2 < rStarE D.N I.ε by linarith).trans (hg.1 i j hij)
    exact (lt_irrefl _ (he ▸ (hp _ hsep).1))
  · have hN1 : D.N = 1 := by have := NeZero.ne D.N; omega
    filter_upwards with p
    have hz : D.z1 p = 0 := by
      by_contra h
      have h0 : ((0:ℝ≥0):ℝ≥0∞) < D.z1 p := by simpa using bot_lt_iff_ne_bot.mpr h
      let i : Fin D.N := ⟨0,by omega⟩
      have hg := (good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p 0 h0).2.1 i
      have hL : Lg D.N = 0 := by rw [Lg,hN1]; simp
      rw [hL,Real.sqrt_zero,mul_zero] at hg
      exact not_lt_of_ge (norm_nonneg _) hg
    rw [hz]
    exact zero_le

private theorem particle_shift {I : Interaction} {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z : Config N} {T : ℝ≥0} {Z : ℝ → Config N} (h : IsParticleSol I w z T Z) (A B : Pos) :
    IsParticleSol I w (fun i => ((z i).1+A,(z i).2+B)) T
      (fun t i => ((Z t i).1+A+t • B,(Z t i).2+B)) := by
  let Z' := fun (t:ℝ) (i:Fin N) => ((Z t i).1+A+t • B,(Z t i).2+B)
  have hforce (t : ℝ) (i : Fin N) : force I N (Z' t) i = force I N (Z t) i := by
    unfold force Z'
    simp only [add_sub_add_right_eq_sub]
  have hc : ContinuousOn Z' (Icc (0:ℝ) T) := by
    apply continuousOn_pi.mpr
    intro i
    exact ((((continuous_fst.comp (continuous_apply i)).continuousOn.comp h.continuousOn (mapsTo_univ _ _)).add continuousOn_const).add
      ((continuous_id.smul continuous_const).continuousOn)).prodMk
      (((continuous_snd.comp (continuous_apply i)).continuousOn.comp h.continuousOn (mapsTo_univ _ _)).add continuousOn_const)
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · funext i
    simp [Z',h.start]
  · intro t ht i j hij
    simpa [Z',add_sub_add_right_eq_sub] using h.mem_collisionFree t ht i j hij
  · intro i
    change IntervalIntegrable (fun s => force I N (Z' s) i) volume 0 T
    simp_rw [hforce]
    exact h.intervalIntegrable_force i
  · intro i t ht
    have hvelc : ContinuousOn (fun s : ℝ => (Z s i).2) (Icc 0 t) :=
      ((show Continuous (fun z : Config N => (z i).2) by fun_prop).comp_continuousOn h.continuousOn).mono
        (show Icc (0:ℝ) t ⊆ Icc 0 (T:ℝ) from fun u hu => ⟨hu.1,hu.2.trans ht.2⟩)
    have hint : IntervalIntegrable (fun s : ℝ => (Z s i).2) volume 0 t :=
      hvelc.intervalIntegrable_of_Icc ht.1
    change (Z t i).1+A+t • B = (z i).1+A+ ∫ s in (0:ℝ)..t, (Z s i).2+B
    rw [intervalIntegral.integral_add hint (intervalIntegrable_const),intervalIntegral.integral_const,sub_zero,h.position i t ht]
    abel
  · intro i t ht
    change (Z t i).2+B = (z i).2+B+(∫ s in (0:ℝ)..t, force I N (Z' s) i)+_
    simp only [hforce]
    rw [h.velocity i t ht]
    abel

/-- The Galilean mark does not change the maximal existence time. -/
theorem lifetime_theta (I : Interaction) {N : ℕ} [NeZero N] (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) (Y B : Pos) :
    lifetime I w (thetaInit I N z Y B) = lifetime I w z := by
  by_cases ht : I.geom = .torus
  · simp [thetaInit,ht]
  have hw : I.geom = .whole := by cases hg : I.geom <;> simp_all
  rw [thetaInit_whole I hw]
  let A := -(z 0).1+Y
  have he : (fun i : Fin N => ((z i).1-(z 0).1+Y,(z i).2+B)) = fun i => ((z i).1+A,(z i).2+B) := by
    funext i
    dsimp [A]
    congr 1
    abel
  rw [he]
  unfold lifetime
  congr 1
  funext T
  have hiff : (∃ Z : ℝ → Config N, IsParticleSol I w (fun i => ((z i).1+A,(z i).2+B)) T Z) ↔
      ∃ Z : ℝ → Config N, IsParticleSol I w z T Z := by
    constructor
    · rintro ⟨Z,h⟩
      have hs := particle_shift h (-A) (-B)
      exact ⟨_,by simpa using hs⟩
    · rintro ⟨Z,h⟩
      exact ⟨_,particle_shift h A B⟩
  rw [hiff]

end VPFPChaos.Stops
