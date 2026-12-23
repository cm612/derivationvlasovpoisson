module
public import VPFPChaos.Stops.ExitClock
public import VPFPChaos.Stops.Mesh
public import VPFPChaos.Infra.ODE.RegKernel

/-! Repulsive first-distance exit: weighted fine mesh, retaining the exponential Coulomb energy gain. -/
@[expose] public section
namespace VPFPChaos.Stops
open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
open Classical
private theorem previous_mesh {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    ∃ m : ℕ, (m:ℝ)*δ < u ∧ u ≤ (m+1:ℝ)*δ := by
  let j : ℕ := ⌈u/δ⌉₊
  have hj : 1 ≤ j := Nat.ceil_pos.mpr (div_pos hu hδ)
  have hl : ((j-1:ℕ):ℝ) < u/δ := Nat.lt_ceil.mp (by omega)
  have hh : u/δ ≤ j := Nat.le_ceil _
  refine ⟨j-1,(lt_div_iff₀ hδ).mp hl,?_⟩
  rw [show ((j-1:ℕ):ℝ)+1 = (j:ℝ) by exact_mod_cast Nat.sub_add_cancel hj]
  exact (div_le_iff₀ hδ).mp hh

variable {I : Interaction} (D : ExitData I)

private theorem previous_stop_mesh (p : Samp (UH D.N) D.N) {δ : ℝ}
    (hδ : 0 < δ) (hp : 0 < D.z1 p) (hT : D.z1 p ≤ D.T) :
    ∃ m : ℕ, (m:ℝ) ≤ (D.T:ℝ)/δ ∧
      (((m:ℝ)*δ).toNNReal : ℝ≥0∞) < D.z1 p ∧
      ((D.z1 p).toNNReal:ℝ) - ((m:ℝ)*δ).toNNReal ≤ δ := by
  have hfin : D.z1 p ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
  have he : ((D.z1 p).toNNReal:ℝ≥0∞) = D.z1 p := ENNReal.coe_toNNReal hfin
  have hpos : 0 < (D.z1 p).toNNReal := by
    exact ENNReal.coe_pos.mp (he.symm ▸ hp)
  obtain ⟨m,hm,hm'⟩ := previous_mesh (NNReal.coe_pos.mpr hpos) hδ
  have hmc : (((m:ℝ)*δ).toNNReal:ℝ) = (m:ℝ)*δ := Real.coe_toNNReal _ (by positivity)
  have ht : (D.z1 p).toNNReal ≤ D.T := ENNReal.coe_le_coe.mp (he.symm ▸ hT)
  refine ⟨m,(le_div_iff₀ hδ).mpr (hm.le.trans (by exact_mod_cast ht)),?_,?_⟩
  · rw [← he]
    apply ENNReal.coe_lt_coe.mpr
    apply NNReal.coe_lt_coe.mp
    rw [hmc]
    exact hm
  · rw [hmc]
    linarith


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

/-- The exact positive Coulomb pole on a small neighbourhood, uniform over period translates. -/
private theorem repulsive_pole_lower (I : Interaction) (he : I.ε = 1) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧
      ∀ x : Pos, 0 < perDist I x → perDist I x ≤ r → I.c / perDist I x - B ≤ I.g x := by
  by_cases hw : I.geom = .whole
  · refine ⟨1,0,by norm_num,le_rfl,fun x hx _ => ?_⟩
    have h : perDist I x = ‖x‖ := by simp [perDist,hw,Geometry.periods]
    rw [h] at hx ⊢
    rw [I.g_whole hw x (norm_pos_iff.mp hx),he,one_mul,sub_zero]
  · have ht : I.geom = .torus := by cases h : I.geom <;> simp_all
    obtain ⟨r,hr,f,hfd,hf⟩ := I.g_singular ht
    have hs : closedBall (0 : Pos) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Pos) (r/2)).exists_bound_of_continuousOn
      (hfd.continuousOn.mono hs)
    refine ⟨r/2,|M|,by linarith,abs_nonneg _,fun x hx hxr => ?_⟩
    obtain ⟨y,hy,hd⟩ := (isClosed_periods I.geom).exists_infDist_eq_dist (periods_nonempty I) x
    have hdn : perDist I x = ‖x-y‖ := by rw [perDist,hd,dist_eq_norm]
    rw [hdn] at hx hxr ⊢
    have hy' : y ∈ Geometry.lattice := by simpa [ht,Geometry.periods] using hy
    have hg := I.g_periodic ht (x-y) y hy'
    rw [sub_add_cancel] at hg
    rw [hg,hf (x-y) (hs (mem_closedBall_zero_iff.mpr hxr)) (norm_pos_iff.mp hx),he,one_mul]
    have hM' := hM (x-y) (mem_closedBall_zero_iff.mpr hxr)
    rw [Real.norm_eq_abs] at hM'
    linarith [neg_abs_le (f (x-y)),le_abs_self M]

private theorem lam_lower {I : Interaction} (D : ExitData I) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.l0 / 2 ≤ lam D.l0 D.κ (t : ℝ) := by
  have htR : (t : ℝ) ≤ (D.T : ℝ) := NNReal.coe_le_coe.2 ht
  have hkT : D.κ * (t : ℝ) ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left htR D.hκ
    linarith [D.hT]
  unfold lam
  have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-D.κ * (t : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h3 := mul_le_mul_of_nonneg_left (h2 ▸ h1) D.hl0.le
  linarith

private theorem pair_energy {I : Interaction} (D : ExitData I) (hε : I.ε = 1)
    (hN : 2 ≤ D.N) (B : ℝ) (hB : 0 ≤ B)
    (r : ℝ) (hpole : ∀ x : Pos, 0 < perDist I x → perDist I x ≤ r → I.c/perDist I x-B ≤ I.g x)
    (hr : 2*rStarE D.N I.ε ≤ r) (hL : 4*B ≤ I.c * Lg D.N^2)
    (z : Fin 2 → Phase) (hz : z ∈ Aset I.ε I.geom D.N D.A 2)
    (hz' : rd I.geom (z 0).1 (z 1).1 ≤ 2*rStarE D.N I.ε) :
    (∑ i, ‖(z i).2‖^2) + I.c/2*Lg D.N^2 ≤ Hk I D.N z := by
  have hN0 : (0:ℝ) < D.N := by exact_mod_cast (by omega : 0 < D.N)
  have hN1 : (1:ℝ) ≤ D.N := by exact_mod_cast (by omega : 1 ≤ D.N)
  have hp := rStarE_pos D.N hN I.ε
  have hd : 0 < rd I.geom (z 0).1 (z 1).1 := hp.trans (hz.1 0 1 (by decide))
  have hlow := hpole ((z 0).1-(z 1).1) hd (hz'.trans hr)
  have hdv : rd I.geom (z 0).1 (z 1).1 ≤ 2*((D.N:ℝ)*Lg D.N^2)⁻¹ := by
    simpa [rStarE,hε,Lg] using hz'
  have hLi : 0 < Lg D.N := Real.log_pos (by exact_mod_cast hN)
  have hc := I.c_pos
  have hInv : ((D.N:ℝ)*Lg D.N^2)/2 ≤ (rd I.geom (z 0).1 (z 1).1)⁻¹ := by
    have htmp := inv_anti₀ hd hdv
    rw [mul_inv_rev,inv_inv] at htmp; simpa [div_eq_mul_inv] using htmp
  change I.c / rd I.geom (z 0).1 (z 1).1 - B ≤ _ at hlow
  have h2 : I.c*((D.N:ℝ)*Lg D.N^2)/2-B ≤ I.g ((z 0).1-(z 1).1) := by
    rw [div_eq_mul_inv] at hlow
    linarith [mul_le_mul_of_nonneg_left hInv hc.le]
  have hBN : B/(D.N:ℝ) ≤ B := div_le_self hB hN1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/(D.N:ℝ) by positivity)
  have h4 : 2/(D.N:ℝ)*(I.c*((D.N:ℝ)*Lg D.N^2)/2-B) =
      I.c*Lg D.N^2-2*(B/(D.N:ℝ)) := by field_simp
  rw [h4] at h3
  unfold Hk
  simp [Fin.sum_univ_two]
  linarith

private noncomputable def hitKern (G : Geometry) (r : ℝ) (z : Fin 2 → Phase) : ℝ≥0∞ :=
    if rd G (z 0).1 (z 1).1 ≤ r then 1 else 0

private theorem hit_measurable (G : Geometry) (r : ℝ) : Measurable (hitKern G r) := by
  unfold hitKern
  exact Measurable.ite (measurableSet_le (measurable_rd_fn G) measurable_const) measurable_const measurable_const

private theorem hit_translate (G : Geometry) (r : ℝ) (a : Pos) (z : Fin 2 → Phase) :
    hitKern G r (translate a z) = hitKern G r z := by
  simp only [hitKern,translate,rd_add_common]

private noncomputable def exitPairConst (l0 C0 : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C0^2) ^ (1/256:ℝ) *
    (pairConst l0 * volume (Metric.closedBall (0 : Pos) 1)) ^ (255/256:ℝ)

private theorem exitPairConst_finite {l0 C0 : ℝ} (hl : 0 < l0) : exitPairConst l0 C0 ≠ ⊤ := by
  unfold exitPairConst
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (pairConst_ne_top hl) measure_closedBall_lt_top.ne))

private theorem pair_hit_bound {I : Interaction} (D : ExitData I) (hε : I.ε = 1)
    (hN : 2 ≤ D.N) (B : ℝ) (hB : 0 ≤ B)
    (r : ℝ) (hpole : ∀ x : Pos, 0 < perDist I x → perDist I x ≤ r → I.c/perDist I x-B ≤ I.g x)
    (hr : 2*rStarE D.N I.ε ≤ r) (hr1 : 2*rStarE D.N I.ε ≤ 1) (hL : 4*B ≤ I.c * Lg D.N^2)
    (ι : Fin 2 → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.E t (fun z => hitKern I.geom (2*rStarE D.N I.ε) (fun i => z (ι i))) ≤
      exitPairConst D.l0 D.C0 * ENNReal.ofReal (Real.exp (-D.l0*I.c*Lg D.N^2/1024)) := by
  let h := hitKern I.geom (2*rStarE D.N I.ε)
  let h1 := hitKern I.geom 1
  let e := Real.exp (-D.l0*I.c*Lg D.N^2/1020)
  have hk : (0:ℕ)<2 := by decide
  have hd := dual_relabel D hk ι hι ht (hit_measurable I.geom (2*rStarE D.N I.ε)) (hit_translate I.geom (2*rStarE D.N I.ε))
  have hpt : ∀ z ∈ Aset I.ε I.geom D.N D.A 2,
      h z ^ (256/255:ℝ) * ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1/255:ℝ)) ≤
        ENNReal.ofReal e * (h1 z * ENNReal.ofReal (freeW I.geom D.l0 hk z)) := by
    intro z hz
    by_cases hh : rd I.geom (z 0).1 (z 1).1 ≤ 2*rStarE D.N I.ε
    · have hh1 := hh.trans hr1
      have hH := pair_energy D hε hN B hB r hpole hr hL z hz hh
      have hX : 0 ≤ ∑ i, ‖(z i).2‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hΩ := omegaFac_pos I.geom hk z
      have hlo := lam_lower D ht
      have hlam0 : 0 ≤ lam D.l0 D.κ (t:ℝ) := by linarith [D.hl0]
      have hY : 0 ≤ I.c/2*Lg D.N^2 := by have := I.c_pos; positivity
      have h1m := mul_le_mul_of_nonneg_left hH hlam0
      have h2m := mul_le_mul_of_nonneg_right hlo hX
      have h3m := mul_le_mul_of_nonneg_right hlo hY
      have hexp : Real.exp (lam D.l0 D.κ (t:ℝ) * Hk I D.N z * (-(1/255:ℝ))) ≤
          e * Real.exp (-(D.l0/2) * ∑ i, ‖(z i).2‖^2 / 255) := by
        unfold e
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        rw [← Finset.sum_div]
        nlinarith only [h1m,h2m,h3m]
      have hw : (wk I D.N hk D.l0 D.κ t z) ^ (-(1/255:ℝ)) ≤
          e * freeW I.geom D.l0 hk z := by
        unfold wk freeW
        rw [Real.mul_rpow hΩ.le (Real.exp_pos _).le, ← Real.exp_mul]
        calc _ ≤ omegaFac I.geom hk z ^ (-(1/255:ℝ)) *
            (e * Real.exp (-(D.l0/2) * ∑ i, ‖(z i).2‖^2 / 255)) :=
                mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hΩ.le _)
             _ = _ := by ring
      simp only [h,h1,hitKern,if_pos hh,if_pos hh1,ENNReal.one_rpow,one_mul]
      rw [ENNReal.ofReal_rpow_of_pos (wk_pos I D.N hk D.l0 D.κ (t:ℝ) z),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hw
    · simp [h,hitKern,hh,ENNReal.zero_rpow_of_pos (show (0:ℝ) < 256/255 by norm_num)]
  have hint : (∫⁻ z in Aset I.ε I.geom D.N D.A 2, h z ^ (256/255:ℝ) *
      ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1/255:ℝ))) ≤
      ENNReal.ofReal e * (pairConst D.l0 * volume (Metric.closedBall (0:Pos) 1)) := by
    let φ : ℝ → ℝ≥0∞ := fun x => if x ≤ 1 then 1 else 0
    have hm : Measurable φ := Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
    have hφ : (∫⁻ x : Pos, φ ‖x‖) = volume (closedBall (0:Pos) 1) := by
      rw [show (fun x : Pos => φ ‖x‖) = (closedBall (0:Pos) 1).indicator (fun _ => (1:ℝ≥0∞)) by
        funext x; simp [φ,Set.indicator_apply, mem_closedBall_zero_iff]]
      rw [lintegral_indicator isClosed_closedBall.measurableSet,lintegral_const,one_mul,Measure.restrict_apply_univ]
    calc _ ≤ ∫⁻ z in Aset I.ε I.geom D.N D.A 2, ENNReal.ofReal e *
            (h1 z * ENNReal.ofReal (freeW I.geom D.l0 hk z)) := lintegral_mono_ae
              ((ae_restrict_iff' (measurableSet_Aset _ _ _ _ _)).2 (ae_of_all _ hpt))
         _ ≤ ∫⁻ z, ENNReal.ofReal e * (h1 z * ENNReal.ofReal (freeW I.geom D.l0 hk z)) :=
              setLIntegral_le_lintegral _ _
         _ = ENNReal.ofReal e * ∫⁻ z, h1 z * ENNReal.ofReal (freeW I.geom D.l0 hk z) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
         _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ zero_le
              have hp := pair_free_integral I.geom hm D.l0 D.hl0 hk
              rw [hφ] at hp
              exact hp
  refine hd.trans ?_
  have hpow := ENNReal.rpow_le_rpow hint (show (0:ℝ) ≤ 255/256 by norm_num)
  refine (mul_le_mul_of_nonneg_left hpow zero_le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),← Real.exp_mul]
  unfold exitPairConst
  rw [show (-D.l0*I.c*Lg D.N^2/1020)*(255/256:ℝ) = -D.l0*I.c*Lg D.N^2/1024 by ring]
  exact le_of_eq (by ring)

/-- A weighted fine-mesh proof of the repulsive exit.  The polynomially larger
mesh cost is absorbed by the Coulomb factor exp(-c l0 (log N)^2/1024). -/
theorem exit_R_repulsive (hε : I.ε = 1) (l0 C0 : ℝ) :
    ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by
  intro M hM T0
  by_cases hl0 : 0 < l0
  · obtain ⟨r,B,hr,hB,hpole⟩ := repulsive_pole_lower I hε
    have hc := I.c_pos
    let P := exitPairConst l0 C0
    have hP := exitPairConst_finite (C0:=C0) hl0
    let Z : ℝ := max 1 (max (4*B/I.c) (8192/(l0*I.c)))
    have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop Z
    have hnat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max 2 (max (2/r) (2*M)))
    obtain ⟨N0,hN0⟩ := eventually_atTop.1 (hlog.and hnat)
    refine ⟨P.toReal*((T0:ℝ)+1),N0,fun D hl hC0 hMD hT hN => ?_⟩
    let n : ℝ := D.N
    have hn : 2 ≤ n := (le_max_left _ _).trans (hN0 D.N hN).2
    have hn0 : 0 < n := by linarith
    have hn1 : 1 ≤ n := by linarith
    have hN2 : 2 ≤ D.N := by exact_mod_cast (show 2 ≤ (D.N:ℝ) from hn)
    have hlogn : Z ≤ Lg D.N := (hN0 D.N hN).1
    have hLg1 : 1 ≤ Lg D.N := (le_max_left _ _).trans hlogn
    have hLg0 : 0 ≤ Lg D.N := by linarith
    have hlogrep : 4*B/I.c ≤ Lg D.N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogn)
    have hlogexp : 8192/(l0*I.c) ≤ Lg D.N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hlogn)
    have hMlarge : 2*M ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (hN0 D.N hN).2)
    have hrlarge : 2/r ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (hN0 D.N hN).2)
    have hlogle : Lg D.N ≤ n := by
      unfold Lg n
      linarith [Real.log_le_sub_one_of_pos hn0]
    have hrStar : rStarE D.N I.ε = (n*Lg D.N^2)⁻¹ := by simp [rStarE,hε,n,Lg]
    have hS0 : 0 < rStarE D.N I.ε := rStarE_pos D.N hN2 _
    have hSle : rStarE D.N I.ε ≤ n⁻¹ := by
      rw [hrStar]
      apply inv_anti₀ hn0
      nlinarith [mul_nonneg hn0.le (show 0 ≤ Lg D.N^2-1 by nlinarith)]
    have hSge : (n^3)⁻¹ ≤ rStarE D.N I.ε := by
      rw [hrStar]
      apply inv_anti₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLg0 hlogle 2) hn0.le]
    have hrS : 2*rStarE D.N I.ε ≤ r := by
      have hh := (div_le_iff₀ hr).mp hrlarge
      have h : 2/n ≤ r := (div_le_iff₀ hn0).mpr (by linarith)
      rw [div_eq_mul_inv] at h
      linarith
    have hr1 : 2*rStarE D.N I.ε ≤ 1 := by
      have h : 2/n ≤ 1 := (div_le_iff₀ hn0).mpr (by simpa using hn)
      rw [div_eq_mul_inv] at h
      linarith
    have hLgB : 4*B ≤ I.c*Lg D.N^2 := by
      have h := (div_le_iff₀ hc).mp hlogrep
      nlinarith [mul_nonneg hc.le (show 0 ≤ Lg D.N^2-Lg D.N by nlinarith)]
    have hDlarge : rStarE D.N I.ε < Dd D.N ^ 2 := by
      refine hSle.trans_lt ?_
      change n⁻¹ < (n^(-(3/8:ℝ)))^2
      rw [← Real.rpow_two,← Real.rpow_mul hn0.le]
      norm_num
      rw [← Real.rpow_neg_one n]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    let δ : ℝ := (n^5)⁻¹
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hstep : 2*δ*D.M*Real.sqrt (Lg D.N) ≤ rStarE D.N I.ε := by
      have hsq : Real.sqrt (Lg D.N) ≤ n := ((Real.sqrt_le_self_iff).mpr (Or.inr hLg1)).trans hlogle
      have hM0 : 0 ≤ D.M := by rw [hMD]; linarith
      have h1 : 2*D.M*Real.sqrt (Lg D.N) ≤ n^2 := by
        rw [hMD]
        have := mul_le_mul hMlarge hsq (Real.sqrt_nonneg _) hn0.le
        nlinarith
      refine le_trans ?_ hSge
      calc _ ≤ δ*n^2 := by nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
           _ = _ := by dsimp [δ]; field_simp
    have hExp : Real.exp (-D.l0*I.c*Lg D.N^2/1024) ≤ n^(-8:ℝ) := by
      rw [hl,Real.rpow_def_of_pos hn0]
      change Real.exp (-l0*I.c*Lg D.N^2/1024) ≤ Real.exp (Lg D.N*(-8))
      apply Real.exp_le_exp.2
      have h := (div_le_iff₀ (mul_pos hl0 hc)).mp hlogexp
      nlinarith [mul_le_mul_of_nonneg_left h hLg0]
    let K := ⌊(T0:ℝ)*n^5⌋₊+1
    let s (k : Fin K) : ℝ≥0 := ((k:ℕ):ℝ)*δ |>.toNNReal
    let F (k : Fin K) (i j : Fin D.N) (p : Samp (UH D.N) D.N) : ℝ≥0∞ :=
      if i ≠ j ∧ s k ≤ D.T ∧ (s k:ℝ≥0∞) < D.z1 p then
        ENNReal.ofReal (D.surv (s k) p) * hitKern I.geom (2*rStarE D.N I.ε)
          ![D.Zr (s k) p i,D.Zr (s k) p j] else 0
    have hFm (k : Fin K) (i j : Fin D.N) : Measurable (F k i j) := by
      have hZ := (D.hZ.adapted (s k)).mono (filt_le (s k)) le_rfl
      apply Measurable.ite
      · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_lt measurable_const D.measurable_z1))
      · apply (ENNReal.measurable_ofReal.comp (D.measurable_surv _)).mul
        apply (hit_measurable _ _).comp
        apply measurable_pi_lambda
        intro k'
        fin_cases k'
        · exact (measurable_pi_apply i).comp hZ
        · exact (measurable_pi_apply j).comp hZ
      · exact measurable_const
    have hFi (k : Fin K) (i j : Fin D.N) : ∫⁻ p, F k i j p ∂D.P ≤ P * ENNReal.ofReal (n^(-8:ℝ)) := by
      by_cases hij : i ≠ j
      · by_cases hs : s k ≤ D.T
        · have hι : Function.Injective (![i,j] : Fin 2 → Fin D.N) := by
            intro a b h; fin_cases a <;> fin_cases b <;> simp_all
          have he : (∫⁻ p, F k i j p ∂D.P) = D.E (s k) (fun z => hitKern I.geom (2*rStarE D.N I.ε) (fun l => z (![i,j] l))) := by
            unfold ExitData.E
            apply lintegral_congr
            intro p
            have heq : (i ≠ j ∧ s k ≤ D.T ∧ (s k:ℝ≥0∞) < D.z1 p) ↔ (s k:ℝ≥0∞) < D.z1 p := by tauto
            simp only [F,heq]
            congr 2
          rw [he]
          refine (pair_hit_bound D hε hN2 B hB r hpole hrS hr1 hLgB ![i,j] hι hs).trans ?_
          rw [hl,hC0]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hl ▸ hExp)) zero_le
        · simp [F,hs]
      · simp [F,hij]
    have hdom : ∀ᵐ p ∂D.P,
      (if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ BadR I.geom D.N (rStarE D.N I.ε) (D.Zr (D.z1 p).toNNReal p)
        then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0) ≤
        ∑ k : Fin K, ∑ i : Fin D.N, ∑ j : Fin D.N, F k i j p := by
      filter_upwards [rd_move D] with p hmove
      split_ifs with hh
      · obtain ⟨ht,hdisc,i,j,hij,hpair⟩ := hh
        have hpos : 0 < D.z1 p := by
          by_contra! hn
          have he : D.z1 p = 0 := le_antisymm hn zero_le
          rw [he,ENNReal.toNNReal_zero] at hpair
          exact hdisc (Or.inr ⟨i,j,hij,hpair.trans hDlarge.le⟩)
        obtain ⟨m,hm,hm',hm''⟩ := previous_stop_mesh D p hδ hpos ht
        have hm0 : (m:ℝ) ≤ (T0:ℝ)*n^5 := by
          dsimp [δ] at hm
          rw [div_inv_eq_mul] at hm
          exact hm.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hT) (by positivity))
        have hmK : m < K := Nat.lt_succ_of_le (Nat.le_floor hm0)
        let k : Fin K := ⟨m,hmK⟩
        have hkdef : s k = ((m:ℝ)*δ).toNNReal := rfl
        rw [← hkdef] at hm' hm''
        have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
        have he := ENNReal.coe_toNNReal hfin
        have hslt : s k ≤ (D.z1 p).toNNReal := ENNReal.coe_le_coe.mp (hm'.le.trans_eq he.symm)
        have hsT := hslt.trans (ENNReal.coe_le_coe.mp (he.trans_le ht))
        have hd := hmove (s k) (D.z1 p).toNNReal hslt he.le i j
        have hd' : rd I.geom (D.Zr (s k) p i).1 (D.Zr (s k) p j).1 ≤ 2*rStarE D.N I.ε := by
          have h1 := mul_le_mul_of_nonneg_right hm'' (show 0 ≤ 2*D.M*Real.sqrt (Lg D.N) by
            have := D.hM; positivity)
          linarith [abs_sub_le_iff.mp hd,hstep]
        have hsurv : D.surv (D.z1 p).toNNReal p ≤ D.surv (s k) p := by
          unfold ExitData.surv
          exact Real.exp_le_exp.mpr (neg_le_neg (clock_mono D p hslt))
        calc _ ≤ F k i j p := by
              have hcond : i ≠ j ∧ s k ≤ D.T ∧ (s k:ℝ≥0∞) < D.z1 p := ⟨hij,hsT,hm'⟩
              simp only [F,if_pos hcond,hitKern,Matrix.cons_val_zero,
                Matrix.cons_val_one,hd',if_true,mul_one]
              exact ENNReal.ofReal_le_ofReal hsurv
             _ ≤ ∑ k : Fin K, ∑ i : Fin D.N, ∑ j : Fin D.N, F k i j p := by
               calc F k i j p ≤ ∑ j, F k i j p := Finset.single_le_sum (f:=fun j : Fin D.N => F k i j p) (fun j _ => zero_le) (Finset.mem_univ j)
                    _ ≤ ∑ i, ∑ j, F k i j p := Finset.single_le_sum (f:=fun i : Fin D.N => ∑ j : Fin D.N, F k i j p) (fun i _ => zero_le) (Finset.mem_univ i)
                    _ ≤ ∑ k' : Fin K, ∑ i : Fin D.N, ∑ j : Fin D.N, F k' i j p :=
                      Finset.single_le_sum (f:=fun k' : Fin K => ∑ i : Fin D.N, ∑ j : Fin D.N, F k' i j p)
                        (fun k' _ => zero_le) (Finset.mem_univ k)
      · exact zero_le
    unfold ExitData.exitMass
    have hsum : (∫⁻ p, ∑ k : Fin K, ∑ i : Fin D.N, ∑ j : Fin D.N, F k i j p ∂D.P) ≤
        ENNReal.ofReal (P.toReal*((T0:ℝ)+1)*n^(-1:ℝ)) := by
      rw [lintegral_finsetSum _ (fun k _ => Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hFm k i j)))]
      simp_rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hFm _ i j)),
        lintegral_finsetSum _ (fun j _ => hFm _ _ j)]
      calc _ ≤ ∑ k : Fin K, ∑ i : Fin D.N, ∑ j : Fin D.N, P * ENNReal.ofReal (n^(-8:ℝ)) := by
                gcongr; exact hFi _ _ _
           _ = ENNReal.ofReal ((K:ℝ)*n^2*(P.toReal*n^(-8:ℝ))) := by
             simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
             rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) K),
               ENNReal.ofReal_pow hn0.le,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hP]
             simp only [ENNReal.ofReal_natCast,n]
             rw [← ENNReal.ofReal_natCast]
             ring
           _ ≤ _ := by
             apply ENNReal.ofReal_le_ofReal
             have hK : (K:ℝ) ≤ ((T0:ℝ)+1)*n^5 := by
               dsimp [K]; push_cast
               have hf := Nat.floor_le (show 0 ≤ (T0:ℝ)*n^5 by positivity)
               have hp := one_le_pow₀ hn1 (n:=5)
               nlinarith
             calc _ ≤ (((T0:ℝ)+1)*n^5)*n^2*(P.toReal*n^(-8:ℝ)) := by
                   gcongr
                  _ = _ := by rw [Real.rpow_neg hn0.le,Real.rpow_neg_one]; norm_num; field_simp
    refine (lintegral_mono_ae hdom).trans (hsum.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity)
  · refine ⟨0,2,fun D hl _ _ _ _ => ?_⟩
    exact (hl0 (hl ▸ D.hl0)).elim

end VPFPChaos.Stops
